import LeanVerify.Invariants
namespace LeanVerify
theorem bronze_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : bronzeMint st amt val = none := by
  simp [bronzeMint, hLock]

theorem bronze_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * bronzeUnitCostWei) : bronzeMint st amt val = none := by
  unfold bronzeMint
  simp [Nat.not_le_of_lt hUnder]

theorem bronze_zero_owner_rejected (st : ContractState) :
    bronzeAcceptOwner st 0 = none := by
  simp [bronzeAcceptOwner]
end LeanVerify

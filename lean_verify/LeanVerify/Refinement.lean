import LeanVerify.Correctness
namespace LeanVerify
def bronzeInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (bronzeMint bronzeInit 2 (2 * bronzeUnitCostWei)).isSome = true := by decide
example : bronzeMint { bronzeInit with locked := 2 } 1 bronzeUnitCostWei = none := by decide
example : bronzeAcceptOwner bronzeInit 0 = none := by decide
end LeanVerify

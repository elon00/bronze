import LeanVerify.Transitions
namespace LeanVerify
def bronzeSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= bronzeMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify

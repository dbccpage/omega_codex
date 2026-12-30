import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion

noncomputable section

namespace PadicSections
namespace G
namespace PicardTorsionCountTransport

open B CompatibleAutomorphismTransport

theorem rc_eq {k k' : Type} [Field k] [Field k'] (e : k ≃+* k') : ringChar k = ringChar k' := by
  have : CharP k' (ringChar k) := ⟨fun x => by
    rw [← ringChar.spec k x, ← map_natCast e x]
    exact map_eq_zero_iff e e.injective⟩
  exact (ringChar.eq k' (ringChar k)).symm

variable {k L E k' L' E' : Type} [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E]
  [Field k'] [Field L'] [Algebra k' L'] [Field E'] [Algebra L' E']
  {thK : k ≃+* k'} {thL : L ≃+* L'}

def fixIso (tE : E ≃+* E') (hc : Compat thL tE) (K : Subgroup (E ≃ₐ[L] E))
    (K' : Subgroup (E' ≃ₐ[L'] E')) (hK : ∀ σ, σ ∈ K ↔ conjAutMulEquiv thL tE hc σ ∈ K') :
    IntermediateField.fixedField K ≃+* IntermediateField.fixedField K' where
  toFun x := ⟨tE x, fun σ' => by
    have h1 : (conjAutMulEquiv thL tE hc).symm σ' ∈ K := by
      rw [hK, MulEquiv.apply_symm_apply]; exact σ'.2
    have h2 := x.2 ⟨_, h1⟩
    have h3 : (σ' : E' ≃ₐ[L'] E') = conjAutMulEquiv thL tE hc ((conjAutMulEquiv thL tE hc).symm σ') := by simp
    change (σ' : E' ≃ₐ[L'] E') (tE x) = tE x
    rw [h3, conjAutMulEquiv_apply, RingEquiv.symm_apply_apply]
    exact congrArg tE h2⟩
  invFun y := ⟨tE.symm y, fun σ => by
    have h1 : conjAutMulEquiv thL tE hc σ ∈ K' := (hK σ).1 σ.2
    have h2 := y.2 ⟨_, h1⟩
    change (σ : E ≃ₐ[L] E) (tE.symm y) = tE.symm y
    apply tE.injective
    rw [← conjAutMulEquiv_apply thL tE hc, RingEquiv.apply_symm_apply]
    exact h2⟩
  left_inv x := Subtype.ext (tE.symm_apply_apply _)
  right_inv y := Subtype.ext (tE.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul tE _ _)
  map_add' x y := Subtype.ext (map_add tE _ _)

variable (k L E) in
def rkF (K : Subgroup (E ≃ₐ[L] E)) : ℕ :=
  letI : Algebra k (IntermediateField.fixedField K) :=
    ((algebraMap L (IntermediateField.fixedField K)).comp (algebraMap k L)).toAlgebra
  Nat.card (Pic0Tors k (IntermediateField.fixedField K) (ringChar k))

theorem rk_eq (hk : Compat thK thL) (tE : E ≃+* E') (hc : Compat thL tE)
    (K : Subgroup (E ≃ₐ[L] E)) (K' : Subgroup (E' ≃ₐ[L'] E'))
    (hK : ∀ σ, σ ∈ K ↔ conjAutMulEquiv thL tE hc σ ∈ K') : rkF k L E K = rkF k' L' E' K' := by
  letI : Algebra k (IntermediateField.fixedField K) :=
    ((algebraMap L (IntermediateField.fixedField K)).comp (algebraMap k L)).toAlgebra
  letI : Algebra k' (IntermediateField.fixedField K') :=
    ((algebraMap L' (IntermediateField.fixedField K')).comp (algebraMap k' L')).toAlgebra
  unfold rkF
  rw [rc_eq thK]
  refine card_pic0Tors_eq_of_ringEquiv thK (fixIso tE hc K K' hK) (fun c => Subtype.ext ?_) _
  change tE (algebraMap L E (algebraMap k L c)) = algebraMap L' E' (algebraMap k' L' (thK c))
  rw [hc, hk]

end PicardTorsionCountTransport
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Transfer

namespace PadicSections
namespace G
namespace TransferUnderIsomorphism

open Subgroup

variable {P P' : Type} [Group P] [Group P'] {A : Type} [CommGroup A]

def qe (f : P ≃* P') (K : Subgroup P) (K' : Subgroup P') (hK : ∀ x, f x ∈ K' ↔ x ∈ K) :
    P ⧸ K ≃ P' ⧸ K' :=
  Quotient.congr f.toEquiv (fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ K ↔ (f a)⁻¹ * f b ∈ K'
    rw [← map_inv, ← map_mul, hK])

theorem quotientEquiv_mk₂ (f : P ≃* P') (K : Subgroup P) (K' : Subgroup P') (hK : ∀ x, f x ∈ K' ↔ x ∈ K)
    (x : P) : qe f K K' hK (x : P ⧸ K) = ((f x : P') : P' ⧸ K') := rfl

theorem qe_smul_eq_map_smul (f : P ≃* P') (K : Subgroup P) (K' : Subgroup P') (hK : ∀ x, f x ∈ K' ↔ x ∈ K)
    (g : P) (q : P ⧸ K) : qe f K K' hK (g • q) = f g • qe f K K' hK q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [MulAction.Quotient.smul_mk, quotientEquiv_mk₂, quotientEquiv_mk₂, MulAction.Quotient.smul_mk, smul_eq_mul,
      smul_eq_mul, map_mul]

theorem finiteIndex_of (f : P ≃* P') (K : Subgroup P) (K' : Subgroup P')
    (hK : ∀ x, f x ∈ K' ↔ x ∈ K) [K.FiniteIndex] : K'.FiniteIndex := by
  classical
  have : Finite (P ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (P' ⧸ K') := Finite.of_equiv _ (qe f K K' hK)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem transfer_eq (f : P ≃* P') (K : Subgroup P) (K' : Subgroup P')
    (hK : ∀ x, f x ∈ K' ↔ x ∈ K) [K.FiniteIndex] [K'.FiniteIndex] (ϕ : K →* A) (ϕ' : K' →* A)
    (hϕ : ∀ x : K, ϕ' ⟨f x, (hK x).2 x.2⟩ = ϕ x) (g : P) :
    MonoidHom.transfer ϕ' (f g) = MonoidHom.transfer ϕ g := by
  classical
  let _ := K.fintypeQuotientOfFiniteIndex
  let _ := K'.fintypeQuotientOfFiniteIndex
  let e := qe f K K' hK
  let s : P ⧸ K → P := Quotient.out
  have hs : ∀ q, (s q : P ⧸ K) = q := fun q => Quotient.out_eq' q
  let s' : P' ⧸ K' → P' := fun q => f (s (e.symm q))
  have hs' : ∀ q, (s' q : P' ⧸ K') = q := fun q => by
    show ((f (s (e.symm q)) : P') : P' ⧸ K') = q
    rw [← quotientEquiv_mk₂ f K K' hK, hs, Equiv.apply_symm_apply]
  rw [TransferViaSection.transfer_sec K ϕ s hs g, TransferViaSection.transfer_sec K' ϕ' s' hs' (f g)]
  symm
  refine Fintype.prod_equiv e (fun q => ϕ ⟨_, TransferViaSection.sec_mem K s hs g q⟩)
    (fun q' => ϕ' ⟨_, TransferViaSection.sec_mem K' s' hs' (f g) q'⟩) (fun q => ?_)
  rw [← hϕ]
  congr 1
  apply Subtype.ext
  simp only [s']
  have h1 : e.symm (e q) = q := Equiv.symm_apply_apply e q
  have h2 : e.symm ((f g)⁻¹ • e q) = g⁻¹ • q := by
    rw [Equiv.symm_apply_eq, ← map_inv, qe_smul_eq_map_smul]
  show f ((s q)⁻¹ * g * s (g⁻¹ • q)) = (f (s (e.symm (e q))))⁻¹ * f g * f (s (e.symm ((f g)⁻¹ • e q)))
  rw [h1, h2, map_mul, map_mul, map_inv]

end TransferUnderIsomorphism
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.Statement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.RootsOfUnityValuation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.IteratedDifferences
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.ClassInvariance

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def riemannRochAddChar (d : AD l ka K) (E : B.HDiv ka K) (ξ : B.HPlace ka K → K) :
    AddChar (B.LSp E) (PadicAlgCl l) where
  toFun σ := d.ψ (-(d.om ((σ : K) • ξ)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Submodule.coe_add, add_smul, map_add, neg_add]
    exact AddChar.map_add_eq_mul _ _ _

theorem riemannRochAddChar_apply (d : AD l ka K) (E : B.HDiv ka K) (ξ : B.HPlace ka K → K) (σ : B.LSp E) :
    riemannRochAddChar d E ξ σ = d.ψ (-(d.om ((σ : K) • ξ))) := rfl

theorem riemannRochAddChar_sum (d : AD l ka K) (E : B.HDiv ka K) {ι : Type} (s : Finset ι)
    (ξ : ι → B.HPlace ka K → K) (σ : B.LSp E) :
    riemannRochAddChar d E (∑ k ∈ s, ξ k) σ = ∏ k ∈ s, riemannRochAddChar d E (ξ k) σ := by
  simp only [riemannRochAddChar_apply]
  rw [Finset.smul_sum, map_sum, ← Finset.sum_neg_distrib, addChar_map_sum_eq_prod]

theorem one_mem_LSp_of_nonneg {E : B.HDiv ka K} (hE : 0 ≤ E) : (1 : K) ∈ B.LSp E := by
  rw [mem_LSp_iff_inL₂]
  intro V t ht
  rw [map_one]
  refine one_le_zpow_of_nonpos₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le ?_
  have := Finsupp.le_def.1 hE V
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem dvF_one (hb : FunctionFieldBasicProperties ka K) : dvF ka (1 : K) = 0 :=
  dvF_eq_of_isDivOf_of_baseP hb (fun V t _ => by simp)

theorem coeffOnRiemannRochSpace_eq_sum (d : AD l ka K) (hInv : WhittakerInversionFormula d) {E : B.HDiv ka K} (hE : 0 ≤ E)
    (hdeg : 2 * d.g - 2 < E.deg) {R : Finset (B.HPlace ka K → K)} (hR : IsRep (d.K0 - E) R)
    (σ : B.LSp E) :
    coeffOnRiemannRochSpace d E σ = ∑ ξ ∈ R, ((Nat.card ka : PadicAlgCl l) ^ (d.g - 1) * WhittakerSum d (d.K0 - E) ξ) *
      riemannRochAddChar d E ξ σ := by
  obtain ⟨hz, hs⟩ := (hInv E hE hdeg).2 R hR
  unfold coeffOnRiemannRochSpace
  split_ifs with h0
  · have h1 : ∀ ξ, riemannRochAddChar d E ξ σ = 1 := fun ξ => by
      rw [riemannRochAddChar_apply, h0, zero_smul, map_zero, neg_zero, AddChar.map_zero_eq_one]
    simp only [h1, mul_one]
    rw [← Finset.mul_sum, hz, mul_zero]
  · rw [hs σ σ.2 h0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [riemannRochAddChar_apply, mul_assoc]

theorem sum_riemannRochAddChar_pow (d : AD l ka K) (E : B.HDiv ka K) (R : Finset (B.HPlace ka K → K))
    (a : (B.HPlace ka K → K) → PadicAlgCl l) (N : ℕ) (σ : B.LSp E) :
    (∑ ξ ∈ R, a ξ * riemannRochAddChar d E ξ σ) ^ N =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin N => R),
        (∏ k, a (t k)) * riemannRochAddChar d E (∑ k, t k) σ := by
  have e : (∑ ξ ∈ R, a ξ * riemannRochAddChar d E ξ σ) ^ N =
      ∏ _k : Fin N, ∑ ξ ∈ R, a ξ * riemannRochAddChar d E ξ σ := by simp [Finset.prod_const]
  rw [e, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, riemannRochAddChar_sum]

end FunctionFieldLFunctionRoots
end G
end PadicSections

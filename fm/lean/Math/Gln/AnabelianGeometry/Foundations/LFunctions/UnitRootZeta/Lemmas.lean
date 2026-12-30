import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.PowerInvariance
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelRaising
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelsAntitone
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem aut_pow_apply_eq_iterate (σ : F ≃+* F) : ∀ (j : ℕ) (x : F), (σ ^ j) x = σ^[j] x
  | 0, _ => rfl
  | j + 1, x => by
    rw [pow_succ, Function.iterate_succ_apply]
    exact aut_pow_apply_eq_iterate σ j (σ x)

theorem aut_pow_symm_apply_eq_iterate (σ : F ≃+* F) : ∀ (j : ℕ) (x : F), (σ ^ j).symm x = σ.symm^[j] x
  | 0, _ => rfl
  | j + 1, x => by
    rw [pow_succ, Function.iterate_succ_apply', ← aut_pow_symm_apply_eq_iterate σ j x]
    rfl

theorem mem_place_push_iterate (s : ConstantPreservingAut₃ k F) : ∀ (j : ℕ) (P : HPlace k F) (x : F),
    x ∈ ((HPlace.push s)^[j] P).1 ↔ s.σ.symm^[j] x ∈ P.1
  | 0, _, _ => Iff.rfl
  | j + 1, P, x => by
    rw [Function.iterate_succ_apply, mem_place_push_iterate s j (HPlace.push s P),
      Function.iterate_succ_apply']
    exact ValuationSubring.mem_comap

theorem place_push_pow_eq_iterate₂ (s sj : ConstantPreservingAut₃ k F) (j : ℕ) (hj : sj.σ = s.σ ^ j) (P : HPlace k F) :
    HPlace.push sj P = (HPlace.push s)^[j] P := by
  apply Subtype.ext
  ext x
  rw [mem_place_push_iterate]
  show sj.σ.symm x ∈ P.1 ↔ _
  rw [hj, aut_pow_symm_apply_eq_iterate]

theorem riemannRochAddLocalSubmodule_le_comap (u : ConstantPreservingAut₃ k F) (C : Set (HPlace k F)) (G : HDiv k F)
    (hC : ∀ P, HPlace.push u P ∈ C ↔ P ∈ C) (hG : ∀ P, G (HPlace.push u P) = G P)
    {τ : k →+* k} (L : F →ₛₗ[τ] F) (hL : ∀ f, L f = u.σ.symm f) :
    riemannRochAddLocalSubmodule k C G ≤ Submodule.comap L (riemannRochAddLocalSubmodule k C G) := by
  have key : ∀ (V : HPlace k F) (t f : F), IsUnif V t →
      (HPlace.push u V).1.valuation f ≤ (HPlace.push u V).1.valuation (u.σ t) ^ (-(G V)) →
      V.1.valuation (L f) ≤ V.1.valuation t ^ (-(G V)) := by
    intro V t f _ h
    rw [← map_zpow₀ (HPlace.push u V).1.valuation, HPlace.push_le_iff, map_zpow₀ u.σ.symm,
      RingEquiv.symm_apply_apply, map_zpow₀] at h
    rw [hL]; exact h
  refine riemannRochAddLocalSubmodule_le_comap₂ L C G G ?_ ?_
  · intro f hf V t hV ht
    exact key V t f ht (by
      rw [← hG V]
      exact hf _ _ (fun h => hV ((hC V).1 h)) (isUnif_push_apply u ht))
  · intro f hf V t hV ht
    exact key V t f ht (by
      rw [← hG V]
      exact hf _ _ ((hC V).2 hV) (isUnif_push_apply u ht))

theorem pow_mem_riemannRochSpace (D S : HDiv k F) (hS : ∀ V, S V = 0 ∨ S V = 1) (n m : ℕ) (hm : 1 ≤ m)
    (H : F) (hH : H ∈ LSp ((n : ℤ) • D - S)) : H ^ m ∈ LSp (((m * n : ℕ) : ℤ) • D - S) := by
  rw [mem_riemannRochSpace_iff_inL₃] at hH ⊢
  intro V t ht
  have h := hH V t ht
  rw [map_pow]
  refine (pow_le_pow_left' h m).trans ?_
  rw [← zpow_natCast, ← zpow_mul]
  apply valuation_unif_zpow_le_of_le₃ ht
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases hS V with h0 | h1
  · rw [h0]; nlinarith
  · rw [h1]; nlinarith

def geomSumNat (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + q * geomSumNat q i

theorem geomSumNat_mul (q : ℕ) : ∀ i, ((geomSumNat q i : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ i - 1
  | 0 => by simp [geomSumNat]
  | i + 1 => by
    have := geomSumNat_mul q i
    simp only [geomSumNat]
    push_cast
    rw [pow_succ]
    linear_combination (q : ℤ) * this

theorem geomSumNat_eq (q : ℕ) (hq : 2 ≤ q) (i : ℕ) : geomSumNat q i = (q ^ i - 1) / (q - 1) := by
  have h := geomSumNat_mul q i
  have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ (by omega)
  have h2 : q ^ i - 1 = geomSumNat q i * (q - 1) := by
    zify [h1, (by omega : 1 ≤ q)]
    linarith
  rw [h2, Nat.mul_div_cancel _ (by omega)]

theorem geomSumNat_add (q : ℕ) (hq : 2 ≤ q) (a b : ℕ) :
    geomSumNat q (a + b) = geomSumNat q a + q ^ a * geomSumNat q b := by
  have hne : ((q : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    linarith
  have ha := geomSumNat_mul q a
  have hb := geomSumNat_mul q b
  have hab := geomSumNat_mul q (a + b)
  have : ((geomSumNat q (a + b) : ℕ) : ℤ) = ((geomSumNat q a + q ^ a * geomSumNat q b : ℕ) : ℤ) := by
    apply mul_right_cancel₀ hne
    push_cast
    rw [hab, pow_add]
    linear_combination -ha - (q : ℤ) ^ a * hb
  exact_mod_cast this

theorem iterate_eq_geomSum (C : Set (HPlace k F)) (D : HDiv k F) (q : ℕ) (H : F)
    (T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D) (hT : IsFrobeniusPowerOperator C D q H T) :
    ∀ (i : ℕ) (x : F), T^[i] (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H ^ geomSumNat q i * x ^ (q ^ i))
  | 0, x => by simp [geomSumNat]
  | i + 1, x => by
    rw [Function.iterate_succ_apply', iterate_eq_geomSum C D q H T hT i x, hT]
    congr 1
    simp only [geomSumNat]
    ring

end G
end PadicSections

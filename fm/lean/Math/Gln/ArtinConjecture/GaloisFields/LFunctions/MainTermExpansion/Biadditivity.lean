import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Holomorphy
import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.DiagonalProduct
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem place_conjugate_eq {B : Places} (p : B.P) : pl (bar p) = pl p := by
  unfold pl bar
  by_cases h : B.split p.val.1 <;> simp [h]

theorem deg_bar {B : Places} (p : B.P) : deg (bar p) = deg p := by
  unfold deg bar
  by_cases h : B.split p.val.1 <;> simp [h]

theorem primeNorm_conjugate_eq {B : Places} (p : B.P) : nm (bar p) = nm p := by
  unfold nm
  rw [place_conjugate_eq, deg_bar]

def conjugateEquiv₂ {B : Places} : B.P ≃ B.P := ⟨bar, bar, fun p => ArtinGaloisProofs.NormSquareSeriesBound.bar_bar p, fun p => ArtinGaloisProofs.NormSquareSeriesBound.bar_bar p⟩

theorem pairing_comm₃ {B : Places} (a a' : B.P → ℂ) : pr a a' = pr a' a := by
  unfold pr
  rw [← (conjugateEquiv₂ (B := B)).tsum_eq (fun p => a' p * a (bar p))]
  refine tsum_congr fun p => ?_
  simp only [conjugateEquiv₂, Equiv.coe_fn_mk, ArtinGaloisProofs.NormSquareSeriesBound.bar_bar]
  ring

theorem st_off_st {B : Places} (S : Finset B.V) (a : B.P → ℂ) : st (off S (st a)) = off S a := by
  funext p
  unfold st off
  simp only [place_conjugate_eq, ArtinGaloisProofs.NormSquareSeriesBound.bar_bar]
  split_ifs <;> simp

theorem pairing_shift_shift {B : Places} (x y : B.P → ℂ) (u v : ℂ) (hpos : ∀ p : B.P, 0 < nm p) :
    pr (sh x u) (sh y v) = pr (sh x (u + v)) y := by
  unfold pr sh
  refine tsum_congr fun p => ?_
  rw [primeNorm_conjugate_eq]
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (hpos p).ne'
  rw [neg_add, Complex.cpow_add _ _ h0]
  ring

theorem pairing_sum_sum {B : Places} {m : ℕ} (x : Fin m → B.P → ℂ)
    (hs : ∀ a b, Summable fun p => x a p * x b (bar p)) :
    pr (∑ a, x a) (∑ b, x b) = ∑ a, ∑ b, pr (x a) (x b) := by
  unfold pr
  have e1 : ∀ p, (∑ a, x a) p * (∑ b, x b) (bar p) = ∑ a, ∑ b, x a p * x b (bar p) := by
    intro p
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum]
  simp_rw [e1]
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ => hs a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum (fun b _ => hs a b)]

theorem T1_sum {B : Places} {m : ℕ} (x : Fin m → B.P → ℂ)
    (hs : ∀ a, Summable fun p => mu p * x a p / (Real.sqrt (deg p) : ℂ)) :
    ∑' p, mu p * (∑ a, x a) p / (Real.sqrt (deg p) : ℂ) = ∑ a, ∑' p, mu p * x a p / (Real.sqrt (deg p) : ℂ) := by
  have e1 : ∀ p, mu p * (∑ a, x a) p / (Real.sqrt (deg p) : ℂ) = ∑ a, mu p * x a p / (Real.sqrt (deg p) : ℂ) := by
    intro p
    rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
  simp_rw [e1]
  rw [Summable.tsum_finsetSum (fun a _ => hs a)]

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem sh_norm_le {B : Places} (x : B.P → ℂ) (K : ℝ) (hx : ∀ p, ‖x p‖ ≤ K) (hpos : ∀ p : B.P, 0 < nm p) (u : ℂ)
    (c : ℝ) (hc : c ≤ u.re) (p : B.P) : ‖sh x u p‖ ≤ K * (nm p : ℝ) ^ (-c) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hpos p)]
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hpos p
  have h2 : (nm p : ℝ) ^ (-u).re ≤ (nm p : ℝ) ^ (-c) := Real.rpow_le_rpow_of_exponent_le h1 (by simp; linarith)
  exact mul_le_mul (hx p) h2 (by positivity) (le_trans (norm_nonneg _) (hx p))

theorem sum_tri {m : ℕ} (Q : Fin m → Fin m → ℂ) (hQ : ∀ a b, Q a b = Q b a) :
    ∑ a, ∑ b, Q a b = 2 * ∑ a, ∑ b, (if a < b then Q a b else 0) + ∑ a, Q a a := by
  have e1 : ∀ a b, Q a b = (if a < b then Q a b else 0) + (if b < a then Q a b else 0) + (if a = b then Q a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have e2 : ∑ a, ∑ b, (if b < a then Q a b else 0) = ∑ a, ∑ b, (if a < b then Q a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hQ]
  have e3 : ∑ a, ∑ b, (if a = b then Q a b else 0) = ∑ a, Q a a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  calc ∑ a, ∑ b, Q a b = ∑ a, ∑ b, ((if a < b then Q a b else 0) + (if b < a then Q a b else 0) + (if a = b then Q a b else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e1 a b
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [e2, e3]
      ring

theorem poly_diag {m : ℕ} (u : Fin m → ℂ) :
    (∏ a, ∏ b, if a ≤ b then u a + u b else 1) = (∏ a, 2 * u a) * ∏ a, ∏ b, if a < b then u a + u b else 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [prod_diag (fun b => if a ≤ b then u a + u b else 1) a]
  simp only [le_refl, if_true]
  congr 1
  · ring
  · refine Finset.prod_congr rfl fun b _ => ?_
    by_cases h : a < b
    · simp [h, h.ne, h.le]
    · by_cases h' : a = b
      · simp [h', h]
      · simp [h', h, lt_of_le_of_ne]
        intro hle; exact absurd (lt_of_le_of_ne hle h') h

end ArtinGaloisProofs.ResidueExpansionBound

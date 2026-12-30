import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.PolarCombination
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Twist
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r)

def DiscMonomial₂ (q : Fin (r + 1)) (n : ℤ) : S.K := S.C.of (Pi.single q (Pi.single n 1))

theorem coeff_discMonomial₃ (q : Fin (r + 1)) (n : ℤ) : S.C.co (DiscMonomial₂ S q n) = Pi.single q (Pi.single n 1) := by
  have hex : ∃ x, S.C.co x = (Pi.single q (Pi.single n 1) : LaurentCoefficientFamily r ℂ_[l]) := by
    rw [S.C.rg]
    refine ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · rw [Pi.single_apply]; split_ifs with h
      · subst h; rw [Pi.single_apply]; split_ifs <;> simp
      · simp
    · refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atBot.2 ⟨n - 1, fun i hi => ?_⟩
      rw [Pi.single_apply]
      split_ifs with h
      · subst h; rw [Pi.single_apply, if_neg (by omega)]
      · rfl
  exact epsilon_spec hex

theorem coeff_discMonomial_apply (q : Fin (r + 1)) (n : ℤ) (j : Fin (r + 1)) (i : ℤ) :
    S.C.co (DiscMonomial₂ S q n) j i = if j = q ∧ i = n then 1 else 0 := by
  rw [coeff_discMonomial₃]
  by_cases h1 : j = q
  · subst h1; simp [Pi.single_apply, eq_comm]
  · simp [h1]

theorem norm_discMonomial_le_one (q : Fin (r + 1)) (n : ℤ) : ‖DiscMonomial₂ S q n‖ ≤ 1 :=
  (S.C.nr _ 1 zero_le_one).2 fun j i => by rw [coeff_discMonomial_apply]; split_ifs <;> simp

theorem discMonomial_rational (q : Fin (r + 1)) (n : ℤ) : S.CoverSeriesCondition (DiscMonomial₂ S q n) :=
  ⟨norm_discMonomial_le_one S q n, fun j i => by rw [coeff_discMonomial_apply]; split_ifs; exacts [k.1.one_mem, k.1.zero_mem]⟩

theorem twist_eq_self_of_rational (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : S.K) (hx : S.CoverSeriesCondition x) : CoeffTwist S.C.toLr σ x = x := by
  apply eq_of_laurentCoeff_eq S.C.toLr
  funext j i
  rw [co_coeffTwist S.C.toLr σ hσ.1]
  exact hσ.2 _ (hx.2 j i)

theorem twist_constant (σ : Au l) (hσ : IsIsometryFixingField k σ) (y : ℂ_[l]) : CoeffTwist S.C.toLr σ (S.C.c y) = S.C.c (σ y) := by
  apply eq_of_laurentCoeff_eq S.C.toLr
  funext j i
  rw [co_coeffTwist S.C.toLr σ hσ.1]
  show σ (S.C.co (S.C.c y) j i) = S.C.co (S.C.c (σ y)) j i
  rw [S.C.cs, S.C.cs]
  split_ifs <;> simp

theorem pt_eq_one_sub_mul_discMonomial (j : Fin (r + 1)) (y : ℂ_[l]) : S.C.pt j y = 1 - S.C.c y * DiscMonomial₂ S j (-1) := by
  apply eq_of_laurentCoeff_eq S.C.toLr
  funext j' i
  have h1 := congrFun (congrFun (laurentCoeff_pt S.C.toLr j y) j') i
  show S.C.co (S.C.pt j y) j' i = S.C.co (1 - S.C.c y * DiscMonomial₂ S j (-1)) j' i
  rw [h1]
  simp only [map_sub, Pi.sub_apply]
  rw [coeff_const_mul_expansion, coeff_discMonomial_apply]
  congr 1
  by_cases hj : j' = j
  · subst hj; by_cases hi : i = -1 <;> simp [Pi.single_apply, hi]
  · simp [Pi.single_apply, hj]
end E
end PadicSections.G.LocalCurveModels

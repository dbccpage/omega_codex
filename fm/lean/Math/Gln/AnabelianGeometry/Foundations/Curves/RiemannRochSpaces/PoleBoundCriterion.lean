import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.PolarCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem mem_A_and_mul_monomial_mem_B_iff (X : ModelInDiscsAtInfinity M τ C) (m : ℕ) {x : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf x E) :
    (X.ex x ∈ C.A ∧ X.ex x * mo C (fun _ => (m : ℤ)) ∈ C.B) ↔ 0 ≤ E + m • ∑ j, Finsupp.single (X.Q j 0) (1 : ℤ) := by
  obtain ⟨-, hdiv⟩ := hE
  have h0 : ‖b.j 0‖ < 1 := by simp
  have hD : ∀ P, (∑ j, Finsupp.single (X.Q j 0) (1 : ℤ)) P = ∑ j, if X.Q j 0 = P then 1 else 0 := by
    intro P; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hD1 : ∀ j, (∑ j', Finsupp.single (X.Q j' 0) (1 : ℤ)) (X.Q j 0) = 1 := by
    intro j; rw [hD]
    have e : ∀ j', (X.Q j' 0 = X.Q j 0) ↔ j' = j := fun j' => ⟨fun h => (DeL.discPlace_injective X h0 h0 h).1, fun h => h ▸ rfl⟩
    simp only [e]; simp
  have hDz : ∀ P, (∀ j, X.Q j 0 ≠ P) → (∑ j', Finsupp.single (X.Q j' 0) (1 : ℤ)) P = 0 := by
    intro P hP; rw [hD]; simp [hP]
  have hDnn : ∀ P, 0 ≤ (∑ j', Finsupp.single (X.Q j' 0) (1 : ℤ)) P := by
    intro P; rw [hD]; exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have hunif : ∀ j z, ‖b.j z‖ < 1 → IsUnif (X.Q j z) (X.ta j - algebraMap Ω F z) := fun j z hz => (X.pt j z hz).2.1
  have hov : ∀ j z, ‖b.j z‖ < 1 → M.PlaceReducesTo₂ (X.Q j z) (X.w j) := fun j z hz => (((X.pt j z hz).1 (X.Q j z)).1 rfl).1
  have hBj : ∀ j, (∀ n < -(m : ℤ), C.co (X.ex x) j n = 0) ↔ ∀ P, M.PlaceReducesTo₂ P (X.w j) → x * X.ta j ^ m ∈ P.1 := by
    intro j
    rw [((X.xp.2.2 (x * X.ta j ^ m)).2.2.2 j).2.1, map_mul, map_pow]
    simp only [coeff_mul_expansion_discParameter_pow X j]
    constructor
    · intro h n hn; exact h _ (by omega)
    · intro h n hn
      have := h (n + m) (by omega)
      simpa using this
  have hpl : ∀ j z, ‖b.j z‖ < 1 → (x * X.ta j ^ m ∈ (X.Q j z).1 ↔ 0 ≤ E (X.Q j z) + (if z = 0 then (m : ℤ) else 0)) := by
    intro j z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hu := hunif j 0 h0
      simp only [map_zero, sub_zero] at hu
      rw [if_pos rfl]
      exact mul_pow_mem_place_iff hu hdiv m
    · rw [if_neg hz0, add_zero]
      have hv := valuation_eq_one_of_isUnif_sub_const (X.Q j z) hz0 (hunif j z hz)
      rw [← mem_place_iff_order_nonneg (hunif j z hz) hdiv, ← (X.Q j z).1.valuation_le_one_iff,
        ← (X.Q j z).1.valuation_le_one_iff, map_mul, map_pow, hv, one_pow, mul_one]
  rw [(X.xp.2.2 x).1, mul_monomial_mem_B_iff, Finsupp.le_def]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    nsmul_eq_mul]
  constructor
  · rintro ⟨hA, hB⟩ P
    by_cases hw : ∃ j, M.PlaceReducesTo₂ P (X.w j)
    · obtain ⟨j, hj⟩ := hw
      obtain ⟨z, hz, rfl⟩ := DeL.exists_eq_discPlace_of_over X j P hj
      have h1 := (hpl j z hz).1 ((hBj j).1 (hB j) _ hj)
      by_cases hz0 : z = 0
      · subst hz0
        rw [if_pos rfl] at h1
        rw [hD1]; linarith
      · rw [if_neg hz0, add_zero] at h1
        have := hDnn (X.Q j z)
        have hm : (0 : ℤ) ≤ m := by positivity
        nlinarith
    · have hx : x ∈ P.1 := by
        by_contra hx; exact hw (hA P hx)
      obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex M.ff.1 P
      have h1 := (mem_place_iff_order_nonneg ht hdiv).1 hx
      have := hDnn P
      have hm : (0 : ℤ) ≤ m := by positivity
      nlinarith
  · intro h
    refine ⟨fun P hx => ?_, fun j => (hBj j).2 fun P hP => ?_⟩
    · by_contra hw
      push Not at hw
      apply hx
      obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex M.ff.1 P
      rw [mem_place_iff_order_nonneg ht hdiv]
      have hq : ∀ j, X.Q j 0 ≠ P := fun j hj => hw j (hj ▸ hov j 0 h0)
      have := h P
      rw [hDz P hq] at this
      simpa using this
    · obtain ⟨z, hz, rfl⟩ := DeL.exists_eq_discPlace_of_over X j P hP
      rw [hpl j z hz]
      by_cases hz0 : z = 0
      · subst hz0
        have := h (X.Q j 0)
        rw [hD1] at this
        rw [if_pos rfl]; simpa using this
      · have hq : ∀ j', X.Q j' 0 ≠ X.Q j z := fun j' hj' => hz0 (DeL.discPlace_injective X h0 hz hj').2.symm
        have := h (X.Q j z)
        rw [hDz _ hq] at this
        rw [if_neg hz0]; simpa using this

end PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion

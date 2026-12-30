import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.ReductionClass
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.MorphismSpecialization
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem reduction_sub_mem_lattice_of_values_extra_points {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hPs : ThetaFunctionFourthStatement) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (Y Z : T.M) (F₀ : Finset T.M)
    (H : ∀ (n : ℕ) (B : Fin n → T.M), (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) → ∑ i, B i = 0 → T.ThetaTranslateProduct B Y ≠ 0 →
      T.ThetaTranslateProduct B Z ≠ 0 → (∀ W ∈ F₀, T.ThetaTranslateProduct B W ≠ 0) →
      ∀ f ∈ T.Sec (k0 K k Ω) n 0, s.SpecializesTo₂ (f Y / T.ThetaTranslateProduct B Y) (f Z / T.ThetaTranslateProduct B Z)) :
    T.red s Y - Z ∈ T.Λ := by
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨3, by simp, by norm_num⟩
    · refine ⟨2, by simp, fun hd => h2 ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
  obtain ⟨N, ψ, hψ, -, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hm2 : 2 ≤ m ^ 2 := by
    have : 2 ≤ m := by rcases Finset.mem_insert.1 hm with rfl | hm' <;> simp_all
    nlinarith
  obtain ⟨B, hB, hsum, hD⟩ := exists_translates_sum_zero_theta_ne_zero hp hT (insert Y (insert Z (insert (T.red s Y) F₀))) (m ^ 2) hm2
  have hDY : T.ThetaTranslateProduct B Y ≠ 0 := hD Y (by simp)
  have hDZ : T.ThetaTranslateProduct B Z ≠ 0 := hD Z (by simp)
  have hDr : T.ThetaTranslateProduct B (T.red s Y) ≠ 0 := hD _ (by simp)
  have hDF : ∀ W ∈ F₀, T.ThetaTranslateProduct B W ≠ 0 := fun W hW => hD W (by simp [hW])
  refine hsep Z (T.red s Y) (T.ThetaTranslateProduct B (T.red s Y) / T.ThetaTranslateProduct B Z) fun j => ?_
  have hR := ((hψ j) B hB hsum).2 s Y hs hDr
  have hH := H (m ^ 2) B hB hsum hDY hDZ hDF (ψ j) (hψ j)
  have e := specialization_to_unique s hR hH
  field_simp at e
  rw [div_mul_eq_mul_div, eq_div_iff hDZ]
  linear_combination e

theorem red_rep_mem_torsion_of_diagonal_centre {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT' : T.IsThetaVariety p k h) {C : Cv K Ω} (S : Sf T C C) (hπ : S.π₂ = -S.π₁) (hS' : S.IsAdmissible₂ k p) (x : S.X)
    (s : Sp Ω) (V : C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (h1 : PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V) (h2 : PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V) :
    T.red s (S.rep x) ∈ T.TorsionPreimageSubgroup S.m := by
  have hC0 : C.IsCurveModel := hS'.1
  have hG2 : C.IsGenericPointOver (k0 K k Ω) S.P₂ := hS'.2.2.2.2.2.1.1
  have hkL : (k0 K k Ω) ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hG1 : C.IsGenericPointOver (k0 K k Ω) S.P₁ := by
    have hreg := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂)).2 S.P₁).1.1 hS'.2.2.2.2.2.1.2
    exact ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 S.P₁).1.2 fun f hf => hreg f (FL_le_FL_of_le C hkL hf)
  set y₁ : T.M := Quotient.out (S.π₁ S.P₁) with hy₁d
  set y₂ : T.M := Quotient.out (S.π₂ S.P₂) with hy₂d
  have hy₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have hy₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have e1 := morphism_specialization_eq_cl_red hp hU C hC0 T S.π₁ hS'.2.2.1 s hs S.P₁ V hG1 h1 y₁ hy₁
  have e2 := morphism_specialization_eq_cl_red hp hU C hC0 T S.π₂ hS'.2.2.2.1 s hs S.P₂ V hG2 h2 y₂ hy₂
  have hsum : T.red s y₁ + T.red s y₂ ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T (T.red s y₁ + T.red s y₂) = ZarhinThetaJacobians.cl T 0 := by
      rw [show ZarhinThetaJacobians.cl T (T.red s y₁ + T.red s y₂) = ZarhinThetaJacobians.cl T (T.red s y₁) + ZarhinThetaJacobians.cl T (T.red s y₂) from rfl,
        ← e1, ← e2, hπ]
      simp
    rw [PadicSections.G.PointFieldHomFixed.cl_eq_iff, sub_zero] at this
    exact this
  have hX : S.m • (S.rep x) - (y₁ + y₂) ∈ T.Λ := by
    rw [← PadicSections.G.PointFieldHomFixed.cl_eq_iff]
    have e0 : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := QuotientAddGroup.out_eq' _
    have := x.2
    rw [← e0] at this
    rw [show ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ from rfl, ← hy₁, ← hy₂, ← this]
    rfl
  have hr := (hT'.o8 s hs).1 _ hX
  change S.m • T.red s (S.rep x) ∈ T.Λ
  have e : S.m • T.red s (S.rep x) = T.red s (S.m • (S.rep x) - (y₁ + y₂)) + (T.red s y₁ + T.red s y₂) := by
    rw [map_sub, map_add, map_nsmul]; abel
  rw [e]
  exact T.Λ.add_mem hr hsum

end PadicSections.G

import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem isUnit_of_componentResidue_ne_zero {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) (y : M.V i) (hy : M.R i y ≠ 0) :
    IsUnit y := by
  by_contra h
  have hmax := RingHom.ker_isMaximal_of_surjective (M.R i) (M.rd i).2.2.1
  have hk : RingHom.ker (M.R i) = IsLocalRing.maximalIdeal (M.V i) := IsLocalRing.eq_maximalIdeal hmax
  have hm : y ∈ IsLocalRing.maximalIdeal (M.V i) := (IsLocalRing.mem_maximalIdeal y).2 h
  rw [← hk, RingHom.mem_ker] at hm
  exact hy hm

theorem exists_residue_not_mem_range_constants {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) {F' : Type} [Field F'] [Algebra Ω F']
    (M' : GaussModel b F') (q : F' →ₐ[Ω] F) :
    ∃ (u : F') (hu : q u ∈ M.V i), M.R i ⟨q u, hu⟩ ∉ Set.range (algebraMap κ (M.Fb i)) := by
  set V := M.V i with hV
  set y := q M'.t with hydef
  have hy : Transcendental Ω y := fun h =>
    M'.ff.2.1 ((isAlgebraic_algHom_iff q (fun a b h => q.toRingHom.injective h)).1 h)
  obtain ⟨hAlg, -⟩ := PadicSections.G.HR.of_transc M.ff.1 hy
  obtain ⟨s, hs, -⟩ := (M.rd i).1.2.1
  obtain ⟨x0, hx0⟩ := (M.rd i).2.2.1 s
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  have hxu : IsUnit x0 := isUnit_of_componentResidue_ne_zero M i x0 (by rw [hx0]; exact hs0)
  have hvx : V.valuation (x0 : F) = 1 := (V.valuation_eq_one_iff x0).1 hxu
  obtain ⟨P, hP0, hPx⟩ := hAlg.isAlgebraic (x0 : F)
  set e : ℕ → F := fun k => algebraMap Ω⟮y⟯ F (P.coeff k) with he
  have hS : P.support.Nonempty := nonempty_support_iff.2 hP0
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image (fun k => V.valuation (e k)) hS
  have hej : e j ≠ 0 := by simpa [he] using mem_support_iff.1 hj
  have hvej : V.valuation (e j) ≠ 0 := (Valuation.ne_zero_iff _).2 hej
  set β : ℕ → F := fun k => e k / e j with hβdef
  have hβ : ∀ k, β k ∈ V := by
    intro k
    rw [← V.valuation_le_one_iff]
    by_cases hk : k ∈ P.support
    · have h1 := hmax k hk
      simp only [hβdef, map_div₀]
      exact div_le_one_of_le₀ h1 zero_le
    · have : P.coeff k = 0 := notMem_support_iff.1 hk
      simp [hβdef, he, this]
  set βV : ℕ → V := fun k => ⟨β k, hβ k⟩ with hβV
  have hsumF : ∑ k ∈ P.support, e k * (x0 : F) ^ k = 0 := by
    rw [← hPx, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hsumβ : ∑ k ∈ P.support, β k * (x0 : F) ^ k = 0 := by
    have : ∑ k ∈ P.support, β k * (x0 : F) ^ k = (∑ k ∈ P.support, e k * (x0 : F) ^ k) / e j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hβdef]; ring
    rw [this, hsumF, zero_div]
  have hsumV : ∑ k ∈ P.support, βV k * x0 ^ k = 0 := by
    apply Subtype.ext
    change V.subtype _ = V.subtype 0
    simpa [map_sum, map_mul, map_pow, hβV] using hsumβ
  have hsumR : ∑ k ∈ P.support, M.R i (βV k) * s ^ k = 0 := by
    have := congrArg (M.R i) hsumV
    simpa [map_sum, map_mul, map_pow, hx0] using this
  have hRj : M.R i (βV j) = 1 := by
    have : βV j = 1 := Subtype.ext (by simp [hβV, hβdef, div_self hej])
    rw [this, map_one]
  have hle : Ω⟮y⟯ ≤ q.fieldRange := adjoin_simple_le_iff.2 (q.mem_fieldRange.2 ⟨_, rfl⟩)
  have hβr : ∀ k, ∃ u, q u = β k := by
    intro k
    have hz : β k = ((P.coeff k / P.coeff j : Ω⟮y⟯) : F) := by
      simp only [hβdef, he]; rfl
    rw [hz]
    exact q.mem_fieldRange.1 (hle (P.coeff k / P.coeff j).2)
  by_contra hall
  have hin : ∀ k, M.R i (βV k) ∈ Set.range (algebraMap κ (M.Fb i)) := by
    intro k
    obtain ⟨u, hu⟩ := hβr k
    by_contra hk
    apply hall
    refine ⟨u, hu ▸ hβ k, ?_⟩
    have : (⟨q u, hu ▸ hβ k⟩ : V) = βV k := Subtype.ext hu
    rw [this]; exact hk
  choose γ hγ using hin
  apply hs
  refine ⟨∑ k ∈ P.support, monomial k (γ k), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p => p.coeff j) h0
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj, if_true, coeff_zero] at hc
    have := hγ j
    rw [hc, map_zero, hRj] at this
    exact zero_ne_one this
  · simp only [map_sum, aeval_monomial, hγ]
    exact hsumR

end

theorem restrictionIsGaussPoint_holds : RestrictionIsGaussPoint := by
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q i
  obtain ⟨u, hu, hR⟩ := exists_residue_not_mem_range_constants M i M' q
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hq : ∀ c : Ω, q.toRingHom (algebraMap Ω F' c) = algebraMap Ω F c := fun c => q.commutes c
  refine ⟨u, fun c => ?_, fun c hc => ?_⟩
  · rw [ValuationSubring.mem_comap, hq]; exact hG.1 c
  · set z := u - algebraMap Ω F' c with hzdef
    have hqz : q.toRingHom z = q u - algebraMap Ω F c := by
      rw [hzdef, map_sub, hq]; rfl
    have hc' : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 hc
    have hz : q.toRingHom z ∈ M.V i := hqz ▸ sub_mem hu hc'
    have hRz : M.R i ⟨q.toRingHom z, hz⟩ ≠ 0 := by
      intro h0
      apply hR
      have e1 : (⟨q.toRingHom z, hz⟩ : M.V i) = ⟨q u, hu⟩ - ⟨algebraMap Ω F c, hc'⟩ := Subtype.ext hqz
      rw [e1, map_sub, (M.rd i).2.2.2 ⟨c, hc⟩ hc', sub_eq_zero] at h0
      exact ⟨_, h0.symm⟩
    have hv1 : (M.V i).valuation (q.toRingHom z) = 1 :=
      ((M.V i).valuation_eq_one_iff ⟨_, hz⟩).1 (isUnit_of_componentResidue_ne_zero M i _ hRz)
    have hz0 : z ≠ 0 := by
      rintro h0; rw [h0, map_zero, map_zero] at hv1; exact zero_ne_one hv1
    have h1 : z ∈ (M.V i).comap q.toRingHom := ValuationSubring.mem_comap.2 hz
    have h2 : z⁻¹ ∈ (M.V i).comap q.toRingHom := by
      rw [ValuationSubring.mem_comap, map_inv₀, ← (M.V i).valuation_le_one_iff, map_inv₀, hv1, inv_one]
    exact ValuationSubring.valuation_unit (A := (M.V i).comap q.toRingHom)
      (Units.mk ⟨z, h1⟩ ⟨z⁻¹, h2⟩ (Subtype.ext (mul_inv_cancel₀ hz0)) (Subtype.ext (inv_mul_cancel₀ hz0)))

end PadicSections.G.LocalCurveModels

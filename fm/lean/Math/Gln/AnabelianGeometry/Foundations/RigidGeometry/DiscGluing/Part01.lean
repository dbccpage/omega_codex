import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem LtL_SyR_Lm_holds : GenericRiemannRochConstantSystem := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W m Em hEk hEm v hv
  have hlift := fun j'' n'' => exists_lift_coeff_of_mem_discSeriesRing (b := b) (S' := S') v hv j'' n''
  choose w hw using hlift
  simp only [IsTwistedSectionAtLevel, Pi.one_apply, mul_one]
  rw [mul_monomial_mem_B_iff_coeff_eq_zero W.C]
  constructor
  · rintro ⟨_, hB⟩ e he
    apply laurent_ext_coeff S.C.toLr
    intro j'' n''
    have hLm : ExpansionIsSectionAtLevel X' m (GeneratorCombination X' m (w j'' n'')) := by
      rw [poleBounded_iff_mem_A_and_coeff_eq_zero]
      refine ⟨ex_sv_mem_A X' m _, fun j n => ?_⟩
      rw [← coeff_coeff_seriesCombination X' W m v j'' n'' _ (hw j'' n''), hB j n]
      simp
    obtain ⟨v', hv', hE⟩ := (hEm _).1 hLm
    have heq : w j'' n'' = v' := generatorCombination_inj X' hv'
    have h0 := hE e he
    rw [← heq] at h0
    have h1 := congrArg b.j h0
    simp only [map_sum, map_mul, hw, map_zero] at h1
    simp only [map_sum, Finset.sum_apply, coeff_const_mul_section S.C.toLr, map_zero, Pi.zero_apply]
    exact h1
  · intro hE
    refine ⟨fun _ => seriesCombination_mem_A X' W m v, fun j n => ?_⟩
    apply laurent_ext_coeff S.C.toLr
    intro j'' n''
    rw [coeff_coeff_seriesCombination X' W m v j'' n'' _ (hw j'' n'')]
    have hLm : ExpansionIsSectionAtLevel X' m (GeneratorCombination X' m (w j'' n'')) := by
      refine (hEm _).2 ⟨w j'' n'', rfl, fun e he => ?_⟩
      apply b.j.injective
      have h0 := congrArg (fun x => S.C.co x j'' n'') (hE e he)
      simp only [map_sum, Finset.sum_apply, coeff_const_mul_section S.C.toLr, map_zero, Pi.zero_apply] at h0
      simp only [map_sum, map_mul, hw, map_zero]
      exact h0
    rw [((poleBounded_iff_mem_A_and_coeff_eq_zero X' m _).1 hLm).2 j n, map_zero]
    simp

theorem LtL_SyR_o_holds : NonzeroSectionHasDiscOrder := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W T d t u ν hT hLd n q v hv hs0 hSg j'
  obtain ⟨_, v0, y, _, _, huv, _⟩ := hLd
  have hlow : ∀ i : ℤ, i < -(n : ℤ) → W.C.co (SeriesGeneratorCombination X' W q v * u) j' i = 0 := by
    intro i hi
    have h := (mul_monomial_mem_B_iff_coeff_eq_zero W.C _ n).1 hSg.2 j' (-i - n - 1).toNat
    convert h using 2
    omega
  have hne : ∃ i, W.C.co (SeriesGeneratorCombination X' W q v * u) j' i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hs : ∀ i, W.C.co (SeriesGeneratorCombination X' W q v) j' i = 0 := by
      intro i
      have h1 : W.C.co (SeriesGeneratorCombination X' W q v * mo W.C ν) j' (i + ν j') = 0 := by
        rw [← huv, ← mul_assoc]
        have h := W.C.mu (SeriesGeneratorCombination X' W q v * u) v0 j' (i + ν j')
        simp only [hall, zero_mul] at h
        exact h.unique hasSum_zero
      rw [coeff_mul_monomial_eq_coeff_sub₂] at h1
      simpa using h1
    have hvne : ∃ p, v p ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hs0
      simp [SeriesGeneratorCombination, h0]
    obtain ⟨p, hp⟩ := hvne
    have hcne : ∃ j'' n'', S.C.co (v p) j'' n'' ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hp (laurent_ext_coeff S.C.toLr fun j'' n'' => by simp [h0 j'' n''])
    obtain ⟨j'', n'', hjn⟩ := hcne
    obtain ⟨w, hw⟩ := exists_lift_coeff_of_mem_discSeriesRing (b := b) (S' := S') v hv j'' n''
    have hwp : w p ≠ 0 := by
      intro h0; apply hjn; rw [← hw p, h0, map_zero]
    have hsv : GeneratorCombination X' q w ≠ 0 := by
      intro h0
      exact hwp ((Fintype.linearIndependent_iff.1 (linearIndependent_sectionGenerators X' q)) w h0 p)
    have hex : ∃ i, S'.C.co (X'.ex (GeneratorCombination X' q w)) j' i ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 := S'.C.mu (X'.ex (GeneratorCombination X' q w)) (X'.ex (GeneratorCombination X' q w)⁻¹) j' 0
      simp only [h0, zero_mul] at h1
      have h2 := h1.unique hasSum_zero
      rw [← map_mul, mul_inv_cancel₀ hsv, map_one, co_one_apply_eq_ite] at h2
      simp at h2
    obtain ⟨i, hi⟩ := hex
    apply hi
    rw [← coeff_coeff_seriesCombination X' W q v j'' n'' w hw j' i, hs i]
    simp
  obtain ⟨o', ho', hmin⟩ := Int.exists_least_of_bdd (P := fun i => W.C.co (SeriesGeneratorCombination X' W q v * u) j' i ≠ 0)
    ⟨-(n : ℤ), fun z hz => by
      by_contra h
      exact hz (hlow z (by omega))⟩ hne
  refine ⟨o', fun i hi => ?_, ho'⟩
  by_contra h
  have := hmin i h
  omega

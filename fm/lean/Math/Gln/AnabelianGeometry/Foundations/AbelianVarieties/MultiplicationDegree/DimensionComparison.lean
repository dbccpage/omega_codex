import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.ScaledSectionValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Integrality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Transport
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.CountReduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Finiteness

noncomputable section

open Classical

namespace PadicSections.G.GradedComparisonProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField PadicSections.G.DegreeDimensionBounds PadicSections.G.DegreeCountFromComparison PadicSections.G.SectionGeneratorsGradedCount
  PadicSections.G.SectionPower PadicSections.G.GradedSectionSpaces IntermediateField

theorem degreeGradedComparison_of (hPp : MultiplicationByIntegerProperty) (hGr : GrCnt) : DegreeGradedComparison := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have : IsAlgClosed (k0 K k Ω) := hC.1
  have : PerfectField (k0 K k Ω) := inferInstance
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  obtain ⟨M, r, g, hM, hg, hg0, hnz, hQ⟩ := PadicSections.G.SectionGeneratorExistence.basePointFreeSectionGenerators_of hPp p K k Ω hp hU h T hT (p • X)
  obtain ⟨t, ht⟩ := PadicSections.G.QuotientFieldTranscendental.transcendentalOverSectionRatioField_of hPp p K k Ω hp hU h T hT X
  obtain ⟨q1, q2, -⟩ := dgQ_of hPp p K k Ω hp hU h T hT X
  have hkQ : k0 K k Ω ≤ SectionRatioField K k Ω T X := le_sup_left
  have hlev : ∀ n, 1 ≤ n → 2 ≤ p ^ 2 * M * n := fun n hn =>
    le_trans (by norm_num : 2 ≤ 4 * 2 * 1) (Nat.mul_le_mul (Nat.mul_le_mul hp4 hM) hn)
  set y : Fin (r + 1) → Ω := fun i => g i (p • X) / g 0 (p • X) with hydef
  set E1 : IntermediateField (k0 K k Ω) Ω := extendScalars hkQ with hE1
  set c : ℕ → Ω := fun n => (g 0 (p • X) ^ n)⁻¹ with hc
  set V : ℕ → Submodule (k0 K k Ω) Ω :=
    fun n => if n = 0 then 1 else ScaledSectionValueSpan (k := k) T (p ^ 2 * M * n) X (c n) with hV
  have hy0 : y 0 = 1 := div_self hg0
  have hadj : (adjoin (k0 K k Ω) (Set.range y)).restrictScalars K = SectionRatioField K k Ω T (p • X) := by
    rw [restrictScalars_adjoin_eq_sup, hQ]
  have hyE : adjoin (k0 K k Ω) (Set.range y) ≤ E1 := by
    intro x hx
    have h1 : x ∈ (adjoin (k0 K k Ω) (Set.range y)).restrictScalars K := hx
    rw [hadj] at h1
    exact (mem_extendScalars hkQ).2 (q2 h1)
  have hrel : relfinrank (adjoin (k0 K k Ω) (Set.range y)) E1 =
      relfinrank (SectionRatioField K k Ω T (p • X)) (SectionRatioField K k Ω T X) := by
    rw [← hadj]; rfl
  have hfin : relfinrank (SectionRatioField K k Ω T (p • X)) (SectionRatioField K k Ω T X) ≠ 0 := by
    have hR := PadicSections.G.DegreeFinitenessProof.degreeFiniteness_of hPp p K k Ω hp hU h T hT X hX
    intro h0; apply hR
    rw [← relfinrank_mul_relfinrank q2 q1, h0, zero_mul]
  have htr : Transcendental E1 t := by
    intro halg; apply ht
    exact PadicSections.G.ThetaVarieties.isAlgebraic_of_intermediateField_subset E1 (SectionRatioField K k Ω T X) (fun x hx => (mem_extendScalars hkQ).1 hx) halg
  have hG : ∀ n, 1 ≤ n → (fun Z => g 0 (p • Z) ^ n) ∈ T.Sec (k0 K k Ω) (p ^ 2 * M * n) 0 :=
    sec_pow hPp hp hU T hT (g 0) M hM (hg 0)
  have hVE : ∀ n, (V n : Set Ω) ⊆ E1 := by
    intro n
    by_cases hn : n = 0
    · simp only [hV, hn, if_true]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hx
      exact E1.algebraMap_mem a
    · simp only [hV, hn, if_false]
      have : ScaledSectionValueSpan (k := k) T (p ^ 2 * M * n) X (c n) ≤ Subalgebra.toSubmodule E1.toSubalgebra := by
        unfold ScaledSectionValueSpan
        rw [Submodule.span_le]
        rintro _ ⟨f, hf, rfl⟩
        show f X * c n ∈ E1
        rw [mem_extendScalars]
        have e : f X * c n = f X / (fun Z => g 0 (p • Z) ^ n) X := by
          simp only [hc]; rw [div_eq_mul_inv]
        rw [e]
        exact le_sup_right (a := k0 K k Ω) (subset_adjoin K _ ⟨_, f, _, hlev n (Nat.one_le_iff_ne_zero.2 hn),
          hf, hG n (Nat.one_le_iff_ne_zero.2 hn), pow_ne_zero _ hg0, rfl⟩)
      exact this
  have hV0 : (1 : Submodule (k0 K k Ω) Ω) ≤ V 0 := by simp [hV]
  have hcmul : ∀ a b, c a * c b = c (a + b) := by
    intro a b; simp only [hc]; rw [pow_add, mul_inv]
  have hVmul : ∀ a b, V a * V b ≤ V (a + b) := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [hV]
    by_cases hb : b = 0
    · subst hb; simp [hV]
    have hab : a + b ≠ 0 := by omega
    simp only [hV, ha, hb, hab, if_false]
    have := scaledSectionValues_mul hp hU T hT (p ^ 2 * M * a) (p ^ 2 * M * b) (hlev a (Nat.one_le_iff_ne_zero.2 ha))
      (hlev b (Nat.one_le_iff_ne_zero.2 hb)) X (c a) (c b)
    rw [hcmul, show p ^ 2 * M * a + p ^ 2 * M * b = p ^ 2 * M * (a + b) by ring] at this
    exact this
  have hyV : Submodule.span (k0 K k Ω) (Set.range y) ≤ V 1 := by
    simp only [hV, one_ne_zero, if_false]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun Z => g i (p • Z) ^ 1, sec_pow hPp hp hU T hT (g i) M hM (hg i) 1 le_rfl, ?_⟩
    simp only [hydef, hc, pow_one]
    rw [div_eq_mul_inv]
  have hint : ∀ n, ∀ v ∈ V n,
      IsIntegral (Algebra.adjoin (k0 K k Ω) (Set.range fun i => y i * t)) (v * t ^ n) := by
    intro n v hv
    set S := Algebra.adjoin (k0 K k Ω) (Set.range fun i => y i * t)
    have hsc : ∀ a : k0 K k Ω, IsIntegral S (a : Ω) := fun a =>
      isIntegral_algebraMap (x := algebraMap (k0 K k Ω) S a)
    by_cases hn : n = 0
    · subst hn
      simp only [hV, if_true] at hv
      obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hv
      rw [pow_zero, mul_one]
      exact hsc a
    · simp only [hV, hn, if_false] at hv
      unfold ScaledSectionValueSpan at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        have := PadicSections.G.SectionRatioIntegrality.sectionRatioIntegral_of hPp p K k Ω hp hU h T hT X M r g t hM hg hg0 hnz n f
          (Nat.one_le_iff_ne_zero.2 hn) hf
        convert this using 1
        simp only [hc]; rw [div_eq_mul_inv]
      | zero => rw [zero_mul]; exact isIntegral_zero
      | add x y _ _ hx hy => rw [add_mul]; exact hx.add hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, mul_assoc]
        exact (hsc a).mul hx
  obtain ⟨κ, hκ⟩ := hGr (k0 K k Ω) Ω r y t E1 V hy0 hyE (hrel ▸ hfin) htr hVE hV0 hVmul hyV hint
  have hbase : Submodule.span (k0 K k Ω) (Set.range y) ≤ ScaledSectionValueSpan (k := k) T M (p • X) (c 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨g i, hg i, ?_⟩
    simp only [hydef, hc, pow_one]
    rw [div_eq_mul_inv]
  have hpow : ∀ j, 1 ≤ j →
      Submodule.span (k0 K k Ω) (Set.range y) ^ j ≤ ScaledSectionValueSpan (k := k) T (M * j) (p • X) (c j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [pow_one, mul_one]; exact hbase
    | succ j hj ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih hbase).trans ?_
      have hMj : 2 ≤ M * j := le_trans hM (Nat.le_mul_of_pos_right M hj)
      have := scaledSectionValues_mul hp hU T hT (M * j) M hMj hM (p • X) (c j) (c 1)
      rwa [hcmul, show M * j + M = M * (j + 1) by ring] at this
  refine ⟨M, κ, hM, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have e1 : Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T (p ^ 2 * M * n) X) =
      Module.finrank (k0 K k Ω) (V n) := by
    rw [show V n = ScaledSectionValueSpan (k := k) T (p ^ 2 * M * n) X (c n) from if_neg hn0]
    rw [finrank_scaledSectionValues T _ X (c n) (inv_ne_zero (pow_ne_zero _ hg0))]
  have hMk : 2 ≤ M * (n + κ) := le_trans hM (Nat.le_mul_of_pos_right M (by omega))
  have e2 : Module.finrank (k0 K k Ω) ↥(Submodule.span (k0 K k Ω) (Set.range y) ^ (n + κ)) ≤
      Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T (M * (n + κ)) (p • X)) := by
    have := scaledSectionValues_finite hp hU T hT (M * (n + κ)) hMk (p • X) (c (n + κ))
    have h2 := Submodule.finrank_mono (hpow (n + κ) (by omega))
    rwa [finrank_scaledSectionValues T _ (p • X) (c (n + κ)) (inv_ne_zero (pow_ne_zero _ hg0))] at h2
  rw [e1]
  refine (hκ n).trans ?_
  rw [hrel]
  exact Nat.mul_le_mul_left _ e2

end PadicSections.G.GradedComparisonProof

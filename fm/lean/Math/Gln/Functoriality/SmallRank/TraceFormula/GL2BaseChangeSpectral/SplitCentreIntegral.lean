import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SplitCentreIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF ad adI iT nd)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def SplitCentreAverage (H : ArchimedeanGL₃ K n → ℂ) (x : ArchimedeanGL₃ K n) : ℂ := ∫ r : ℝ, H ((scA (aI r) : G K n).1 * x)
def SplitCentreTensor (H : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ) (g : G K n) : ℂ := SplitCentreAverage H g.1 * A g.2
theorem a2 (r : ℝ) : (scA (aI r) : G K n).2 = 1 := by
  show GeneralLinearGroup.scalar (Fin n) (1 : (FiniteAdeles₄ K)ˣ) = 1
  exact map_one _
theorem kf_eq (H : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ) (x y : G K n) :
    Kf (DedekindConjecture.tf H A) x y = ∑' γ : GL (Fin n) K, SplitCentreTensor H A (x⁻¹ * rationalToAdelicGL₄ K _ γ * y) := by
  unfold Kf
  refine tsum_congr fun γ => ?_
  simp only [DedekindConjecture.tf, SplitCentreTensor, SplitCentreAverage, Prod.snd_mul, Prod.fst_mul, a2, one_mul]
  rw [integral_mul_const]
theorem archAbsDet_splitCentre_mul (r : ℝ) (x : ArchimedeanGL₃ K n) :
    adI ((scA (aI r) : G K n).1 * x) = Real.exp (nd K (Fin n) * r) * adI x := by
  have e : (((scA (aI r) : G K n).1 * x, 1) : G K n) = scA (aI r) * ((x, 1) : G K n) :=
    Prod.ext rfl (by simp [a2])
  rw [adI, e, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_a]; rfl
theorem continuous_archAbsDet : Continuous (adI : ArchimedeanGL₃ K n → ℝ) :=
  RankinSelbergTheory.ad_cont.comp (continuous_id.prodMk continuous_const)
theorem archAbsDet_pos (x : ArchimedeanGL₃ K n) : 0 < adI x := RankinSelbergTheory.ad_pos _
theorem exists_abs_log_archAbsDet_le {C : Set (ArchimedeanGL₃ K n)} (hC : IsCompact C) : ∃ M : ℝ, ∀ c ∈ C, |Real.log (adI c)| ≤ M := by
  have c : Continuous fun x : ArchimedeanGL₃ K n => Real.log (adI x) := continuous_archAbsDet.log fun x => (archAbsDet_pos x).ne'
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn c.continuousOn
  exact ⟨M, fun x hx => by simpa using hM x hx⟩
theorem exists_abs_log_absDet_le {C : Set (G K n)} (hC : IsCompact C) : ∃ M : ℝ, ∀ c ∈ C, |Real.log (ad c)| ≤ M := by
  have c : Continuous fun x : G K n => Real.log (ad x) := RankinSelbergTheory.ad_cont.log fun x => (RankinSelbergTheory.ad_pos x).ne'
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn c.continuousOn
  exact ⟨M, fun x hx => by simpa using hM x hx⟩
theorem a_c : Continuous fun r : ℝ => (scA (aI r) : G K n) := continuous_adelicScalar.comp continuous_archimedeanScalarIdele
theorem a1_cont : Continuous fun r : ℝ => (scA (aI r) : G K n).1 := continuous_fst.comp a_c
theorem Ih_cont (hn : 0 < n) {H : ArchimedeanGL₃ K n → ℂ} (hH : Continuous H) (hs : HasCompactSupport H) :
    Continuous (SplitCentreAverage H) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < nd K (Fin n) := RankinSelbergTheory.archimedeanDimension_pos
  have := (SimpleTraceFormula.soft K n).lgI
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨B, hB⟩ := hH.bounded_above_of_compact_support hs
  obtain ⟨M, hM⟩ := exists_abs_log_archAbsDet_le (K := K) (n := n) hs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have cl : Continuous fun x : ArchimedeanGL₃ K n => Real.log (adI x) := continuous_archAbsDet.log fun x => (archAbsDet_pos x).ne'
  set L := (M + |Real.log (adI x₀)| + 1) / nd K (Fin n) with hL
  have nb : ∀ᶠ x in 𝓝 x₀, |Real.log (adI x)| < |Real.log (adI x₀)| + 1 :=
    (cl.abs.continuousAt).eventually_lt continuousAt_const (by simp) 
  refine continuousAt_of_dominated (bound := (Icc (-L) L).indicator fun _ => B) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (hH.comp (a1_cont.mul continuous_const)).aestronglyMeasurable
  · filter_upwards [nb] with x hx
    refine ae_of_all _ fun r => ?_
    by_cases h0 : H ((scA (aI r) : G K n).1 * x) = 0
    · rw [h0, norm_zero]; exact indicator_nonneg (fun _ _ => hB0) _
    · have m := hM _ (subset_tsupport _ h0)
      rw [archAbsDet_splitCentre_mul, Real.log_mul (Real.exp_pos _).ne' (archAbsDet_pos x).ne', Real.log_exp] at m
      have m2 : |nd K (Fin n) * r| ≤ M + |Real.log (adI x₀)| + 1 := by
        have := abs_sub_abs_le_abs_sub (nd K (Fin n) * r) (-Real.log (adI x))
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      have m3 : r ∈ Icc (-L) L := by
        rw [abs_mul, abs_of_pos hD] at m2
        have : |r| ≤ L := by rw [hL, le_div_iff₀ hD]; linarith
        exact abs_le.1 this
      rw [indicator_of_mem m3]; exact hB _
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) )
  · exact ae_of_all _ fun r => (hH.comp (continuous_const.mul continuous_id)).continuousAt
theorem continuous_Bh (hn : 0 < n) {H : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (hH : Continuous H) (hs : HasCompactSupport H)
    (hA : Continuous A) : Continuous (SplitCentreTensor H A) :=
  ((Ih_cont hn hH hs).comp continuous_fst).mul (hA.comp continuous_snd)
theorem ne_zero_of_Bh_ne_zero {H : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} {g : G K n} (h : SplitCentreTensor H A g ≠ 0) :
    (∃ r : ℝ, H ((scA (aI r) : G K n).1 * g.1) ≠ 0) ∧ A g.2 ≠ 0 := by
  have ⟨a, b⟩ := mul_ne_zero_iff.1 h
  refine ⟨?_, b⟩
  by_contra c
  push Not at c
  exact a (by simp [SplitCentreAverage, c])
theorem fin_sup (hn : 0 < n) {H : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (hH : HasCompactSupport H) (hA : HasCompactSupport A)
    {Q₁ Q₂ : Set (G K n)} (h₁ : IsCompact Q₁) (h₂ : IsCompact Q₂) (t : ℝ) (ht : 0 < t) :
    {γ : GL (Fin n) K | ∃ p ∈ Q₁, ∃ q ∈ Q₂, ad (p * rationalToAdelicGL₄ K _ γ * q) = t ∧ SplitCentreTensor H A (p * rationalToAdelicGL₄ K _ γ * q) ≠ 0}.Finite := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < nd K (Fin n) := RankinSelbergTheory.archimedeanDimension_pos
  have hC : IsCompact (tsupport H ×ˢ tsupport A : Set (G K n)) := IsCompact.prod hH hA
  obtain ⟨M, hM⟩ := exists_abs_log_absDet_le hC
  set L := (M + |Real.log t|) / nd K (Fin n) with hL
  let f : G K n × ℝ × G K n × G K n → G K n := fun w => w.1⁻¹ * (scA (aI w.2.1))⁻¹ * w.2.2.1 * w.2.2.2⁻¹
  have := (SimpleTraceFormula.soft K n).lgA
  have fc : Continuous f := by
    have c1 : Continuous fun w : G K n × ℝ × G K n × G K n => (scA (aI w.2.1) : G K n) :=
      a_c.comp (continuous_fst.comp continuous_snd)
    exact ((continuous_fst.inv.mul c1.inv).mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have Wc := (h₁.prod ((isCompact_Icc (a := -L) (b := L)).prod (hC.prod h₂))).image fc
  refine (rat_finite Wc).subset ?_
  rintro γ ⟨p, hp, q, hq, ha, hB⟩
  obtain ⟨⟨r, hr⟩, hA'⟩ := ne_zero_of_Bh_ne_zero hB
  set X := p * rationalToAdelicGL₄ K _ γ * q with hX
  have hc : (scA (aI r) * X : G K n) ∈ (tsupport H ×ˢ tsupport A : Set (G K n)) :=
    ⟨subset_tsupport _ hr, by
      have : (scA (aI r) * X : G K n).2 = X.2 := by simp [a2]
      rw [this]; exact subset_tsupport _ hA'⟩
  have m := hM _ hc
  rw [RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_a, ha, Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp] at m
  have m2 : |nd K (Fin n) * r| ≤ M + |Real.log t| := by
    have := abs_sub_abs_le_abs_sub (nd K (Fin n) * r) (-Real.log t)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have m3 : r ∈ Icc (-L) L := by
    rw [abs_mul, abs_of_pos hD] at m2
    have : |r| ≤ L := by rw [hL, le_div_iff₀ hD]; linarith
    exact abs_le.1 this
  refine ⟨(p, r, scA (aI r) * X, q), ⟨hp, m3, hc, hq⟩, ?_⟩
  simp only [f, hX]
  group
end CyclicBaseChange.E.S.SplitCentreIntegral

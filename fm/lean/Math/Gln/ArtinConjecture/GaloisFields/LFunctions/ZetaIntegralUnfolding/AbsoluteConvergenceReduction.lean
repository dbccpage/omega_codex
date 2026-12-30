import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.RightDensity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def TermNormSumIntegrable : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  ∫⁻ w in X.slab D ×ˢ D, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ) < ⊤
def AbsoluteConvergenceSplit : Prop := Quo → QuotientUnfoldingLintegral → TermNormSumIntegrable

lemma f_eq_ind (X : Setup K N) (D : Set X.Z) (hFD : X.IsStrictFundamentalDomain D) (φ : Setup.Test (K := K) (N := N))
    (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ) :
    f X D φ η' η s = (X.slab D ×ˢ Set.univ).indicator ((Ccc X).indicator (term X φ η' η s 1)) := by
  funext w
  unfold f
  by_cases h1 : w.1 ∈ X.slab D
  · have hx : w.1.1 ∈ X.cone := hFD.2.1 _ h1.1
    rw [Set.indicator_of_mem (show w ∈ X.slab D ×ˢ Set.univ from ⟨h1, trivial⟩)]
    by_cases h2 : w.2.1 ∈ X.cone
    · rw [Set.indicator_of_mem (show w ∈ X.slab D ×ˢ {z : X.Z | z.1 ∈ X.cone} from ⟨h1, h2⟩),
        Set.indicator_of_mem (show w ∈ Ccc X from ⟨hx, h2⟩)]
      unfold term
      rw [map_one, mul_one, mul_assoc]
    · rw [Set.indicator_of_notMem (fun h => h2 h.2), Set.indicator_of_notMem (fun h => h2 h.2)]
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (fun h => h1 h.1)]

lemma f_meas (hC : Cnt) (hK : KerCont) (X : Setup K N) (D : Set X.Z) (hFD : X.IsStrictFundamentalDomain D)
    (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (hη' : X.Closed true η')
    (hη : X.Closed false η) (s : ℂ) : Measurable (f X D φ η' η s) := by
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  rw [f_eq_ind X D hFD]
  have hcont : ∀ q q', ContinuousOn (fun p : X.H × X.H => term X φ η' η s 1 ((p.1, q), (p.2, q')))
      (X.cone ×ˢ X.cone) := by
    intro q q'
    have hk := hK K N X 1 (fun x => η' x q.out) (fun x => η x q'.out) (hη'.smooth q.out).continuousOn
      (hη.smooth q'.out).continuousOn
    show ContinuousOn (fun p : X.H × X.H => ((X.m (p.2, q') / X.m (p.1, q) : ℝ) : ℂ) ^ s *
      (φ (q.out⁻¹ * iK K N 1 * q'.out).val * X.ker p.1 p.2 1 (η' p.1 q.out) (η p.2 q'.out))) _
    exact (ratio_cont X s q q').mul (continuousOn_const.mul hk)
  exact (measurable_indicator_of_continuousOn₂ X hc _ hcont).indicator ((measurableSet_slab₅ X hc D hFD.1).prod MeasurableSet.univ)

theorem abs_of (hC : Cnt) (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (hQL : QuotientUnfoldingLintegral) (hK : KerCont) (hT : TermNormSumIntegrable) : Abs := by
  intro K _ _ N X D η' η hFD hη' hη φ hφ
  obtain ⟨r, hr⟩ := hT K N X D η' η hFD hη' hη φ hφ
  refine ⟨r, fun s hs => ?_⟩
  obtain ⟨_, hmS, hmF⟩ := zetaTermsMeasurable_of_kerCont hC hK K N X D η' η hFD hη' hη φ hφ s
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hsl := measurableSet_slab₅ X hc D hFD.1
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hfm := f_meas hC hK X D hFD φ η' η hη' hη s
  refine ⟨hfm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hprod : (X.μ.prod X.μ).restrict (X.slab D ×ˢ D) = (X.μ.restrict (X.slab D)).prod (X.μ.restrict D) :=
    (Measure.prod_restrict _ _).symm
  have hL : ∀ z ∈ X.slab D, ∫⁻ z' in D, ∑' l, ‖term X φ η' η s l (z, z')‖ₑ ∂X.μ =
      ∫⁻ z'' in {z'' : X.Z | z''.1 ∈ X.cone}, ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ := by
    intro z hz
    rw [hQL K N X D hFD _ (hmF z)]
    refine setLIntegral_congr_fun hFD.1 (fun z' hz' => ?_)
    refine tsum_congr fun g => ?_
    rw [termB hD hM hA X D hφ η' hη s z hz (hFD.2.1 z hz.1) z' (hFD.2.1 z' hz') g, Rat.cast_abs]
  have hin : ∀ z, ∫⁻ z'', ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ =
      ∫⁻ z'' in {z'' : X.Z | z''.1 ∈ X.cone}, ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ := by
    intro z
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro z'' hz''
    by_contra hn
    exact hz'' (by
      show ‖f X D φ η' η s (z, z'')‖ₑ = 0
      rw [show f X D φ η' η s (z, z'') = 0 from Set.indicator_of_notMem (fun h => hn h.2) _, enorm_zero])
  have hout : ∫⁻ z, ∫⁻ z'', ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ =
      ∫⁻ z in X.slab D, ∫⁻ z'', ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ := by
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro z hz
    by_contra hn
    refine hz ?_
    have h0 : ∀ z'', f X D φ η' η s (z, z'') = 0 := fun z'' => Set.indicator_of_notMem (fun h => hn h.1) _
    simp only [h0, enorm_zero, lintegral_zero]
  calc ∫⁻ w, ‖f X D φ η' η s w‖ₑ ∂(X.μ.prod X.μ)
      = ∫⁻ z, ∫⁻ z'', ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ := lintegral_prod _ hfm.enorm.aemeasurable
    _ = ∫⁻ z in X.slab D, ∫⁻ z'' in {z'' : X.Z | z''.1 ∈ X.cone}, ‖f X D φ η' η s (z, z'')‖ₑ ∂X.μ ∂X.μ := by
        rw [hout]; exact lintegral_congr fun z => hin z
    _ = ∫⁻ z in X.slab D, ∫⁻ z' in D, ∑' l, ‖term X φ η' η s l (z, z')‖ₑ ∂X.μ ∂X.μ :=
        (setLIntegral_congr_fun hsl hL).symm
    _ = ∫⁻ w in X.slab D ×ˢ D, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ) := by
        rw [hprod] at hmS ⊢
        rw [lintegral_prod _ hmS]
    _ < ⊤ := hr s hs

theorem absoluteConvergence_of_termNormSumIntegrable (hT : TermNormSumIntegrable) : AbsoluteConvergenceImplication := fun hC hD hM hA hQL => abs_of hC hD hM hA hQL kerCont hT
end ArtinGaloisProofs.ThetaIntegralUnfolding

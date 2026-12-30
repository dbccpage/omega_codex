import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.ExponentialDirection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.DirectionCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.JetFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime
open AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan Nil)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem torsionPointJets_of_directionFixedByOpenGroup (hS : SemisimplePartExists) (hTO : SenOperatorWeightFactsAtEveryPrime p) (hG : DirectionFixedByOpenGroupAtEveryPrime p) : JetNilpotentPartFromFunctionsAtEveryPrime p := by
  rintro B c T hT ⟨l, hl, hy⟩ M
  refine ⟨fun i => -l (abelianCoordinate M i), direction_condition_abelianCoordinate M hG hT hl hy, fun t u hL n ζ hn Θ hΘ => ?_⟩
  have hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1 := ⟨n, hn⟩
  have hW := wp_C_op_atEveryPrime M n
  have hWV : wp_C_atEveryPrime M n ≤ M.V := fun v hv => (wp_C_le_atEveryPrime M n hv).1
  have tl := hTO B c T hT _ hW
  obtain ⟨yy, hyy⟩ := hy _ hW
  refine ⟨wp_C_atEveryPrime M n, coeffwiseValues yy fun w => vectorAtPoint p ζ (M.D w), hW.1, hW.2.1, hWV, fun k => ?_⟩
  obtain ⟨m, π, H, A, Θ0, J, hM⟩ := JetCoordinates₂.coordinatesExist_holds_atEveryPrime p c.hyp.1.1 _ _ _ _ _ _ _ _ M.bare t u hL n ζ hn k
  obtain ⟨S, hfin, hSS⟩ := tl.sub (k + 1) (k + 1)
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p c.ρ (wp_C_atEveryPrime M n) (TotalAndWeightOneDegreeBelow (k + 1) (k + 1)) := fun g => by rw [← hSS]; rfl
  obtain ⟨L0, hL0⟩ := exists_uniform_pow_apply_eq_zero (PP T (k + 2)) S _ (by
    rintro e ⟨-, w, hw, -, he⟩
    exact exists_descProd_pow_apply_eq_zero T he (k + 2) (by omega)) fun f hf => tl.memSpanWeights (k + 1) (k + 1) f ((mem f).1 hf)
  have step : ∀ φ f, IsJetFunctionalOnGroup M n ζ k φ f → IsJetFunctionalOnGroup M n ζ k (φ ∘ₗ Θ) (T f) := fun φ f hR =>
    isJetFunctionalOnGroup_comp_operator hM hT tl.toTlA hL hζ hΘ hR
  have step2 : ∀ (a : ℂ_[p]) φ f, IsJetFunctionalOnGroup M n ζ k φ f →
      IsJetFunctionalOnGroup M n ζ k (φ ∘ₗ (Θ - a • 1)) ((T - a • 1 : Module.End ℂ_[p] (c.F → ℂ_[p])) f) := fun a φ f hR => by
    obtain ⟨h1, h2, h3⟩ := step φ f hR
    refine ⟨fun v hv => ?_, (mem _).1 (S.sub_mem ((mem _).2 h2) (S.smul_mem a ((mem _).2 hR.2.1))), fun z hz => ?_⟩
    · show φ (Θ v - a • v) = 0
      rw [map_sub, map_smul, hR.1 v hv, smul_zero, sub_zero]
      exact h1 v hv
    · show T f z - a • f z = φ (Θ _ - a • _)
      rw [map_sub, map_smul, h3 z hz, hR.2.2 z hz]
      rfl
  refine ⟨L0, fun φ hφ0 => ?_⟩
  have hR := isJetFunctionalOnGroup_of_vanishing hM (φ := φ) fun v hv => hφ0 v (as_iff.2 hv)
  generalize (wp_f_atEveryPrime M π fun q => φ (J (Pi.single q 1))) = f at hR
  have hφ : ∀ v ∈ as_P p (M.d + 1 + M.e) M.R k, φ v = 0 := fun v hv => hR.1 v (mem_vanishing_of_mem_highOrder hv)
  refine ⟨fun v hv => (step φ f hR).1 v (as_iff.1 hv), fun v => ?_, fun w L hw z hz => ?_⟩
  · have h1 := rel_comp_pow _ (rel_PP_of_rel_sub_smul_one _ step2 (k + 2)) L0 φ f hR
    exact LinearMap.congr_fun (eq_zero_of_isJetFunctionalOnGroup hM h1 fun z _ => by rw [hL0 f ((mem f).2 hR.2.1)]; rfl) v
  have hzV := hWV hz
  have h1 := rel_comp_pow _ (step2 w) L φ f hR
  have h2 : SemisimplePart T f z - (w : ℂ_[p]) • f z = 0 := semisimplePart_sub_smul_mem₂ hS T S (JetSemisimplicity.functionsVanishingOn₂ p (M.V : Set c.F))
    (fun e he => (mem _).2 (tl.st _ _ e ((mem e).1 he)).1)
    (fun e he h0 => (tl.loc _ e (tl.st _ _ e ((mem e).1 he)).2.1 M.V M.opn M.cap).1 h0) w L ((mem f).2 hR.2.1)
    (fun z hz => (h1.2.2 z hz).trans (hw _)) z hzV
  have h3 : T f z - SemisimplePart T f z - DifferenceContractionEnd l f z = RightDefectOperator yy f z := (hyy (k + 1)).2 f (dg_self_eq_dj (k + 1) ▸ hR.2.1) z hz
  have hψ : ∀ g : padicComplexPowerSeries p (M.d + 1 + M.e), ∀ v ∈ as_P p (M.d + 1 + M.e) M.R k, φ (g • v) = 0 := fun g v hv =>
    hφ _ (Submodule.smul_mem _ g hv)
  have h4 : DifferenceContractionEnd l f z = φ (OpenSubgroupModule.lg p (fun i => l (abelianCoordinate M i)) • vectorAtPoint p ζ (M.D z)) :=
    direction_exp_eq_functional_log (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) hW (hl _ hW) (abelianCoordinate M) (coordinate_mem_hm M hWV) k
      (φ ∘ₗ (LinearMap.toSpanSingleton (padicComplexPowerSeries p (M.d + 1 + M.e)) _ (vectorAtPoint p ζ (M.D z))).restrictScalars ℂ_[p])
      (fun g hg => hφ _ fun r _ => (as_O p _ k).mul_mem_right _ hg) _ fun v hv => by
        rw [hR.2.2 _ (M.V.mul_mem (hWV hv) hzV), hR.2.2 _ (hWV hv), jet_foxDerivative_mul M hζ (hWV hv) hzV, map_add,
          add_sub_cancel_left, shift_character_eq_exp_log hζ hn (wp_C_le_atEveryPrime M n hv).2]
        rfl
  have h5 : RightDefectOperator yy f z = φ ((iwasawaShiftRingHom hζ (th p (M.ab z)) - 1) • coeffwiseValues yy fun w => vectorAtPoint p ζ (M.D w)) := by
    refine Eq.trans ?_ (apply_functional_eq_coeffwiseValues yy (fun w => vectorAtPoint p ζ (M.D w))
      (φ ∘ₗ (LinearMap.lsmul (padicComplexPowerSeries p (M.d + 1 + M.e)) _ (iwasawaShiftRingHom hζ (th p (M.ab z)) - 1)).restrictScalars ℂ_[p])
      (hψ _))
    show yy _ = yy _
    rw [← sub_eq_zero, ← map_sub]
    refine (hyy 0).1 _ fun v hv => ?_
    show f (z * v) - f z - f v - φ ((iwasawaShiftRingHom hζ (th p (M.ab z)) - 1) • vectorAtPoint p ζ (M.D v)) = 0
    rw [hR.2.2 _ (M.V.mul_mem hzV (hWV hv)), hR.2.2 _ hzV, hR.2.2 _ (hWV hv), jet_foxDerivative_mul M hζ hzV (hWV hv), map_add,
      sub_smul, one_smul, map_sub]
    ring
  have h6 : OpenSubgroupModule.lg p (fun i => -l (abelianCoordinate M i)) = -OpenSubgroupModule.lg p fun i => l (abelianCoordinate M i) := by
    simp [OpenSubgroupModule.lg]
  have h7 : T f z = φ (Θ (vectorAtPoint p ζ (M.D z))) := (step φ f hR).2.2 z hzV
  rw [Nil, dz_jz_eq_sub_one M hζ hzV, h6, neg_smul, sub_neg_eq_add, map_add, ← h4, ← h5, map_sub, map_smul, ← h7,
    ← hR.2.2 z hzV]
  linear_combination h3 + h2

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime

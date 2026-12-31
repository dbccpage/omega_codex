import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.RayIntegrandReduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

theorem kerInt : KerInt := by
  intro hTD hH K _ _ N X b φ hφ a a' c hc y hy u v' v
  obtain ⟨_, h1a, h1b, _, hP, _, _, _, _⟩ := hH
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hg := ((hP K N X).2 P φ a a' v' v hPol hφ).1
  let α := X.frac P φ a a' v' v
  let x : (Fin X.q → ℝ) → X.H := fun t => X.pt c t
  have hxc : Continuous x := continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  have hxm : ∀ t ∈ Setup.simp X.q, x t ∈ X.cone := fun t ht => pt_mem X c hc t ht
  let Z : (Fin X.q → ℝ) → ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace X.ι := fun t => (fm X (x t) y, RayFormVectors X b (edge₄ X c) (x t) y u)
  have hZc : ContinuousOn Z (Setup.simp X.q) :=
    ContinuousOn.comp (g := fun p : X.H × X.H => (fm X p.1 p.2, RayFormVectors X b (edge₄ X c) p.1 p.2 u))
      (f := fun t => (x t, y)) (t := X.cone ×ˢ X.cone) (inner_cont X b (edge₄ X c) u)
      (hxc.prodMk continuous_const).continuousOn (fun t ht => ⟨hxm t ht, hy⟩)
  have hDom : ∀ t ∈ Setup.simp X.q, (Z t).1 ∈ Dom X.ι := fun t ht =>
    (((hP K N X).2 P φ a a' v' v hPol hφ).2 _ (hxm t ht) y hy).1
  let C : Set (X.ι → X.ι → ℂ) := (fun t => (Z t).1) '' Setup.simp X.q
  have hCc : IsCompact C := (simp_compact X.q).image_of_continuousOn (continuous_fst.comp_continuousOn hZc)
  have hCD : C ⊆ Dom X.ι := by rintro _ ⟨t, ht, rfl⟩; exact hDom t ht
  obtain ⟨Kb, hK0, hKb⟩ := ArtinGaloisProofs.ThetaSmoothness.theta_bound h1a h1b hg hCD hCc (Fintype.card X.ι + 2)
  obtain ⟨S, hS⟩ := (simp_compact X.q).exists_bound_of_continuousOn hZc
  let sg : ℂ := (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))
  have hker : ∀ t ∈ Setup.simp X.q, ∀ r : ℝ, 0 < r →
      rayIntegrand X b φ a a' (edge₄ X c) (x t) y u v' v r = sg * ArtinGaloisProofs.ThetaSmoothness.ThetaOnParameters α (ArtinGaloisProofs.ThetaSmoothness.RayScalingMap (radialIndex X b) r (Z t)) := by
    intro t ht r hr
    rw [rayIntegrand_eq X hP hPol hφ b a a' (edge₄ X c) (hxm t ht) hy u v' v hr]
    have e := congrFun (ArtinGaloisProofs.ThetaSmoothness.Fr_eq (radialIndex X b) α r) (Z t)
    rw [Function.comp_apply] at e
    rw [← e]
    rfl
  have hcont : ContinuousOn (fun p : (Fin X.q → ℝ) × ℝ => rayIntegrand X b φ a a' (edge₄ X c) (x p.1) y u v' v p.2)
      (Setup.simp X.q ×ˢ Set.Ioi 0) := by
    have hTh : ContinuousOn (ArtinGaloisProofs.ThetaSmoothness.ThetaOnParameters α) (ArtinGaloisProofs.ThetaSmoothness.ThetaParameterDomain X.ι) := (h1a X.ι α hg).1.continuousOn
    have hL : ContinuousOn (fun p : (Fin X.q → ℝ) × ℝ => ArtinGaloisProofs.ThetaSmoothness.RayScalingMap (radialIndex X b) p.2 (Z p.1))
        (Setup.simp X.q ×ˢ Set.Ioi 0) := by
      have e : (fun p : (Fin X.q → ℝ) × ℝ => ArtinGaloisProofs.ThetaSmoothness.RayScalingMap (radialIndex X b) p.2 (Z p.1)) =
          fun p => (p.2 : ℂ) • ArtinGaloisProofs.ThetaSmoothness.UpdateZeroMap (radialIndex X b) (Z p.1) + ArtinGaloisProofs.ThetaSmoothness.SingleFstMap (radialIndex X b) (Z p.1) := by
        funext p; rfl
      rw [e]
      have hZ1 : ContinuousOn (fun p : (Fin X.q → ℝ) × ℝ => Z p.1) (Setup.simp X.q ×ˢ Set.Ioi 0) :=
        hZc.comp continuousOn_fst fun p hp => hp.1
      exact ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
        ((ArtinGaloisProofs.ThetaSmoothness.UpdateZeroMap (radialIndex X b)).continuous.comp_continuousOn hZ1)).add
        ((ArtinGaloisProofs.ThetaSmoothness.SingleFstMap (radialIndex X b)).continuous.comp_continuousOn hZ1)
    have hc2 := continuousOn_const (c := sg) |>.mul (hTh.comp hL fun p hp =>
      ArtinGaloisProofs.ThetaSmoothness.Lr_maps (radialIndex X b) hp.2 ⟨hDom p.1 hp.1, Set.mem_univ _⟩)
    exact hc2.congr fun p hp => hker p.1 hp.1 p.2 hp.2
  have hbd : ∀ t ∈ Setup.simp X.q, ∀ r : ℝ, 0 < r → ‖rayIntegrand X b φ a a' (edge₄ X c) (x t) y u v' v r‖ ≤
      Kb * (1 + 2 * S) ^ Fintype.card X.ι * 2 * (1 + r ^ 2)⁻¹ := by
    intro t ht r hr
    rw [hker t ht r hr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have e := congrFun (ArtinGaloisProofs.ThetaSmoothness.Fr_eq (radialIndex X b) α r) (Z t)
    rw [Function.comp_apply] at e
    rw [← e]
    exact ArtinGaloisProofs.ThetaSmoothness.Fr_bound hK0 hKb (radialIndex X b) hr ⟨t, ht, rfl⟩ (hS t ht)
  have hsf : (volume.restrict (Setup.simp X.q)).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
      (volume : Measure ((Fin X.q → ℝ) × ℝ)).restrict (Setup.simp X.q ×ˢ Set.Ioi 0) := Measure.prod_restrict _ _
  have hfin : IsFiniteMeasure (volume.restrict (Setup.simp X.q)) :=
    isFiniteMeasure_restrict.2 (simp_compact X.q).measure_lt_top.ne
  have hgi : Integrable (fun p : (Fin X.q → ℝ) × ℝ => (1 : ℝ) * (Kb * (1 + 2 * S) ^ Fintype.card X.ι * 2 * (1 + p.2 ^ 2)⁻¹))
      ((volume.restrict (Setup.simp X.q)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod (integrable_const (1 : ℝ)) (integrable_inv_one_add_sq.const_mul _).integrableOn
  refine hgi.mono' ?_ ?_
  · rw [hsf]
    exact hcont.aestronglyMeasurable ((simp_compact X.q).measurableSet.prod measurableSet_Ioi)
  · rw [hsf]
    filter_upwards [ae_restrict_mem ((simp_compact X.q).measurableSet.prod measurableSet_Ioi)] with p hp
    rw [one_mul]
    exact hbd p.1 hp.1 p.2 hp.2

end ArtinGaloisProofs.RayFormEdgeVectors

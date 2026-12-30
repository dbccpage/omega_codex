import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.IteratedDerivativeBound
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma Lt_cont (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (u : Fin X.q' → X.H) :
    ContinuousOn (fun p : X.H × X.H => RayFormAffineMap X b e' p.1 u p.2) (X.cone ×ˢ X.cone) := inner_cont X b e' u

lemma lin_cont (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (u : Fin X.q' → X.H)
    {S : Set (Fin X.q → ℝ)} {x : (Fin X.q → ℝ) → X.H} (hx : ContinuousOn x S) (hxS : ∀ t ∈ S, x t ∈ X.cone)
    {x₁ : X.H} (hx₁ : x₁ ∈ X.cone) : ContinuousOn (fun t => LinM X b e' (x t)) S := by
  refine continuousOn_clm_apply.2 fun y => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) x₁ hx₁
  set R : ℝ := ‖y‖ / ε + 1 with hR
  have hR0 : 0 < R := by positivity
  have hy1 : y + R • x₁ ∈ X.cone := by
    have hin : x₁ + R⁻¹ • y ∈ X.cone := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
      rw [inv_mul_lt_iff₀ hR0, hR]
      have : ‖y‖ = ‖y‖ / ε * ε := by field_simp
      nlinarith)
    have := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hR0 hin
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul, add_comm] at this
  have hy2 : R • x₁ ∈ X.cone := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hR0 hx₁
  have e : ∀ t, LinM X b e' (x t) y = RayFormAffineMap X b e' (x t) u (y + R • x₁) - RayFormAffineMap X b e' (x t) u (R • x₁) := by
    intro t
    rw [Lt_dec X b e' (x t) u (y + R • x₁), Lt_dec X b e' (x t) u (R • x₁), map_add]
    abel
  simp only [e]
  have c1 := (Lt_cont X b e' u).comp (hx.prodMk continuousOn_const) (fun t ht => ⟨hxS t ht, hy1⟩)
  have c2 := (Lt_cont X b e' u).comp (hx.prodMk continuousOn_const) (fun t ht => ⟨hxS t ht, hy2⟩)
  exact c1.sub c2

lemma cell_smooth (X : Setup K N) (hT : DifferentialFormLemmas) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H)
    (u : Fin X.q' → X.H) (Rz : EEi X → ℂ) (hRC : ContDiffOn ℝ ∞ Rz (Dom X.ι ×ˢ Set.univ))
    (hmaps : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, RayFormAffineMap X b e' x u x' ∈ Dom X.ι ×ˢ Set.univ)
    (pt : (Fin X.q → ℝ) → X.H) (hpt : Continuous pt) (hptS : ∀ t ∈ Setup.simp X.q, pt t ∈ X.cone) :
    ContDiffOn ℝ ∞ (fun x' => ∫ t in Setup.simp X.q, Rz (RayFormAffineMap X b e' (pt t) u x')) X.cone := by
  have hOm : IsOpen (Dom X.ι ×ˢ (Set.univ : Set (X.ι → X.ι → X.ι → ℂ))) :=
    ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  have hsm : MeasurableSet (Setup.simp X.q) := (simp_compact _).measurableSet
  have hLc : ∀ x, ContDiff ℝ ∞ (RayFormAffineMap X b e' x u) := fun x => by
    rw [show RayFormAffineMap X b e' x u = fun x' => RayFormAffineMap X b e' x u 0 + LinM X b e' x x' from funext (Lt_dec X b e' x u)]
    exact contDiff_const.add (LinM X b e' x).contDiff
  refine hT.2.2.2.1 X.H X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) ℂ (Fin X.q → ℝ) (volume.restrict (Setup.simp X.q))
    (fun x' t => Rz (RayFormAffineMap X b e' (pt t) u x')) ?_ ?_ ?_ |>.1
  · refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact hRC.comp (hLc _).contDiffOn fun x' hx' => hmaps _ (hptS t ht) x' hx'
  · intro x' hx'
    refine ContinuousOn.aestronglyMeasurable ?_ hsm
    have hc1 : ContinuousOn (fun t => RayFormAffineMap X b e' (pt t) u x') (Setup.simp X.q) :=
      ContinuousOn.comp (f := fun t => (pt t, x')) (Lt_cont X b e' u)
        (hpt.continuousOn.prodMk (continuousOn_const (c := x'))) fun t ht => ⟨hptS t ht, hx'⟩
    have hm1 : Set.MapsTo (fun t => RayFormAffineMap X b e' (pt t) u x') (Setup.simp X.q) (Dom X.ι ×ˢ Set.univ) :=
      fun t ht => hmaps _ (hptS t ht) x' hx'
    exact hRC.continuousOn.comp hc1 hm1
  · intro x₀ hx₀ k
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) x₀ hx₀
    have hcb : Metric.closedBall x₀ (ε / 2) ⊆ X.cone := fun y hy =>
      hball (Metric.closedBall_subset_ball (by linarith) hy)
    have hKc : IsCompact (Setup.simp X.q ×ˢ Metric.closedBall x₀ (ε / 2)) :=
      (simp_compact _).prod (isCompact_closedBall _ _)
    have hIt : ContinuousOn (iteratedFDeriv ℝ k Rz) (Dom X.ι ×ˢ Set.univ) :=
      (hRC.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hOm.uniqueDiffOn).congr
        fun z hz => (iteratedFDerivWithin_of_isOpen k hOm hz).symm
    have hc2 : ContinuousOn (fun p : (Fin X.q → ℝ) × X.H => RayFormAffineMap X b e' (pt p.1) u p.2)
        (Setup.simp X.q ×ˢ Metric.closedBall x₀ (ε / 2)) :=
      ContinuousOn.comp (f := fun p : (Fin X.q → ℝ) × X.H => (pt p.1, p.2)) (Lt_cont X b e' u)
        ((hpt.comp continuous_fst).continuousOn.prodMk continuous_snd.continuousOn)
        fun p hp => ⟨hptS _ hp.1, hcb hp.2⟩
    have hm2 : Set.MapsTo (fun p : (Fin X.q → ℝ) × X.H => RayFormAffineMap X b e' (pt p.1) u p.2)
        (Setup.simp X.q ×ˢ Metric.closedBall x₀ (ε / 2)) (Dom X.ι ×ˢ Set.univ) :=
      fun p hp => hmaps _ (hptS _ hp.1) _ (hcb hp.2)
    have hB1c : ContinuousOn (fun p : (Fin X.q → ℝ) × X.H => iteratedFDeriv ℝ k Rz (RayFormAffineMap X b e' (pt p.1) u p.2))
        (Setup.simp X.q ×ˢ Metric.closedBall x₀ (ε / 2)) := hIt.comp hc2 hm2
    obtain ⟨B1, hB1⟩ := hKc.exists_bound_of_continuousOn hB1c
    obtain ⟨B2, hB2⟩ := (simp_compact X.q).exists_bound_of_continuousOn
      (lin_cont X b e' u hpt.continuousOn hptS hx₀)
    refine ⟨fun _ => B1 * B2 ^ k, ?_, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Setup.simp X.q)) :=
        isFiniteMeasure_restrict.2 (simp_compact X.q).measure_lt_top.ne
      exact integrable_const _
    · filter_upwards [Metric.closedBall_mem_nhds x₀ (by linarith : 0 < ε / 2)] with x' hx'
      refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have e : (fun y => Rz (RayFormAffineMap X b e' (pt t) u y)) =
          fun y => Rz (RayFormAffineMap X b e' (pt t) u 0 + LinM X b e' (pt t) y) :=
        funext fun y => by rw [← Lt_dec]
      rw [e]
      refine (norm_iteratedFDeriv_comp_affine_le Rz hOm hRC _ _ (by rw [← Lt_dec]; exact hmaps _ (hptS t ht) x' (hcb hx')) k).trans ?_
      rw [← Lt_dec]
      have h1 := hB1 (t, x') ⟨ht, hx'⟩
      have h2' := hB2 t ht
      have hB1n : 0 ≤ B1 := (norm_nonneg _).trans h1
      exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2' k) (by positivity) hB1n

theorem rayFormSmoothOnCone_of (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) : RayFormSmoothOnCone := by
  intro hT h1a h1b h2 hP K _ _ N X b φ z' hφ hz' a' u v
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hOm : IsOpen (Dom X.ι ×ˢ (Set.univ : Set (X.ι → X.ι → X.ι → ℂ))) :=
    ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  have hpt : ∀ c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H), Continuous fun t : Fin X.q → ℝ => X.pt c'.2 t := fun c' =>
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  have hterm : ∀ c' ∈ z'.support, ContDiffOn ℝ ∞ (fun x' => (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      ∫ t in Setup.simp X.q, ray (radialIndex X b) (X.frac P φ c'.1 a' (z' c') v)
        (RayFormAffineMap X b (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) u x').1
        (RayFormAffineMap X b (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) u x').2) X.cone := by
    intro c' hc'
    have hg := ((hP K N X).2 P φ c'.1 a' (z' c') v hPol hφ).1
    have hRC : ContDiffOn ℝ ∞ (fun z : EEi X => ray (radialIndex X b) (X.frac P φ c'.1 a' (z' c') v) z.1 z.2)
        (Dom X.ι ×ˢ Set.univ) :=
      (hH (EEi X) _ _ hOm ((h2 h1a h1b) X.ι _ hg (radialIndex X b)).1).restrict_scalars ℝ
    have hmaps : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, RayFormAffineMap X b (fun j => c'.2 j.succ - c'.2 0) x u x' ∈ Dom X.ι ×ˢ Set.univ :=
      fun x hx x' hx' => ⟨(((hP K N X).2 P φ c'.1 a' (z' c') v hPol hφ).2 x hx x' hx').1, Set.mem_univ _⟩
    exact contDiffOn_const.mul (cell_smooth X hT b _ u _ hRC hmaps _ (hpt c')
      fun t ht => pt_mem X _ (hz'.1 c' hc') t ht)
  refine (ContDiffOn.sum hterm).congr fun x' hx' => ?_
  rw [rayForm_equivariant X hP hPol hφ b z' hz'.1 hx']
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun c' _ => ?_
  beta_reduce
  rw [integral_const_mul]
  rfl

theorem rayFormIsSmoothForm_of_holo (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) : RayFormIsSmoothForm := rayFormIsSmoothForm_of rayLin (rayFormSmoothOnCone_of hH)

end ArtinGalois.RayForm

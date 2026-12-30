import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.PointwiseBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff ENNReal
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma continuousOn_thetaf_left (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) {α : Frac X.ι} (hα : Good α)
    (hDom : ∀ x ∈ X.cone, ∀ y ∈ X.cone, (fun i j => X.form x y i j) ∈ Dom X.ι)
    (w : X.ι → X.H × X.H) {x : X.H} (hx : x ∈ X.cone) : ContinuousOn (fun y => Θf X α w y x) X.cone := by
  have hT : ContinuousOn (T X α) (Dom X.ι ×ˢ Set.univ) := (hD X.ι α hα).1.continuousOn
  have hin : ContinuousOn (fun y : X.H => ((fun i j => X.form x y i j : X.ι → X.ι → ℂ),
      fun i => X.formDerivative x y (w i))) X.cone := by
    intro y hy
    have h1 := (contDiffAt_form X (p := (x, y)) hx).continuousAt.comp (x := y) (Continuous.prodMk_right x).continuousAt
    have h2 := (contDiffAt_pi.2 fun i => contDiffAt_dform X (w i) (p := (x, y)) hx).continuousAt.comp (x := y)
      (Continuous.prodMk_right x).continuousAt
    exact (h1.prodMk h2).continuousWithinAt
  exact (hT.comp hin fun y hy => ⟨hDom x hx y hy, Set.mem_univ _⟩).congr fun y _ => rfl

theorem omI_meas (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {x : X.H} (hx : x ∈ X.cone) {D : Set X.Z}
    (hDD : X.IsStrictFundamentalDomain D) : AEStronglyMeasurable (fun z => omI X φ η x a v z) (X.μ.restrict D) := by
  have := countable_ga_quotient X
  set F' : X.Z → X.δ → ℂ := fun z => if z.1 ∈ X.cone then omI X φ η x a v z else 0 with hF'
  have hcq : ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, ContinuousOn (fun y => omI X φ η x a v (y, q)) X.cone := by
    intro q
    refine ContinuousOn.congr (f := fun y => fun d => ∑ τ, ∑ s, ∑ t, cf X η v τ d s t (y, q) *
      Θf X (αf X P φ a q.out s t) (wτ X v τ) y x) ?_ fun y hy => ?_
    · refine continuousOn_pi.2 fun d => continuousOn_finsetSum _ fun τ _ => continuousOn_finsetSum _ fun s _ =>
        continuousOn_finsetSum _ fun t _ => ContinuousOn.mul ?_
          (continuousOn_thetaf_left X hD (good_of X hP hPol hφ a _ _ _) (dom_of X hP hPol hφ a) _ hx)
      simp only [cf, ηv]
      exact continuousOn_const.mul ((continuous_apply t).comp_continuousOn ((continuous_eval_const _).comp_continuousOn
        (hη.smooth q.out).continuousOn))
    · funext d
      exact rep X hP hPol hφ η a v hx (y, q) hy d
  have hm : Measurable F' := by
    refine measurable_from_prod_countable_left fun q => ?_
    have e : (fun y => F' (y, q)) = X.cone.piecewise (fun y => omI X φ η x a v (y, q)) 0 := by
      funext y; simp [hF', Set.piecewise]
    rw [e]
    exact (hcq q).measurable_piecewise continuousOn_const (cone_open X).measurableSet
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hDD.1] with z hz
  simp [hF', hDD.2.1 z hz]

end ArtinGaloisProofs.OmegaIntegrability

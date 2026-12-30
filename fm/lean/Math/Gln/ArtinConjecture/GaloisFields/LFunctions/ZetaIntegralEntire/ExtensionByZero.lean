import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaValueExpansion
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma ThC (h1 : T1a) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (s t : X.δ)
    (w : X.ι → X.H × X.H) :
    ContinuousOn (fun p : X.H × X.H => theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form p.1 p.2)
      (fun i => X.formDerivative p.1 p.2 (w i))) (X.cone ×ˢ X.cone) := by
  have hg := ((hP K N X).2 P φ a a' (Pi.single s 1) (Pi.single t 1) hPol hφ).1
  have hd : ContinuousOn (fun z : (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) =>
      theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) z.1 z.2) (Dom X.ι ×ˢ Set.univ) := by
    have := (h1 X.ι _ hg).1
    exact this.continuousOn
  have hf : ContinuousOn (fun p : X.H × X.H => ((X.form p.1 p.2 : X.ι → X.ι → ℂ), fun i => X.formDerivative p.1 p.2 (w i)))
      (X.cone ×ˢ X.cone) := by
    refine ContinuousOn.prodMk (continuousOn_form X) ?_
    exact continuousOn_pi.2 fun i => continuousOn_dform X (w i)
  have hm : Set.MapsTo (fun p : X.H × X.H => ((X.form p.1 p.2 : X.ι → X.ι → ℂ), fun i => X.formDerivative p.1 p.2 (w i)))
      (X.cone ×ˢ X.cone) (Dom X.ι ×ˢ Set.univ) := fun p hp =>
    ⟨((((hP K N X).2 P φ a a' 0 0 hPol hφ).2 p.1 hp.1 p.2 hp.2).1), Set.mem_univ _⟩
  refine (hd.comp hf hm).congr fun p _ => ?_
  rfl

lemma continuousOn_thv (h1 : T1a) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {η' : X.ValuedDifferentialForm X.q'}
    (hη' : X.Closed true η') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) :
    ContinuousOn (fun p : X.H × X.H => thv X P φ a a' p.1 p.2 (η' p.1 a) (η p.2 a')) (X.cone ×ˢ X.cone) := by
  refine ContinuousOn.congr ?_ fun p hp => thetaValue_expand X hP hPol hφ a a' hp.1 hp.2 (η' p.1 a) (η p.2 a')
  refine continuousOn_finset_sum _ fun τ _ => continuousOn_finset_sum _ fun s _ =>
    continuousOn_finset_sum _ fun t _ => ?_
  have ha : ContinuousOn (fun p : X.H × X.H => η' p.1 a) (X.cone ×ˢ X.cone) :=
    (hη'.smooth a).continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
  have hb : ContinuousOn (fun p : X.H × X.H => η p.2 a') (X.cone ×ˢ X.cone) :=
    (hη.smooth a').continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2
  refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_const.mul ?_) (ContinuousOn.mul ?_ ?_))
    (ThC X h1 hP hPol hφ a a' s t _)
  · exact (continuousOn_dlog X _).comp continuous_fst.continuousOn fun p hp => hp.1
  · exact (continuous_apply s).comp_continuousOn ((continuous_eval_const _).comp_continuousOn ha)
  · exact (continuous_apply t).comp_continuousOn ((continuous_eval_const _).comp_continuousOn hb)

def thetaValueExtendZero (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (z : X.Z × X.Z) : ℂ :=
  if z.1.1 ∈ X.cone ∧ z.2.1 ∈ X.cone then
    thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1 (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out) else 0

lemma thetaIntegrand_meas (h1 : T1a) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η' : X.ValuedDifferentialForm X.q'}
    (hη' : X.Closed true η') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) : Measurable (thetaValueExtendZero X P φ η' η) := by
  haveI := countable_ga_quotient X
  have hs : MeasurableSet (X.cone ×ˢ X.cone) := (cone_open X).measurableSet.prod (cone_open X).measurableSet
  have hG : Measurable fun p : (X.H × X.H) × ((FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) =>
      (X.cone ×ˢ X.cone).piecewise (fun p' : X.H × X.H =>
        thv X P φ p.2.1.out p.2.2.out p'.1 p'.2 (η' p'.1 p.2.1.out) (η p'.2 p.2.2.out)) 0 p.1 :=
    measurable_from_prod_countable_left fun qq =>
      (continuousOn_thv X h1 hP hPol hφ qq.1.out qq.2.out hη' hη).measurable_piecewise continuousOn_const hs
  have he : Measurable fun z : X.Z × X.Z => ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by fun_prop
  have e : thetaValueExtendZero X P φ η' η = (fun p : (X.H × X.H) × ((FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) =>
      (X.cone ×ˢ X.cone).piecewise (fun p' : X.H × X.H =>
        thv X P φ p.2.1.out p.2.2.out p'.1 p'.2 (η' p'.1 p.2.1.out) (η p'.2 p.2.2.out)) 0 p.1) ∘
      (fun z : X.Z × X.Z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
    funext z
    simp only [Function.comp, Set.piecewise, Set.mem_prod, thetaValueExtendZero, Pi.zero_apply]
  rw [e]
  exact hG.comp he

lemma thetaValue_zero_right (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) :
    thv X P φ a a' x x' α 0 = 0 := by
  rw [thetaValue_expand X hP hPol hφ a a' hx hx']
  simp

lemma thetaValue_zero_left (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    thv X P φ a a' x x' 0 β = 0 := by
  rw [thetaValue_expand X hP hPol hφ a a' hx hx']
  simp

lemma out_smul (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ u ∈ X.U, (iK K N g • q).out = iK K N g * q.out * u := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q.out)
  have hq : iK K N g • q = (QuotientGroup.mk (iK K N g * q.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  exact ⟨u, u.2, by rw [hq, hu]⟩

end ArtinGaloisProofs.ThetaIntegralHolomorphy

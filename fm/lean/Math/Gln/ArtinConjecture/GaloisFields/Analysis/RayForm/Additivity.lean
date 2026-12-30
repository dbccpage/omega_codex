import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.MultilinearityReduction
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.RayIntegralDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false

section th
variable {J : Type} [Fintype J] [DecidableEq J]

lemma ray_int (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {H : J → J → ℂ}
    (hH : H ∈ Dom J) (A : J → J → J → ℂ) :
    IntegrableOn (fun r : ℝ => theta α (r • H) (Function.update (r • A) j0 H)) (Set.Ioi 0) := by
  obtain ⟨K, hK, hKb⟩ := ArtinGaloisProofs.ThetaSmoothness.theta_bound h1a h1b hα (C := {H}) (Set.singleton_subset_iff.2 hH)
    isCompact_singleton (Fintype.card J + 2)
  set S : ℝ := ‖((H, A) : ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace J)‖
  have hb : ∀ r ∈ Set.Ioi (0 : ℝ), ‖theta α (r • H) (Function.update (r • A) j0 H)‖ ≤
      K * (1 + 2 * S) ^ Fintype.card J * 2 * (1 + r ^ 2)⁻¹ := fun r hr =>
    ArtinGaloisProofs.ThetaSmoothness.Fr_bound hK hKb j0 hr (y := ((H, A) : ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace J)) (Set.mem_singleton H) le_rfl
  have hz : ((H, A) : ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace J) ∈ ArtinGaloisProofs.ThetaSmoothness.ThetaParameterDomain J := ⟨hH, Set.mem_univ _⟩
  have hcont : ContinuousOn (fun r : ℝ => theta α (r • H) (Function.update (r • A) j0 H)) (Set.Ioi 0) := by
    have hTh : ContinuousOn (ArtinGaloisProofs.ThetaSmoothness.ThetaOnParameters α) (ArtinGaloisProofs.ThetaSmoothness.ThetaParameterDomain J) := (h1a J α hα).1.continuousOn
    have := hTh.comp (ArtinGaloisProofs.ThetaSmoothness.Lr_cont j0 ((H, A) : ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace J)).continuousOn
      (fun r hr => ArtinGaloisProofs.ThetaSmoothness.Lr_maps j0 hr hz)
    refine this.congr fun r _ => ?_
    have e := congrFun (ArtinGaloisProofs.ThetaSmoothness.Fr_eq j0 α r) ((H, A) : ArtinGaloisProofs.ThetaSmoothness.ThetaParameterSpace J)
    exact e
  have hi : Integrable (fun r : ℝ => K * (1 + 2 * S) ^ Fintype.card J * 2 * (1 + r ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine Integrable.mono' hi.integrableOn (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hb)

end th

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma rayIntegrand_integrable (X : Setup K N) (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (u : Fin X.q' → X.H)
    (v' v : X.δ → ℂ) : IntegrableOn (fun r => rayIntegrand X b φ a a' e' x x' u v' v r) (Set.Ioi 0) := by
  have hg := ((hP K N X).2 P φ a a' v' v hPol hφ).1
  have hD : fm X x x' ∈ Dom X.ι := (((hP K N X).2 P φ a a' v' v hPol hφ).2 x hx x' hx').1
  have := (ray_int h1a h1b hg (radialIndex X b) hD (RayFormVectors X b e' x x' u)).const_mul
    ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)))
  exact IntegrableOn.congr_fun this (fun r hr => (rayIntegrand_eq X hP hPol hφ b a a' e' hx hx' u v' v hr).symm)
    measurableSet_Ioi

lemma T_cont (X : Setup K N) (h1a : T1a) (h1b : ThetaDecayAtZero) (h2 : T2) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (hc' : ∀ i, c'.2 i ∈ X.cone) {x' : X.H} (hx' : x' ∈ X.cone)
    (a' : FiniteAdelicGeneralLinear₂ K N) (u : Fin X.q' → X.H) (v' v : X.δ → ℂ) :
    ContinuousOn (fun t : Fin X.q → ℝ => ∫ r in Set.Ioi (0 : ℝ),
      rayIntegrand X b φ c'.1 a' (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) x' u v' v r) (Setup.simp X.q) := by
  have hg := ((hP K N X).2 P φ c'.1 a' v' v hPol hφ).1
  have hd : ContinuousOn (fun z : (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) =>
      ray (radialIndex X b) (X.frac P φ c'.1 a' v' v) z.1 z.2) (Dom X.ι ×ˢ Set.univ) :=
    ((h2 h1a h1b) X.ι (X.frac P φ c'.1 a' v' v) hg (radialIndex X b)).1.continuousOn
  have hpt1 : Continuous fun t : Fin X.q → ℝ => X.pt c'.2 t :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  have hmaps : Set.MapsTo (fun t : Fin X.q → ℝ => (X.pt c'.2 t, x')) (Setup.simp X.q) (X.cone ×ˢ X.cone) :=
    fun t ht => ⟨pt_mem X _ hc' _ ht, hx'⟩
  have hpp := (hpt1.prodMk (continuous_const (y := x'))).continuousOn (s := Setup.simp X.q)
  have hin := (inner_cont X b (fun j => c'.2 j.succ - c'.2 0) u).comp hpp hmaps
  have hm2 : Set.MapsTo (fun p : X.H × X.H => (fm X p.1 p.2, RayFormVectors X b (fun j => c'.2 j.succ - c'.2 0) p.1 p.2 u))
      (X.cone ×ˢ X.cone) (Dom X.ι ×ˢ Set.univ) := fun p hp =>
    ⟨(((hP K N X).2 P φ c'.1 a' v' v hPol hφ).2 _ hp.1 _ hp.2).1, Set.mem_univ _⟩
  have hC := (continuousOn_const (c := ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))))).mul
    (hd.comp hin (hm2.comp hmaps))
  refine hC.congr fun t ht => ?_
  exact G_eq X hP hPol hφ b c'.1 a' _ (hmaps ht).1 hx' _ v' v

lemma rayForm_add (X : Setup K N) (h1a : T1a) (h1b : ThetaDecayAtZero) (h2 : T2) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (z' : X.SimplexChains X.q)
    (hz' : ∀ c' ∈ z'.support, ∀ i, c'.2 i ∈ X.cone) {x' : X.H} (hx' : x' ∈ X.cone) (a' : FiniteAdelicGeneralLinear₂ K N)
    (u₁ u₂ u₃ : Fin X.q' → X.H) (v₁ v₂ v₃ : X.δ → ℂ)
    (h : ∀ a e' x, x ∈ X.cone → ∀ v' r, 0 < r → rayIntegrand X b φ a a' e' x x' u₁ v' v₁ r =
      rayIntegrand X b φ a a' e' x x' u₂ v' v₂ r + rayIntegrand X b φ a a' e' x x' u₃ v' v₃ r) :
    rayForm₂ X b φ z' x' a' u₁ v₁ = rayForm₂ X b φ z' x' a' u₂ v₂ + rayForm₂ X b φ z' x' a' u₃ v₃ := by
  rw [rayForm_eq, rayForm_eq, rayForm_eq, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun c' hc' => ?_
  rw [← integral_add ((T_cont X h1a h1b h2 hP hPol hφ b c' (hz' c' hc') hx' a' u₂ _ v₂).integrableOn_compact
    (simp_compact _)) ((T_cont X h1a h1b h2 hP hPol hφ b c' (hz' c' hc') hx' a' u₃ _ v₃).integrableOn_compact
    (simp_compact _))]
  refine setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => ?_
  have hx := pt_mem X _ (hz' c' hc') t ht
  rw [← integral_add (rayIntegrand_integrable X h1a h1b hP hPol hφ b c'.1 a' _ hx hx' u₂ _ v₂)
    (rayIntegrand_integrable X h1a h1b hP hPol hφ b c'.1 a' _ hx hx' u₃ _ v₃)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => h _ _ _ hx _ r hr

lemma rayForm_smul (X : Setup K N) {φ : Setup.Test (K := K) (N := N)} (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (u₁ u₂ : Fin X.q' → X.H) (v₁ v₂ : X.δ → ℂ) (c : ℂ)
    (h : ∀ a e' x v' r, rayIntegrand X b φ a a' e' x x' u₁ v' v₁ r = c * rayIntegrand X b φ a a' e' x x' u₂ v' v₂ r) :
    rayForm₂ X b φ z' x' a' u₁ v₁ = c * rayForm₂ X b φ z' x' a' u₂ v₂ := by
  rw [rayForm_eq, rayForm_eq, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun c' _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_const_mul]
  simp only [h]

end ArtinGalois.RayForm

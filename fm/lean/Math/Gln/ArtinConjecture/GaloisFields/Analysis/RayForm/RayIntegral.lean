import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.RadialDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def rayIntegrand (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) (x x' : X.H) (u : Fin X.q' → X.H) (v' v : X.δ → ℂ) (r : ℝ) : ℂ :=
  ∑' l : GL (Fin N) K, let y := r • x'
    let w : X.ι → X.H × X.H := fun i => Sum.elim (fun j => (e' j, 0))
      (Sum.elim (fun j => (0, r • u j)) fun _ => (0, x')) (b i)
    φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x y l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x y l *ᵥ v)

lemma rayForm_eq (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (u : Fin X.q' → X.H) (v : X.δ → ℂ) :
    rayForm₂ X b φ z' x' a' u v = z'.sum fun c' v' => ∫ t in Setup.simp X.q, ∫ r in Set.Ioi (0 : ℝ),
      rayIntegrand X b φ c'.1 a' (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) x' u v' v r := rfl

lemma cell_eq (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) :
    X.cell b φ c' c v' v = ∫ t in Setup.simp X.q, ∫ t' in Setup.simp X.q', ∫ r in Set.Ioi (0 : ℝ),
      rayIntegrand X b φ c'.1 c.1 (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) (X.pt c.2 t')
        (fun j => c.2 j.succ - c.2 0) v' v r := rfl

def fm (X : Setup K N) (x x' : X.H) : X.ι → X.ι → ℂ := fun i j => X.form x x' i j

def radialIndex (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) : X.ι := b.symm (.inr (.inr ()))

def RayFormVectors (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x x' : X.H)
    (u : Fin X.q' → X.H) : X.ι → X.ι → X.ι → ℂ := fun i =>
  Sum.elim (fun j => X.formDerivative x x' (e' j, 0)) (Sum.elim (fun j => X.formDerivative x x' (0, u j)) fun _ => fm X x x') (b i)

lemma w_eq (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x x' : X.H)
    (u : Fin X.q' → X.H) (r : ℝ) :
    (fun i => X.formDerivative x (r • x') (Sum.elim (fun j => (e' j, 0)) (Sum.elim (fun j => (0, r • u j)) fun _ => (0, x'))
      (b i))) = Function.update (r • RayFormVectors X b e' x x' u) (radialIndex X b) (fm X x x') := by
  funext i
  by_cases hi : i = radialIndex X b
  · subst hi
    simp only [radialIndex, Equiv.apply_symm_apply, Sum.elim_inr, Function.update_self]
    rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_snd, dform_rad]
    rfl
  · rw [Function.update_of_ne hi]
    simp only [Pi.smul_apply, RayFormVectors]
    rcases hb : b i with j | j | ⟨⟩
    · simp only [Sum.elim_inl]
      rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_fst]
    · simp only [Sum.elim_inr, Sum.elim_inl]
      rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_snd, dform_snd_smul]
    · exact absurd (by rw [radialIndex, ← hb, Equiv.symm_apply_apply]) hi

lemma rayIntegrand_eq (X : Setup K N) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (u : Fin X.q' → X.H)
    (v' v : X.δ → ℂ) {r : ℝ} (hr : 0 < r) :
    rayIntegrand X b φ a a' e' x x' u v' v r = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      theta (X.frac P φ a a' v' v) (r • fm X x x') (Function.update (r • RayFormVectors X b e' x x' u) (radialIndex X b) (fm X x x')) := by
  have hy : r • x' ∈ X.cone := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hx'
  have h := (((hP K N X).2 P φ a a' v' v hPol hφ).2 x hx (r • x') hy).2
    (fun i => Sum.elim (fun j => (e' j, 0)) (Sum.elim (fun j => (0, r • u j)) fun _ => (0, x')) (b i))
  refine h.tsum_eq.trans ?_
  rw [← w_eq]
  have e : (X.form x (r • x') : X.ι → X.ι → ℂ) = r • fm X x x' := ArtinGaloisProofs.ThetaIntegralHolomorphy.form_smul X x x' r
  rw [← e]

lemma G_eq (X : Setup K N) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (u : Fin X.q' → X.H)
    (v' v : X.δ → ℂ) :
    ∫ r in Set.Ioi (0 : ℝ), rayIntegrand X b φ a a' e' x x' u v' v r = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      ray (radialIndex X b) (X.frac P φ a a' v' v) (fm X x x') (RayFormVectors X b e' x x' u) := by
  have h : ∀ r ∈ Set.Ioi (0 : ℝ), rayIntegrand X b φ a a' e' x x' u v' v r = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      theta (X.frac P φ a a' v' v) (r • fm X x x') (Function.update (r • RayFormVectors X b e' x x' u) (radialIndex X b) (fm X x x')) :=
    fun r hr => rayIntegrand_eq X hP hPol hφ b a a' e' hx hx' u v' v hr
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul]
  rfl

lemma fmC (X : Setup K N) : ContinuousOn (fun p : X.H × X.H => fm X p.1 p.2) (X.cone ×ˢ X.cone) := by
  have h := continuousOn_iff_continuous_restrict.1 (ArtinGaloisProofs.ThetaIntegralHolomorphy.continuousOn_form X)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => continuousOn_iff_continuous_restrict.2 ?_
  exact h.matrix_elem i j

lemma inner_cont (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H)
    (u : Fin X.q' → X.H) :
    ContinuousOn (fun p : X.H × X.H => (fm X p.1 p.2, RayFormVectors X b e' p.1 p.2 u)) (X.cone ×ˢ X.cone) := by
  refine (fmC X).prodMk (continuousOn_pi.2 fun i => ?_)
  simp only [RayFormVectors]
  rcases b i with j | j | _
  · exact ArtinGaloisProofs.ThetaIntegralHolomorphy.continuousOn_dform X _
  · exact ArtinGaloisProofs.ThetaIntegralHolomorphy.continuousOn_dform X _
  · exact fmC X

lemma G_cont (X : Setup K N) (h1a : T1a) (h1b : ThetaDecayAtZero) (h2 : T2) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (hc' : ∀ i, c'.2 i ∈ X.cone)
    (hc : ∀ i, c.2 i ∈ X.cone) (v' v : X.δ → ℂ) :
    ContinuousOn (fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) => ∫ r in Set.Ioi (0 : ℝ),
      rayIntegrand X b φ c'.1 c.1 (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 p.1) (X.pt c.2 p.2)
        (fun j => c.2 j.succ - c.2 0) v' v r) (Setup.simp X.q ×ˢ Setup.simp X.q') := by
  have hg := ((hP K N X).2 P φ c'.1 c.1 v' v hPol hφ).1
  have hd : ContinuousOn (fun z : (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) =>
      ray (radialIndex X b) (X.frac P φ c'.1 c.1 v' v) z.1 z.2) (Dom X.ι ×ˢ Set.univ) :=
    ((h2 h1a h1b) X.ι (X.frac P φ c'.1 c.1 v' v) hg (radialIndex X b)).1.continuousOn
  have hpt1 : Continuous fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) => X.pt c'.2 p.1 :=
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul continuous_const)
  have hpt2 : Continuous fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) => X.pt c.2 p.2 :=
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul continuous_const)
  have hmaps : Set.MapsTo (fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) => (X.pt c'.2 p.1, X.pt c.2 p.2))
      (Setup.simp X.q ×ˢ Setup.simp X.q') (X.cone ×ˢ X.cone) := fun p hp =>
    ⟨pt_mem X _ hc' _ hp.1, pt_mem X _ hc _ hp.2⟩
  have hpp := (hpt1.prodMk hpt2).continuousOn (s := Setup.simp X.q ×ˢ Setup.simp X.q')
  have hin := (inner_cont X b (fun j => c'.2 j.succ - c'.2 0) (fun j => c.2 j.succ - c.2 0)).comp hpp hmaps
  have hm2 : Set.MapsTo (fun p : X.H × X.H => (fm X p.1 p.2,
      RayFormVectors X b (fun j => c'.2 j.succ - c'.2 0) p.1 p.2 (fun j => c.2 j.succ - c.2 0)))
      (X.cone ×ˢ X.cone) (Dom X.ι ×ˢ Set.univ) := fun p hp =>
    ⟨(((hP K N X).2 P φ c'.1 c.1 v' v hPol hφ).2 _ hp.1 _ hp.2).1, Set.mem_univ _⟩
  have hC := (continuousOn_const (c := ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))))).mul
    (hd.comp hin (hm2.comp hmaps))
  refine hC.congr fun p hp => ?_
  exact G_eq X hP hPol hφ b c'.1 c.1 _ (hmaps hp).1 (hmaps hp).2 _ v' v

theorem beCell : RayFormIntegralEqCellSum := by
  intro h1a h1b h2 hP K _ _ N X b φ z' β hφ hz' hβ z hz
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hint : ∀ c ∈ z.support, ∀ c' ∈ z'.support, ∀ v' v, Integrable (Function.uncurry
      fun (t : Fin X.q → ℝ) (t' : Fin X.q' → ℝ) => ∫ r in Set.Ioi (0 : ℝ),
        rayIntegrand X b φ c'.1 c.1 (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) (X.pt c.2 t')
          (fun j => c.2 j.succ - c.2 0) v' v r)
      ((volume.restrict (Setup.simp X.q)).prod (volume.restrict (Setup.simp X.q'))) := by
    intro c hc c' hc' v' v
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ContinuousOn.integrableOn_compact ((simp_compact _).prod (simp_compact _))
      (G_cont X h1a h1b h2 hP hPol hφ b c' c (hz'.1 c' hc') (hz.1 c hc) v' v)
  unfold Setup.simplexChainIntegral Setup.productChainIntegral
  have step : ∀ c ∈ z.support,
      (∫ t' in Setup.simp X.q', β (X.pt c.2 t') c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ z c) =
      z'.sum fun c' v' => ∫ t in Setup.simp X.q, ∫ t' in Setup.simp X.q', ∫ r in Set.Ioi (0 : ℝ),
        rayIntegrand X b φ c'.1 c.1 (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) (X.pt c.2 t')
          (fun j => c.2 j.succ - c.2 0) v' (z c) r := by
    intro c hc
    rw [setIntegral_congr_fun (simp_compact _).measurableSet fun t' ht' =>
      hβ _ (pt_mem X _ (hz.1 c hc) t' ht') c.1 _ (z c)]
    simp only [rayForm_eq]
    unfold Finsupp.sum
    beta_reduce
    rw [integral_finsetSum _ (fun c' hc' => ?_)]
    · refine Finset.sum_congr rfl fun c' hc' => ?_
      exact (integral_integral_swap (hint c hc c' hc' _ _)).symm
    · exact (hint c hc c' hc' _ _).integral_prod_right
  rw [Finsupp.sum_congr (g2 := fun c v => z'.sum fun c' v' => ∫ t in Setup.simp X.q, ∫ t' in Setup.simp X.q',
      ∫ r in Set.Ioi (0 : ℝ), rayIntegrand X b φ c'.1 c.1 (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) (X.pt c.2 t')
        (fun j => c.2 j.succ - c.2 0) v' v r) fun c hc => step c hc, Finsupp.sum_comm]
  rfl

end ArtinGalois.RayForm

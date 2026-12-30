import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.SmoothFormReduction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false

section th
variable {J : Type} [Fintype J] [DecidableEq J]

lemma rows_update (B : J → J → J → ℂ) (j : J) (w : J → J → ℂ) (y : J → ℂ) :
    (Matrix.of fun i => Matrix.of (Function.update B j w i) *ᵥ y) =
      (Matrix.of fun i => Matrix.of (B i) *ᵥ y).updateRow j (Matrix.of w *ᵥ y) := by
  ext i k
  by_cases h : i = j
  · subst h; simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, h]

lemma theta_row_smul (α : Frac J) (H : J → J → ℂ) (B : J → J → J → ℂ) (j : J) (c : ℂ) (w : J → J → ℂ) :
    theta α H (Function.update B j (c • w)) = c * theta α H (Function.update B j w) := by
  unfold theta
  rw [← tsum_mul_left]
  congr 1
  funext l
  rw [rows_update, rows_update]
  have e : Matrix.of (c • w) *ᵥ star l = c • (Matrix.of w *ᵥ star l) := by
    rw [show Matrix.of (c • w) = c • Matrix.of w from rfl, Matrix.smul_mulVec]
  rw [e, Matrix.det_updateRow_smul]
  ring

lemma theta_zero (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {i j : J} (hij : i ≠ j) (c : ℂ)
    (h : A i = c • A j) : theta α H A = 0 := by
  unfold theta
  refine (tsum_congr fun l => ?_).trans tsum_zero
  have e : A = Function.update A i (c • A j) := by
    rw [← h, Function.update_eq_self]
  rw [e, rows_update, show Matrix.of (c • A j) = c • Matrix.of (A j) from rfl, Matrix.smul_mulVec,
    Matrix.det_updateRow_smul]
  have hz : ((Matrix.of fun k => Matrix.of (A k) *ᵥ star l).updateRow i (Matrix.of (A j) *ᵥ star l)).det = 0 :=
    Matrix.det_zero_of_row_eq hij (by
      ext k; simp [Matrix.updateRow_apply, hij.symm])
  rw [hz]
  ring

lemma ray_zero (j₀ : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {i : J} (hi : i ≠ j₀) (h : A i = H) :
    ray j₀ α H A = 0 := by
  unfold ray
  have e : ∀ r : ℝ, theta α (r • H) (Function.update (r • A) j₀ H) = 0 := by
    intro r
    refine theta_zero α _ _ hi (r : ℂ) ?_
    rw [Function.update_of_ne hi, Function.update_self, Pi.smul_apply, h]
    ext a b; simp [Complex.real_smul]
  simp only [e]
  exact integral_zero _ _

lemma ray_smul (j₀ : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) {s : ℝ} (hs : 0 < s) :
    ray j₀ α (s • H) (s • A) = ray j₀ α H A := by
  unfold ray
  have e : ∀ r : ℝ, theta α (r • s • H) (Function.update (r • s • A) j₀ (s • H)) =
      (s : ℂ) * theta α ((r * s) • H) (Function.update ((r * s) • A) j₀ H) := by
    intro r
    rw [smul_smul, smul_smul, show (s • H : J → J → ℂ) = (s : ℂ) • H by ext a b; simp [Complex.real_smul],
      theta_row_smul]
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_right_Ioi (fun x => theta α (x • H) (Function.update (x • A) j₀ H)) 0 hs,
    zero_mul, Complex.real_smul]
  push_cast
  field_simp

end th

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma vec_ext (X : Setup K N) (p q : X.δ → ℂ) (h : ∀ w, p ⬝ᵥ w = q ⬝ᵥ w) : p = q := by
  funext s
  simpa [dotProduct_single] using h (Pi.single s 1)

lemma rayForm_equivariant (X : Setup K N) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (z' : X.SimplexChains X.q)
    (hz' : ∀ c' ∈ z'.support, ∀ i, c'.2 i ∈ X.cone) {x' : X.H} (hx' : x' ∈ X.cone) (a' : FiniteAdelicGeneralLinear₂ K N)
    (u : Fin X.q' → X.H) (v : X.δ → ℂ) :
    rayForm₂ X b φ z' x' a' u v = z'.sum fun c' v' => ∫ t in Setup.simp X.q, (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      ray (radialIndex X b) (X.frac P φ c'.1 a' v' v) (fm X (X.pt c'.2 t) x')
        (RayFormVectors X b (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) x' u) := by
  rw [rayForm_eq]
  refine Finsupp.sum_congr fun c' hc' => ?_
  exact setIntegral_congr_fun (simp_compact _).measurableSet fun t ht =>
    G_eq X hP hPol hφ b c'.1 a' _ (pt_mem X _ (hz' c' hc') t ht) hx' u _ v

lemma fm_smul_right₂ (X : Setup K N) (x x' : X.H) (s : ℝ) : fm X x (s • x') = s • fm X x x' := by
  funext i j
  exact congrFun (congrFun (ArtinGaloisProofs.ThetaIntegralHolomorphy.form_smul X x x' s) i) j

lemma Aw_smul_smul (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x x' : X.H)
    (u : Fin X.q' → X.H) (s : ℝ) : RayFormVectors X b e' x (s • x') (s • u) = s • RayFormVectors X b e' x x' u := by
  funext i
  simp only [RayFormVectors, Pi.smul_apply]
  rcases b i with j | j | _
  · exact ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_fst X x x' (e' j) s
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_snd, dform_snd_smul]
  · exact fm_smul_right₂ X x x' s

def RayFormEquivariant : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q) (β : X.ValuedDifferentialForm X.q'), X.IsTest φ →
    X.Cycle true z' → (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) →
    (∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) →
    ∀ g, ∀ x ∈ X.cone, ∀ a v, β (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ true g *ᵥ β x a v

theorem beEqv_of (hG : RayFormEquivariant) : RayFormEquivariantBasic := by
  intro h1a h1b h2 hP K _ _ N X b φ z' β hφ hz' hs hv
  obtain ⟨P, hPol⟩ := (hP K N X).1
  refine ⟨hs, hG h1a h1b h2 hP K N X b φ z' β hφ hz' hs hv, ?_, ?_, ?_⟩
  · intro u hu x hx a
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine vec_ext X _ _ fun w => ?_
    rw [hv x hx, hv x hx]
    have hφu : ∀ (c : FiniteAdelicGeneralLinear₂ K N) (l : GL (Fin N) K), φ (c * iK K N l * (a * u)).val = φ (c * iK K N l * a).val := by
      intro c l
      rw [← mul_assoc, Units.val_mul, (hφ.2.2 u hu _).1]
    simp only [rayForm₂, hφu]
  · intro s hs0 x hx a v
    refine vec_ext X _ _ fun w => ?_
    rw [hv _ (ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hs0 hx), hv x hx, rayForm_equivariant X hP hPol hφ b z' hz'.1 (ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hs0 hx),
      rayForm_equivariant X hP hPol hφ b z' hz'.1 hx]
    refine Finsupp.sum_congr fun c' _ => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [fm_smul_right₂, Aw_smul_smul, ray_smul _ _ _ _ hs0]
  · intro x hx a v i hi
    refine vec_ext X _ _ fun w => ?_
    rw [hv x hx, zero_dotProduct, rayForm_equivariant X hP hPol hφ b z' hz'.1 hx]
    refine Finset.sum_eq_zero fun c' _ => ?_
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    have hne : b.symm (.inr (.inl i)) ≠ radialIndex X b := by
      simp [radialIndex]
    have hrow : RayFormVectors X b (fun j => c'.2 j.succ - c'.2 0) (X.pt c'.2 t) x v (b.symm (.inr (.inl i))) =
        fm X (X.pt c'.2 t) x := by
      simp only [RayFormVectors, Equiv.apply_symm_apply, Sum.elim_inr, Sum.elim_inl, hi]
      exact dform_rad X _ _
    rw [ray_zero _ _ _ _ hne hrow, mul_zero]

end ArtinGalois.RayForm

import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

variable {κ : ArchimedeanType}

lemma gl_val {g : M2} (h : g.det ≠ 0) (i j) : (gl g : Matrix (Fin 2) (Fin 2) ℝ) i j = g i j := by
  simp [gl, h]
lemma gl_det {g : M2} (h : g.det ≠ 0) : (gl g).det.val = (g.det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [gl_val h]; push_cast; rfl

lemma act_add (f f' : ℍ → ℂ) (g : M2) : act κ (f + f') g = act κ f g + act κ f' g := by
  simp [act, SlashAction.add_slash]
lemma act_zero (g : M2) : act κ 0 g = 0 := by simp [act]
lemma act_sum {ι} (s : Finset ι) (f : ι → ℍ → ℂ) (g : M2) : act κ (∑ i ∈ s, f i) g = ∑ i ∈ s, act κ (f i) g := by
  simp [act, Finset.smul_sum]
lemma act_smul (c : ℂ) (f : ℍ → ℂ) {g : M2} (h : 0 < g.det) : act κ (c • f) g = c • act κ f g := by
  have : (0:ℝ) < (gl g).det.val := by rw [gl_det h.ne']; exact_mod_cast h
  simp only [act, ModularForm.smul_slash, σ, ite_eq_left this]; rw [smul_comm]; rfl
lemma act_smul' (c : ℂ) (f : ℍ → ℂ) {g : M2} (h : g.det < 0) : act κ (c • f) g = conj c • act κ f g := by
  have : ¬ (0:ℝ) < (gl g).det.val := by rw [gl_det h.ne, not_lt]; exact_mod_cast h.le
  simp only [act, ModularForm.smul_slash, σ, ite_eq_right this]; rw [smul_comm]; rfl

lemma act_apply (f : ℍ → ℂ) {g : M2} (h : 0 < g.det) (z : ℍ) : act κ f g z =
    (√(g.det : ℝ) : ℂ) ^ κ.k * f (ofComplex ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1))) * (g 1 0 * z + g 1 1 : ℂ) ^ (-κ.k) := by
  have h' : (0:ℝ) < g.det := by exact_mod_cast h
  have hp : (0:ℝ) < (gl g).det.val := by rw [gl_det h.ne']; exact h'
  have e : gl g • z = ofComplex ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) := by
    rw [← ofComplex_apply (gl g • z), coe_smul_of_det_pos hp]
    simp [num, denom, gl_val h.ne']
  have s0 : (√(g.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h').ne'
  have s2 : ((g.det : ℝ) : ℂ) = (√(g.det : ℝ) : ℂ) ^ (2:ℤ) := by
    rw [zpow_ofNat, ← ofReal_pow, Real.sq_sqrt h'.le]
  simp only [act, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, σ, ite_eq_left h', e, gl_det h.ne', abs_of_pos h', denom, gl_val h.ne']
  rw [s2, ← zpow_mul, show κ.k = (2 - κ.k) + 2 * (κ.k - 1) by ring, zpow_add₀ s0]
  simp only [ContinuousAlgEquiv.refl_apply, ofReal_ratCast]
  ring_nf

def q (γ : SL(2, ℤ)) : M2 := γ.1.map (↑)
lemma q_det (γ : SL(2, ℤ)) : (q γ).det = 1 := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this ⊢
  simp only [q, Matrix.map_apply]; exact_mod_cast this
lemma act_q (f : ℍ → ℂ) (γ : SL(2, ℤ)) : act κ f (q γ) = f ∣[κ.k] γ := by
  have : gl (q γ) = (γ : GL (Fin 2) ℝ) := by
    ext i j; rw [gl_val (by simp [q_det])]; simp [q]
  simp [act, q_det, this, ModularForm.SL_slash]

lemma sq_pos {d : ℕ} (h : 0 < d) : (√(d : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast h)).ne'
lemma sq_sq (d : ℕ) : (√(d : ℝ) : ℂ) * √(d : ℝ) = d := by
  rw [← ofReal_mul, Real.mul_self_sqrt d.cast_nonneg]; simp
@[simp] lemma diagMatrix_det (x y : ℚ) : (dg x y).det = x * y := by simp [dg]
@[simp] lemma up_det (x : ℚ) : (up x).det = 1 := by simp [up]
@[simp] lemma frickeMatrix_det (N : ℕ) : (om N).det = N := by simp [om]

lemma act_dil (f : ℍ → ℂ) {d : ℕ} (h : 0 < d) : act κ f (dg d 1) = (√(d : ℝ) : ℂ) ^ κ.k • dilateUpperHalfPlane f d := by
  ext z; rw [act_apply f (by simpa using h)]; simp [dg, dilateUpperHalfPlane]
lemma act_A (f : ℍ → ℂ) {d : ℕ} (h : 0 < d) (j : ℕ) (z : ℍ) :
    act κ f (dg 1 d * up j) z = (√(d : ℝ) : ℂ) ^ (-κ.k) * f (ofComplex ((z + j) / d)) := by
  rw [act_apply f (by simpa using h)]
  have := sq_pos h
  simp [dg, up]
  generalize f _ = w
  rw [← sq_sq d]; rw [mul_zpow]; field_simp
lemma act_J (f : ℍ → ℂ) (z : ℍ) : act κ f (dg (-1) 1) z = conj (f (J • z)) := by
  have : gl (dg (-1) 1) = J := by
    ext i j; rw [gl_val (by simp)]; fin_cases i <;> fin_cases j <;> simp [dg]
  simp [act, this, ModularForm.slash_apply]
lemma apply_neg_inv_eq_act_frickeMatrix (f : ℍ → ℂ) {N : ℕ} (h : 0 < N) (z : ℍ) :
    f (ofComplex (-1 / (N * z))) = (√(N : ℝ) * z : ℂ) ^ κ.k * act κ f (om N) z := by
  rw [act_apply f (by simpa using h)]
  have := sq_pos h
  have := z.ne_zero
  simp [om]
  generalize f _ = w
  rw [← sq_sq N]; simp only [mul_zpow]; field_simp

variable {N : ℕ} {χ : DirichletCharacter ℂ N}
lemma hecke_eq (f : ℍ → ℂ) {p : ℕ} (h : 0 < p) : (√(p : ℝ) : ℂ) • hecke κ χ f p =
    χ p • act κ f (dg p 1) + ∑ j ∈ .range p, act κ f (dg 1 p * up j) := by
  ext z
  have s := sq_pos h
  simp only [act_dil f h, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, act_A f h, hecke, smul_eq_mul, dilateUpperHalfPlane, ← Finset.mul_sum]
  generalize f _ = w
  generalize (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) = v
  have := sq_sq p
  generalize (√(p : ℝ) : ℂ) = r at *
  rw [← this, mul_zpow, zpow_sub_one₀ s, zpow_neg]
  have := zpow_ne_zero κ.k s
  field_simp

variable (κ χ) in
def T (p : ℕ) : Module.End ℂ (ℍ → ℂ) where
  toFun f := hecke κ χ f p
  map_add' f g := by ext z; simp only [hecke, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c f := by ext z; simp only [hecke, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring
variable (κ) in
def R : Module.End ℂ (ℍ → ℂ) where
  toFun := κ.refl
  map_add' f g := by cases κ <;> rfl
  map_smul' c f := by cases κ <;> rfl
def D (d : ℕ) : Module.End ℂ (ℍ → ℂ) where
  toFun f := dilateUpperHalfPlane f d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma refl_refl (f : ℍ → ℂ) : κ.refl (κ.refl f) = f := by
  cases κ
  · rfl
  · ext z; simp only [ArchimedeanType.refl, ← mul_smul, ← sq, J_sq, one_smul]
lemma dil_one (f : ℍ → ℂ) : dilateUpperHalfPlane f 1 = f := by ext z; simp [dilateUpperHalfPlane]
lemma dil_dil (f : ℍ → ℂ) {d : ℕ} (hd : 0 < d) (e : ℕ) : dilateUpperHalfPlane (dilateUpperHalfPlane f e) d = dilateUpperHalfPlane f (e * d) := by
  ext z
  have : 0 < ((d : ℂ) * z).im := by simpa using mul_pos (by exact_mod_cast hd : (0:ℝ) < d) z.im_pos
  simp [dilateUpperHalfPlane, ofComplex_apply_of_im_pos this, mul_assoc]

variable (κ χ) in
def S : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ V κ ∧ ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f}
  add_mem' {f g} a b := ⟨add_mem a.1 b.1, fun γ h => by rw [SlashAction.add_slash, a.2 γ h, b.2 γ h, smul_add]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' c f a := ⟨Submodule.smul_mem _ c a.1, fun γ h => by rw [ModularForm.SL_smul_slash, a.2 γ h, smul_comm]⟩

lemma ex_lin {f g : ℍ → ℂ} {c d} (x : ℂ) (a : Expands κ f c) (b : Expands κ g d) : Expands κ (x • f + g) (x • c + d) := by
  obtain ⟨a0, ⟨A, a1⟩, a2⟩ := a
  obtain ⟨b0, ⟨B, b1⟩, b2⟩ := b
  refine ⟨by simp [a0, b0], ⟨‖x‖ * A + B, fun n => (norm_add_le _ _).trans (add_le_add ?_ (b1 n))⟩, fun z => ?_⟩
  · simpa using mul_le_mul_of_nonneg_left (a1 n) (norm_nonneg x)
  · convert ((a2 z).mul_left x).add (b2 z) using 1
    · ext n; simp; ring
    · simp; ring
lemma ex_zero : Expands κ 0 0 := ⟨rfl, ⟨0, by simp⟩, fun z => by simpa using hasSum_zero⟩
lemma ex_smul {f : ℍ → ℂ} {c} (x : ℂ) (a : Expands κ f c) : Expands κ (x • f) (x • c) := by
  simpa using ex_lin x a ex_zero
lemma ex_ext {f g : ℍ → ℂ} {c} (a : Expands κ f c) (b : Expands κ g c) : f = g := by
  ext z
  have : (√z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 z.im_pos).ne'
  exact mul_left_cancel₀ (zpow_ne_zero _ this) ((a.2.2 z).unique (b.2.2 z))

lemma proj_abs {E : Type} [AddCommGroup E] [Module ℂ E] (P : InnerProductSpace.Core ℂ E) (X : Submodule ℂ E) [FiniteDimensional ℂ X] (f : E) :
    ∃ x ∈ X, ∀ y ∈ X, P.inner y (f - x) = 0 := by
  letI := P
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore _
  obtain ⟨x, hx, h⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := X) f
  exact ⟨x, hx, fun y hy => h y hy⟩

end GeneralLinearForms.ClassicalNewforms.Hecke

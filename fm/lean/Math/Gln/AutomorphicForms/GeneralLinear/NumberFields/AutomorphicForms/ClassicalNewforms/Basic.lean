import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
variable (κ : ArchimedeanType) (f : ℍ → ℂ) {g h : M2}

lemma gl_apply (hg : g.det ≠ 0) (i j : Fin 2) : gl g i j = (g i j : ℝ) := by simp [gl, hg]
lemma gl_det (hg : g.det ≠ 0) : (gl g).det.val = (g.det : ℝ) := by
  simp [Matrix.det_fin_two, gl_apply hg]
lemma gl_mul (hg : g.det ≠ 0) (hh : h.det ≠ 0) : gl (g * h) = gl g * gl h := by
  ext i j
  rw [gl_apply (by simp [hg, hh])]
  simp [Matrix.mul_apply, gl_apply hg, gl_apply hh]
lemma gl_one : gl 1 = 1 := by
  ext i j; rw [gl_apply (by simp)]; fin_cases i <;> fin_cases j <;> simp
def zq (γ : SL(2, ℤ)) : M2 := γ.1.map (Int.cast)
@[simp] lemma ratCastSL_apply (γ : SL(2, ℤ)) (i j : Fin 2) : zq γ i j = (γ i j : ℚ) := rfl
@[simp] lemma det_zq (γ : SL(2, ℤ)) : (zq γ).det = 1 := by
  have := γ.det_coe; rw [Matrix.det_fin_two] at this ⊢; simp only [ratCastSL_apply]; exact_mod_cast this
lemma ratCastSL_mul (γ δ : SL(2, ℤ)) : zq (γ * δ) = zq γ * zq δ := by ext i j; simp [Matrix.mul_apply]
lemma ratCastSL_eq (γ : SL(2, ℤ)) : zq γ = !![(γ 0 0 : ℚ), γ 0 1; γ 1 0, γ 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gl_ratCastSL (γ : SL(2, ℤ)) : gl (zq γ) = (γ : GL (Fin 2) ℝ) := by
  ext i j; rw [gl_apply (by simp)]; simp
lemma act_ratCastSL_eq_slash (γ : SL(2, ℤ)) : act κ f (zq γ) = f ∣[κ.k] γ := by
  simp [act, gl_ratCastSL, ModularForm.SL_slash]
def sl (a b c d : ℤ) (H : a * d - b * c = 1) : SL(2, ℤ) := ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using H⟩
@[simp] lemma sl_val (a b c d : ℤ) (H : a * d - b * c = 1) : (sl a b c d H).1 = !![a, b; c, d] := rfl
lemma zq_sl_eq_matrix (a b c d : ℤ) (H : a * d - b * c = 1) : zq (sl a b c d H) = !![(a : ℚ), b; c, d] := by rw [ratCastSL_eq]; simp
lemma act_int (a b c d : ℤ) (H : a * d - b * c = 1) : act κ f !![(a : ℚ), b; c, d] = f ∣[κ.k] sl a b c d H := by
  rw [← act_ratCastSL_eq_slash, zq_sl_eq_matrix]
@[simp] lemma det_up (x : ℚ) : (up x).det = 1 := by simp [up]
@[simp] lemma det_diagMatrix (x y : ℚ) : (dg x y).det = x * y := by simp [dg]
@[simp] lemma det_frickeMatrix (N : ℕ) : (om N).det = N := by simp [om]
lemma gl_J : gl (dg (-1) 1) = J := by
  ext i j; rw [gl_apply (by simp)]; fin_cases i <;> fin_cases j <;> simp [dg]
lemma σ_pos (hg : 0 < g.det) (z : ℂ) : σ (gl g) z = z := by
  have : 0 < (gl g).det.val := by rw [gl_det hg.ne']; exact_mod_cast hg
  simp only [σ, ite_eq_left this]; rfl
lemma σ_neg' (hg : g.det < 0) (z : ℂ) : σ (gl g) z = conj z := by
  have : ¬ 0 < (gl g).det.val := by rw [gl_det hg.ne]; exact_mod_cast hg.le.not_gt
  simp only [σ, ite_eq_right this]; rfl
lemma denom_gl (hg : g.det ≠ 0) (z : ℂ) : denom (gl g) z = g 1 0 * z + g 1 1 := by simp [denom, gl_apply hg]
lemma coe_gl_smul (hg : 0 < g.det) (z : ℍ) : ((gl g • z : ℍ) : ℂ) = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  rw [UpperHalfPlane.coe_smul, σ_pos hg, denom_gl hg.ne']; simp [num, gl_apply hg.ne']
lemma gl_smul (hg : 0 < g.det) (z : ℍ) : gl g • z = ofComplex ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) := by
  rw [← coe_gl_smul hg, ofComplex_apply]
lemma act_apply' (hg : g.det ≠ 0) (z : ℍ) : act κ f g z =
    (√|(g.det : ℝ)| : ℂ) ^ κ.k * σ (gl g) (f (gl g • z)) * (g 1 0 * z + g 1 1 : ℂ) ^ (-κ.k) := by
  have h0 : (0 : ℝ) < |(g.det : ℝ)| := abs_pos.2 (by exact_mod_cast hg)
  have h1 : (√|(g.det : ℝ)| : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h0).ne'
  have h2 : ((|(g.det : ℝ)| : ℝ) : ℂ) = (√|(g.det : ℝ)| : ℂ) ^ (2 : ℤ) := by
    rw [zpow_ofNat]; exact_mod_cast (Real.sq_sqrt h0.le).symm
  have h3 : (√|(g.det : ℝ)| : ℂ) ^ κ.k = (√|(g.det : ℝ)| : ℂ) ^ (2 - κ.k) * ((|(g.det : ℝ)| : ℝ) : ℂ) ^ (κ.k - 1) := by
    rw [h2, ← zpow_mul, ← zpow_add₀ h1]; congr 1; ring
  simp only [act, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, gl_det hg, denom_gl hg]
  rw [h3]; ring
lemma act_apply (hg : 0 < g.det) (z : ℍ) : act κ f g z =
    (√(g.det : ℝ) : ℂ) ^ κ.k * f (gl g • z) * (g 1 0 * z + g 1 1 : ℂ) ^ (-κ.k) := by
  rw [act_apply' κ f hg.ne', σ_pos hg, abs_of_pos (by exact_mod_cast hg)]
lemma act_J (z : ℍ) : act κ f (dg (-1) 1) z = conj (f (J • z)) := by
  rw [act_apply' κ f (by simp), σ_neg' (by simp), gl_J]; simp [dg]
lemma act_mul (hg : g.det ≠ 0) (hh : h.det ≠ 0) : act κ f (g * h) = act κ (act κ f g) h := by
  simp only [act, gl_mul hg hh, SlashAction.slash_mul, ModularForm.smul_slash, map_zpow₀, σ_ofReal, smul_smul, Matrix.det_mul]
  congr 1
  rw [← mul_zpow, ← ofReal_mul, ← Real.sqrt_mul (abs_nonneg _), ← abs_mul]; push_cast; ring_nf
lemma act_one : act κ f 1 = f := by simp [act, gl_one]
lemma act_add (f' : ℍ → ℂ) (g : M2) : act κ (f + f') g = act κ f g + act κ f' g := by simp [act]
lemma act_neg (g : M2) : act κ (-f) g = -act κ f g := by simp [act]
lemma act_sub (f' : ℍ → ℂ) (g : M2) : act κ (f - f') g = act κ f g - act κ f' g := by
  simp [sub_eq_add_neg, act_add, act_neg]
@[simp] lemma act_zero (g : M2) : act κ 0 g = 0 := by simp [act]
lemma act_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (g : M2) : act κ (∑ i ∈ s, F i) g = ∑ i ∈ s, act κ (F i) g := by
  simp [act, Finset.smul_sum]
lemma act_smul' (c : ℂ) (g : M2) : act κ (c • f) g = σ (gl g) c • act κ f g := by
  simp only [act, ModularForm.smul_slash]; rw [smul_comm]
lemma act_smul (c : ℂ) (hg : 0 < g.det) : act κ (c • f) g = c • act κ f g := by rw [act_smul', σ_pos hg]
lemma act_smul_neg (c : ℂ) (hg : g.det < 0) : act κ (c • f) g = conj c • act κ f g := by rw [act_smul', σ_neg' hg]
def actLinearMap₅ (hg : 0 < g.det) : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) := ⟨⟨(act κ · g), fun _ _ => act_add ..⟩, fun _ _ => act_smul _ _ _ hg⟩
@[simp] lemma actLinearMap_apply₂ (hg : 0 < g.det) : actLinearMap₅ κ hg f = act κ f g := rfl
lemma act_scalar {x : ℚ} (hx : 0 < x) : act κ f (dg x x) = f := by
  have h : 0 < (dg x x).det := by simpa using hx.ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  ext z
  rw [act_apply κ f h, gl_smul h]
  simp [dg, Real.sqrt_mul_self (show (0 : ℝ) ≤ x by exact_mod_cast hx.le), hx']
  field_simp
lemma act_up (x : ℚ) (z : ℍ) : act κ f (up x) z = f ((x : ℝ) +ᵥ z) := by
  rw [act_apply κ f (by simp), show gl (up x) • z = (x : ℝ) +ᵥ z from
    UpperHalfPlane.ext (by rw [coe_gl_smul (by simp)]; simp [up, add_comm])]
  simp [up]
lemma act_dil {d : ℕ} (hd : 0 < d) : act κ f (dg d 1) = (√(d : ℝ) : ℂ) ^ κ.k • dilateUpperHalfPlane f d := by
  have h : 0 < (dg d 1).det := by simpa using hd
  ext z; rw [act_apply κ f h, gl_smul h]; simp [dg, dilateUpperHalfPlane]
lemma sqrt_ne {d : ℕ} (hd : 0 < d) : (√(d : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
lemma sqrt_sq' (d : ℕ) : (d : ℂ) = (√(d : ℝ) : ℂ) ^ (2 : ℤ) := by
  rw [zpow_ofNat]; exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg d)).symm
lemma dil_eq {d : ℕ} (hd : 0 < d) : dilateUpperHalfPlane f d = (√(d : ℝ) : ℂ) ^ (-κ.k) • act κ f (dg d 1) := by
  rw [act_dil κ f hd, smul_smul, ← zpow_add₀ (sqrt_ne hd)]; simp
lemma act_diagMatrix_mul_upperUnipotent {d : ℕ} (hd : 0 < d) (x : ℚ) (z : ℍ) :
    act κ f (dg 1 d * up x) z = (√(d : ℝ) : ℂ) ^ (-κ.k) * f (ofComplex ((z + x) / d)) := by
  have h : 0 < (dg 1 d * up x).det := by simpa using hd
  have e : (√(d : ℝ) : ℂ) ^ (-κ.k) = (√(d : ℝ) : ℂ) ^ κ.k * (d : ℂ) ^ (-κ.k) := by
    rw [sqrt_sq' d, ← zpow_mul, ← zpow_add₀ (sqrt_ne hd)]; congr 1; ring
  rw [act_apply κ f h, gl_smul h, e]; simp [dg, up]; ring
lemma act_frickeMatrix_apply {N : ℕ} (hN : 0 < N) (z : ℍ) :
    act κ f (om N) z = (√(N : ℝ) * z : ℂ) ^ (-κ.k) * f (ofComplex (-1 / (N * z))) := by
  have h : 0 < (om N).det := by simpa using hN
  have e : (√(N : ℝ) : ℂ) ^ (-κ.k) = (√(N : ℝ) : ℂ) ^ κ.k * (N : ℂ) ^ (-κ.k) := by
    rw [sqrt_sq' N, ← zpow_mul, ← zpow_add₀ (sqrt_ne hN)]; congr 1; ring
  rw [act_apply κ f h, gl_smul h, mul_zpow, e]; simp [om, mul_zpow]; ring
lemma hecke_eq {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : 0 < p) : hecke κ χ f p =
    (√(p : ℝ) : ℂ)⁻¹ • (χ p • act κ f (dg p 1) + ∑ j ∈ .range p, act κ f (dg 1 p * up j) ) := by
  ext z
  have := sqrt_ne hp
  simp only [hecke, act_dil κ f hp, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, act_diagMatrix_mul_upperUnipotent κ f hp, smul_eq_mul, dilateUpperHalfPlane,
    ← Finset.mul_sum, Rat.cast_natCast]
  generalize f (ofComplex (p * z)) = A, ∑ j ∈ .range p, f (ofComplex ((z + j) / p)) = B
  rw [sqrt_sq' p]; generalize (√(p : ℝ) : ℂ) = s at this ⊢
  rw [← zpow_mul, mul_comm 2, zpow_mul, zpow_sub_one₀ this, zpow_neg]
  have := zpow_ne_zero κ.k this
  simp only [zpow_ofNat]; field_simp
lemma act_slash (hg : g.det ≠ 0) {γ δ : SL(2, ℤ)} (H : g * zq γ = zq δ * g) : act κ f g ∣[κ.k] γ = act κ (f ∣[κ.k] δ) g := by
  rw [← act_ratCastSL_eq_slash, ← act_ratCastSL_eq_slash, ← act_mul κ f hg (by simp), H, act_mul κ f (by simp) hg]
lemma zq_T_eq_up_one : zq ModularGroup.T = up 1 := by rw [ratCastSL_eq]; simp [ModularGroup.T, up]
lemma slash_iff {k : ℤ} (γ : SL(2, ℤ)) (c : ℂ) : f ∣[k] γ = c • f ↔ ∀ z : ℍ, f (γ • z) = c * (γ 1 0 * z + γ 1 1 : ℂ) ^ k * f z := by
  rw [funext_iff]; refine forall_congr' fun z => ?_
  have := zpow_ne_zero k (denom_ne_zero (γ : GL (Fin 2) ℝ) z)
  rw [ModularForm.SL_slash_apply, zpow_neg, mul_inv_eq_iff_eq_mul₀ this, ModularGroup.denom_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_right_comm c (f z)]
variable {κ f} in
lemma IsForm.slash {N : ℕ} {χ : DirichletCharacter ℂ N} (H : IsForm κ χ f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    f ∣[κ.k] γ = χ (γ 1 1) • f := by
  rw [slash_iff]; intro z
  cases κ with
  | hol w => exact_mod_cast H.2 γ hγ z
  | maass t => simpa [ArchimedeanType.k] using H.modular γ hγ z
variable {κ f} in
lemma IsForm.act_up_one {N : ℕ} {χ : DirichletCharacter ℂ N} (H : IsForm κ χ f) : act κ f (up 1) = f := by
  rw [← zq_T_eq_up_one, act_ratCastSL_eq_slash, H.slash (by rw [Gamma0_mem]; simp [ModularGroup.T])]; simp [ModularGroup.T]
lemma J_J (z : ℍ) : J • J • z = z := by rw [← mul_smul, ← sq, J_sq, one_smul]
@[simp] lemma refl_refl : κ.refl (κ.refl f) = f := by cases κ <;> simp [ArchimedeanType.refl, J_J]
lemma refl_add (f' : ℍ → ℂ) : κ.refl (f + f') = κ.refl f + κ.refl f' := by cases κ <;> rfl
lemma refl_sub (f' : ℍ → ℂ) : κ.refl (f - f') = κ.refl f - κ.refl f' := by cases κ <;> rfl
lemma refl_neg : κ.refl (-f) = -κ.refl f := by cases κ <;> rfl
lemma refl_smul (c : ℂ) : κ.refl (c • f) = c • κ.refl f := by cases κ <;> rfl
@[simp] lemma refl_zero : κ.refl 0 = 0 := by cases κ <;> rfl
def reflLinearMap : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) := ⟨⟨κ.refl, refl_add κ⟩, fun _ _ => refl_smul ..⟩
@[simp] lemma reflLinearMap_apply : reflLinearMap κ f = κ.refl f := rfl
lemma refl_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) : κ.refl (∑ i ∈ s, F i) = ∑ i ∈ s, κ.refl (F i) := map_sum (reflLinearMap κ) F s
lemma refl_maass (t : ℝ) : (ArchimedeanType.maass t).refl f = star (act (.maass t) f (dg (-1) 1)) := by
  ext z; simp [act_J, ArchimedeanType.refl]

end GeneralLinearForms.ClassicalNewforms

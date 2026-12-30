import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Defs

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open TensorProduct GreenClassMap
variable {C A ι κ : Type} [CommRing C] [Algebra ℂ C] [CommRing A] [Algebra ℂ A] {G : GreenClassMap C A} {f g r r' : C} {c c' : A}

theorem null_of {ω} (h : ∀ k, G.eval (1 ⊗ₜ k * ω) = 0) : ω ∈ G.null := fun k => by
  induction k with
  | tmul a k => rw [← mul_one a, ← smul_eq_mul a, ← smul_tmul', smul_mul_assoc, map_smul, h, smul_zero]
  | add _ _ x y => rw [add_mul, map_add, x, y, add_zero]

theorem tmul_null (h : ∀ k, G.a (k * r) * c = 0) : c ⊗ₜ r ∈ G.null := null_of fun k => by simpa [eval, mul_comm] using h k

theorem one_null : G.a 1 ⊗ₜ r ∈ G.null := tmul_null fun _ => (mul_comm ..).trans (G.one _)

theorem leibniz (f g h) : G.bracket (f * g) h - (1 ⊗ₜ f * G.bracket g h + 1 ⊗ₜ g * G.bracket f h) ∈ G.null := null_of fun k => by
  simp only [bracket, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul, map_sub, map_add, eval, LinearMap.liftBaseChange_tmul, smul_eq_mul]
  linear_combination (norm := ring_nf) G.third k f g h

variable (G) in
def val : C →+* A ⊗[ℂ] C ⧸ G.null := (Ideal.Quotient.mk _).comp Algebra.TensorProduct.includeRight.toRingHom
variable (G) in
def br (f g : C) := Ideal.Quotient.mk G.null (G.bracket f g)

theorem bracket_comm₂ : br G f g = br G g f := by rw [br, br, bracket, bracket, mul_comm, sub_right_comm]

theorem br_mul_left : br G (f * g) r = val G f * br G g r + val G g * br G f r := Ideal.Quotient.eq.2 (leibniz f g r)

theorem br_mul_right : br G r (f * g) = val G f * br G r g + val G g * br G r f := by simp only [bracket_comm₂ (f := r), br_mul_left]

theorem flat_mul (h : G.flat r c ∈ G.null) (k : G.flat r' c' ∈ G.null) : G.flat (r * r') (c + c') ∈ G.null := by
  let e := (Ideal.Quotient.mk G.null).comp Algebra.TensorProduct.includeLeftRingHom
  have split (a f) : Ideal.Quotient.mk G.null (a ⊗ₜ f) = e a * val G f := by simp [e, val, ← map_mul]
  have iff {r c} : G.flat r c ∈ G.null ↔ 2 * e (G.a r) * val G r + 2 * e c * val G r ^ 2 - br G r r = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← smul_eq_zero_iff_right (two_ne_zero (α := ℂ)), ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, flat, smul_add, smul_sub, smul_inv_smul₀ two_ne_zero]
    simp only [two_smul, Ideal.Quotient.mkₐ_eq_mk, map_add, map_sub, split, map_pow, br]; ring_nf
  have : br G r r' = e (G.a (r * r')) - e (G.a r) * val G r' - e (G.a r') * val G r := by simp only [br, bracket, map_sub, split, map_one, mul_one]
  rw [iff] at h k ⊢; simp only [br_mul_left, br_mul_right, map_mul, map_add, bracket_comm₂ (f := r') (g := r)]
  linear_combination val G r' ^ 2 * h + val G r ^ 2 * k - 2 * val G r * val G r' * this

theorem flat_congr (h : G.flat r c ∈ G.null) (k : (c' - c) ⊗ₜ r ∈ G.null) : G.flat r c' ∈ G.null := by
  convert add_mem h (G.null.mul_mem_left (1 ⊗ₜ r) k) using 1; simp [flat, sq, add_assoc, ← add_tmul]

theorem bracket_const (x : ℂ) : G.bracket f (x • 1) ∈ G.null := by simpa [bracket, smul_tmul] using one_null (G := G) (r := x • f)

theorem agree_smul {M : Matrix ι ι C} {N : Matrix κ κ C} (h : G.Agree M N) (r r' : C) : G.Agree (r • M) (r' • N) := by
  suffices ∀ {f g f' g'}, G.cross f g f' g' ∈ G.null → G.cross (r * f) (r * g) (r' * f') (r' * g') ∈ G.null from fun _ _ _ _ _ _ => (h ..).imp this this
  have iff {f g f' g'} : G.cross f g f' g' ∈ G.null ↔ val G (g * g') * br G f f' - val G (g * f') * br G f g' - val G (f * g') * br G g f' + val G (f * f') * br G g g' = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.symm
  intro f g f' g'; simp only [iff, br_mul_left, br_mul_right, map_mul]; intro h; linear_combination val G r ^ 2 * val G r' ^ 2 * h

theorem agree_const (M : Matrix ι ι C) (N : Matrix κ κ ℂ) : G.Agree M (N.map (· • 1)) :=
  have {f g} {x y : ℂ} : G.cross f g (x • 1) (y • 1) ∈ G.null := by
    refine add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_ <;> exact G.null.mul_mem_left _ (bracket_const _)
  fun _ _ _ _ _ _ => ⟨this, this⟩

variable [Fintype ι] [Fintype κ] {M N : Matrix ι ι C}

theorem ray_smul (h : G.IsRay M c) (k : G.flat r c' ∈ G.null) : G.IsRay (r • M) (c + c') :=
  ⟨fun i j k l => by dsimp; linear_combination r ^ 2 * h.1 i j k l, fun s t => by simpa [Finset.sum_mul, mul_comm r] using flat_mul (h.2 s t) k⟩

theorem ray_sub (h : G.IsRay M c) (e : κ → ι) : G.IsRay (M.submatrix e e) c := ⟨fun _ _ _ _ => h.1 .., fun s t => by
  classical
  have push (s : κ → ℂ) (v : ι → C) : ∑ i, (∑ a, if e a = i then s a else 0) • v i = ∑ a, s a • v (e a) := by simp [Finset.sum_smul, Finset.sum_comm (γ := ι)]
  simpa only [mul_smul, ← Finset.smul_sum, push] using! h.2 (fun i => ∑ a, if e a = i then s a else 0) fun i => ∑ a, if e a = i then t a else 0⟩

theorem ray_const (v : ι → ℂ) : G.IsRay ((Matrix.vecMulVec v v).map (· • 1)) 0 := ⟨fun _ _ _ _ => by simp [Matrix.vecMulVec, smul_smul]; ring_nf, fun s t => by
  simp only [Matrix.map_apply, smul_smul, ← Finset.sum_smul, flat, zero_tmul, add_zero, map_smul, smul_tmul]
  exact sub_mem one_null (Submodule.smul_of_tower_mem _ _ (bracket_const _))⟩

theorem ray_sq (h : G.IsRay M c) : M * M = M.trace • M := by ext i j; simp only [Matrix.mul_apply, h.1 i _ _ j, ← Finset.mul_sum]; exact mul_comm ..

theorem map_mul_eq_zero [StarRing C] [StarRing A] {A' : Type} [CommRing A'] [Algebra ℂ A'] {G : GreenClassMap C A'} {c c'} (π : C →ₐ[ℂ] A) (e : ∀ f, π (star f) = star (π f)) (real : ∀ f : A, f * star f = 0 → f = 0)
    (h : G.IsRay M c) (k : G.IsRay N c') (x : M.IsHermitian) (y : N.IsHermitian) (t : π (M * N).trace = 0) : (M * N).map π = 0 ∧ (N * M).map π = 0 := by
  suffices (M * N).map π = 0 from ⟨this, by simpa only [← Matrix.conjTranspose_map π e, Matrix.conjTranspose_mul, x.eq, y.eq, Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose this⟩
  ext i j; refine real _ (.trans ?_ (mul_eq_zero_of_right (π (M i i * N j j)) t))
  rw [Matrix.map_apply, ← e, ← map_mul, ← map_mul]; congr 1
  simp only [Matrix.mul_apply, star_sum, star_mul', x.apply, y.apply, Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_mul_mul_comm, h.1 i b a i, k.1 b j j a]; ring

theorem mul_eq_zero_of_trace [StarRing C] (real : ∀ f : C, f * star f = 0 → f = 0) : G.IsRay M c → G.IsRay N c' → M.IsHermitian → N.IsHermitian → (M * N).trace = 0 → M * N = 0 ∧ N * M = 0 :=
  map_mul_eq_zero (.id ℂ C) (fun _ => rfl) real

end FormsAsCovers.Summit.Height.Step

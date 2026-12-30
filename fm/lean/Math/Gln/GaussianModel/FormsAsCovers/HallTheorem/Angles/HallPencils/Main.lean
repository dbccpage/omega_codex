import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.UniformApproximateHomomorphism

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound
open GaussianFoundations.Laurent (OpField lin)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {F : Type} [OpField F] {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type 1} {V : J → Type 1} [∀ j, Category.{0} (V j)] [∀ j, Abelian (V j)]
  [∀ j, SemiLength (V j)] [∀ j, Acts F (V j)] {g g' g'' : ∀ j, Pencil ι (V j) → ℝ} {c d : ℝ}

theorem ExplicitWith.of_limit (h : ∀ η > 0, ∃ g', ExplicitWith F c g' ∧ ∀ j A, |g' j A - g j A| ≤ η * A.size) : ExplicitWith F c g :=
  ⟨(h 1 one_pos).choose_spec.1.1, fun _ p =>
    let ⟨g', e, near⟩ := h _ (half_pos p)
    (e.2 _ (half_pos p)).imp fun _ h j A => (abs_sub_le _ (g' j A) _).trans (by linarith [h j A, near j A])⟩

theorem ExplicitWith.add (h : ExplicitWith F c g) (h' : ExplicitWith F d g') : ExplicitWith F (c + d) fun j A => g j A + g' j A := by
  refine ⟨add_nonneg h.1 h'.1, fun η p => ?_⟩
  obtain ⟨y, a⟩ := h.2 _ (half_pos p)
  obtain ⟨x, b⟩ := h'.2 _ (half_pos p)
  refine (y.exists_mix V x (div_nonneg h.1 (add_nonneg h.1 h'.1)) (div_le_one_of_le₀ (by simpa using h'.1) (add_nonneg h.1 h'.1))).imp fun z e j A => ?_
  have : (c + d) * (c / (c + d)) = c := mul_div_cancel_of_imp' fun _ => by linarith [h.1, h'.1]
  exact le_of_eq_of_le (congrArg _ (by rw [e]; linear_combination (y.corank A - x.corank A) * this))
    ((abs_add_le ..).trans ((add_le_add (a j A) (b j A)).trans (by linarith)))

theorem ExplicitWith.mono (h : ExplicitWith F c g) (l : c ≤ d) : ExplicitWith F d g := by
  simpa using h.add (g' := fun _ _ => 0) ⟨sub_nonneg.2 l, fun _ p => ⟨0, fun _ A => by simpa [Model.corank] using mul_nonneg p.le A.size_nonneg⟩⟩

theorem ExplicitWith.const_mul (h : ExplicitWith F d g) (p : 0 ≤ c) : ExplicitWith F (c * d) fun j A => c * g j A := ⟨mul_nonneg p h.1, fun _ q =>
  let ⟨_, q, small⟩ := exists_pos_mul_lt q c
  (h.2 _ q).imp fun y h j A => by rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg p]; nlinarith [h j A, A.size_nonneg]⟩

theorem Explicit.add (h : Explicit F g) (h' : Explicit F g') : Explicit F fun j A => g j A + g' j A := ⟨_, h.choose_spec.add h'.choose_spec⟩

theorem Explicit.const_mul (h : Explicit F g) (p : 0 ≤ c) : Explicit F fun j A => c * g j A := ⟨_, h.choose_spec.const_mul p⟩

variable (F) in
theorem Explicit.ordinary [Algebra ℚ F] [∀ j, Linear ℚ (V j)] (y : Rep ι) : Explicit F fun j (A : Pencil ι (V j)) => y.corank A :=
  ⟨y.size + 1, by positivity, fun _ p => (Model.exists_ordinary F V y).imp fun _ e _ A => by simpa [e] using mul_nonneg p.le A.size_nonneg⟩

theorem Explicit.subst [Algebra ℚ F] [∀ j, Linear ℚ (V j)] (h : Explicit F g) (m : ι → κ → ℚ) :
    Explicit F fun j (A : Pencil κ (V j)) => g j ⟨A.src, A.tgt, fun i => ∑ k, m i k • A.map k⟩ :=
  h.imp fun _ => .imp_right fun h η p => let ⟨y, h⟩ := h η p; (y.exists_subst V m).imp <| by intro _ e j A; rw [e]; exact h j _

theorem Explicit.gain_le (h : Explicit F g) {j} {A B : Pencil ι (V j)} {X Y} {u : X ⟶ A.tgt} {v : Y ⟶ B.tgt}
    (le : ∀ y : Model F ι, IsNormal y.1 y.2 → A.gain y.corank u ≤ B.gain y.corank v) : A.gain (g j) u ≤ B.gain (g j) v := by
  obtain ⟨c, c0, h⟩ := h
  refine le_of_forall_pos_lt_add fun η p => ?_
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (A.size + B.size + (A.quot u).size + (B.quot v).size)
  obtain ⟨z, h⟩ := h δ p
  obtain ⟨y, n, same⟩ := z.exists_normal V
  simp only [Pencil.gain, abs_le, same] at h le ⊢
  linarith [h j A, h j B, h j (A.quot u), h j (B.quot v), mul_le_mul_of_nonneg_left (le y n) c0]

theorem Explicit.gain_desc (h : Explicit F g) (j) (B : Pencil ι (V j)) {X} (u : Fin 1 → (X ⟶ B.tgt)) : B.gain (g j) (biproduct.desc u) = B.gain (g j) (u 0) :=
  le_antisymm (h.gain_le fun _ n => by rw [n.gain_desc, n.gain]) (h.gain_le fun _ n => by rw [n.gain_desc, n.gain])

theorem Explicit.gain_comp (h : Explicit F g) (j) {A B : Pencil ι (V j)} (t : A.Hom B) {X} (u : X ⟶ A.tgt) : B.gain (g j) (u ≫ t.tgt) ≤ A.gain (g j) u :=
  h.gain_le fun y n => by
    let a := action F (V j)
    have : a.mat y.2 A.map ≫ a.tens t.tgt 1 = a.tens t.src 1 ≫ a.mat y.2 B.map := by simp [Action.mat, Preadditive.sum_comp, Preadditive.comp_sum, t.comm]
    rw [n.gain, n.gain]
    simpa using! rank_le_rankMod (m := a.mat y.2 A.map) (q := a.tens t.tgt 1 ≫ cokernel.π (a.mat y.2 B.map)) (by simp [reassoc_of% this]) (a.tens u y.1)

variable [IsHard (lin F)]

variable (κ) in
theorem Explicit.hasGeneric (h : Explicit F g) (h' : Explicit F g') : HasGeneric κ F g g' := by
  obtain ⟨c, p, h, h'⟩ : ∃ c > 0, ExplicitWith F c g ∧ ExplicitWith F c g' :=
    let ⟨c, h⟩ := h; let ⟨d, h'⟩ := h'; ⟨max 1 (max c d), by simp, h.mono (by simp), h'.mono (by simp)⟩
  replace h := h.const_mul (inv_nonneg.2 p.le)
  replace h' := h'.const_mul (inv_nonneg.2 p.le)
  rw [inv_mul_cancel₀ p.ne'] at h h'
  refine ⟨c, p.le, fun η q => (h.exists_generic h' (div_pos q p)).imp fun z h j A A' s => (h j A A' s).imp (.imp fun e l => ?_) fun l e => ?_⟩
  · convert mul_le_mul_of_nonneg_left l p.le using 1; simp only [Pencil.Cut.value, Pencil.gain]; field_simp
  · convert mul_le_mul_of_nonneg_left (l e) p.le using 1 <;> (try simp only [Pencil.Cut.value, Pencil.gain]) <;> field_simp

theorem Explicit.of_cuts (h : Explicit F g) (h' : Explicit F g') (C : ℝ)
    (le : ∀ j (A B : Pencil ι (V j)) (u : A.Hom B), B.gain (g' j) u.tgt - B.gain (g j) u.tgt ≤ g'' j A)
    (ge : ∀ j (A : Pencil ι (V j)), ∃ (B : Pencil ι (V j)) (u : A.Hom B), B.size ≤ C * A.size ∧ g'' j A ≤ B.gain (g' j) u.tgt - B.gain (g j) u.tgt) :
    Explicit F g'' := by
  refine (h.hasGeneric Unit h').imp fun c => .imp_right fun generic η p => ?_
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (2 * max 1 C)
  obtain ⟨z, generic⟩ := generic δ p
  refine (z.exists_quot V).imp fun y same j A => ?_
  obtain ⟨⟨e, hi⟩, lo⟩ := generic j A A fun _ => ⟨𝟙 _, 𝟙 _, by simp⟩
  obtain ⟨B, u, size, ge⟩ := ge j A
  replace lo := lo ⟨B, B, fun _ => ⟨𝟙 _, 𝟙 _, by simp⟩, fun _ => u, fun _ => u, by simp⟩
  simp only [Pencil.Cut.value, h.gain_desc, h'.gain_desc, ← same] at lo hi
  have := h'.gain_comp j (e.t ()) (e.u 0).tgt
  rw [← e.comm, Category.id_comp] at this
  have b := mul_nonneg p.le A.size_nonneg
  rw [abs_le]; constructor <;> linarith [le j A e.B (e.u 0), mul_le_mul_of_nonneg_left size p.le, mul_le_mul_of_nonneg_right small.le A.size_nonneg,
    mul_le_mul_of_nonneg_left (le_max_left 1 C) b, mul_le_mul_of_nonneg_left (le_max_right 1 C) b]

end FormsAsCovers.Hall.Angles

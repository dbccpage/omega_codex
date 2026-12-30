import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion

namespace FormsAsCovers.Summit.Model
open Grand Grand.Limit Filter Topology Finset
open scoped Pointwise Classical

variable {P P' I : Type} [Divisors P] [Divisors P'] {d d' m n e e' : ℕ} {X : Model P d} {X' : Model P' d'} {A B u : P → ℝ} {c : ℝ} {π : (P → ℝ) → P' → ℝ}

variable (X) in
def InChart (u : P → ℝ) : Prop := ∃ n φ, (X.val n · φ) = u

theorem InChart.eventually : X.InChart u → ∀ᶠ n in atTop, ∃ φ, (X.val n · φ) = u := fun ⟨m, φ, e⟩ =>
  (eventually_ge_atTop m).mono fun _ l => let ⟨f, _, k⟩ := X.mono l; ⟨f φ, e ▸ funext fun p => congr($(k p) φ)⟩

theorem InChart.pull (f : X.Hom X' π) : X.InChart u → X'.InChart (π u) := fun ⟨n, φ, e⟩ => ⟨n, _, e ▸ f.val n φ⟩

theorem inChart_snd : X.line.InChart Prod.snd := ⟨0, ((0, 1) : X.E 0 × ℚ), funext fun p => show X.lineVal 0 p (0, 1) = _ by simp⟩

variable (X) in
def charted : Submodule ℝ (P → ℝ) := .span ℝ {u | X.InChart u}

theorem InChart.mem (h : X.InChart u) : u ∈ X.charted := Submodule.subset_span h

theorem charted_le : X.charted ≤ units P := Submodule.span_le.2 fun _ ⟨n, φ, e⟩ => e ▸ X.unit n φ

theorem Hom.mem_charted (f : X.Hom X' π) (h : u ∈ X.charted) : π u ∈ X'.charted :=
  (Submodule.span_le (p := X'.charted.comap f.isPull.linear)).2 (fun _ k => (InChart.pull f k).mem) h

variable (X n e A) in
def IsShape : Prop := ∀ η > (0 : ℝ), ∃ (s : Finset (X.E n)) (ne : s.Nonempty), #s ≤ e ∧ ∀ p, |A p - s.sup' ne (X.val n p)| ≤ η * majorant p

theorem isShape_unit (φ : X.E n) : X.IsShape n 1 (X.val n · φ) := fun η z => ⟨{φ}, by simp, by simp, fun p => by simpa using (mul_pos z (majorant_pos p)).le⟩

namespace IsShape

theorem convex (h : X.IsShape n e A) : IsConvex A :=
  Divisors.limit_mem fun η z => let ⟨s, ne, _, l⟩ := h η z; ⟨_, X.isConvex ⟨s, ne, rfl⟩, l⟩

theorem mono (h : X.IsShape m e A) (l : m ≤ n) (k : e ≤ e') : X.IsShape n e' A := fun η z => by
  obtain ⟨⟨s, ne, few, near⟩, f, -, eq⟩ := And.intro (h η z) (X.mono l)
  exact ⟨s.image f, ne.image f, card_image_le.trans (few.trans k), fun p => by simpa [← eq] using near p⟩

theorem add (h : X.IsShape n e A) (k : X.IsShape n e' B) : X.IsShape n (e * e') (A + B) := fun η z => by
  obtain ⟨⟨s, a, few, x⟩, t, b, few', y⟩ := And.intro (h _ (half_pos z)) (k _ (half_pos z))
  refine ⟨s + t, a.add b, card_add_le.trans (Nat.mul_le_mul few few'), fun p => ?_⟩
  have : (s + t).sup' (a.add b) (X.val n p) = s.sup' a (X.val n p) + t.sup' b (X.val n p) :=
    (sup'_image₂_left ..).trans (by simp only [map_add, ← add_sup', ← sup'_add])
  grw [this, Pi.add_apply, add_sub_add_comm, abs_add_le, x, y]; linarith

theorem sup (h : X.IsShape n e A) (k : X.IsShape n e' B) : X.IsShape n (e + e') (A ⊔ B) := fun η z => by
  obtain ⟨⟨s, a, few, x⟩, t, b, few', y⟩ := And.intro (h _ z) (k _ z)
  exact ⟨s ∪ t, a.inl, (card_union_le ..).trans (by gcongr), fun p => sup'_union a b (X.val n p) ▸ (abs_max_sub_max_le_max ..).trans (max_le (x p) (y p))⟩

theorem smul (h : X.IsShape n e A) (z : 0 ≤ c) : X.IsShape n e (c • A) := fun η pos => by
  obtain ⟨M, le⟩ := Divisors.exists_le h.convex
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right c (show 0 < η / 2 / (|M| + 1) by positivity))
  have q0 := z.trans_lt lo
  obtain ⟨s, ne, few, near⟩ := h (η / 2 / q) (by positivity)
  refine ⟨s.image (q • ·), ne.image _, card_image_le.trans few, fun p => ?_⟩
  have := majorant_pos p
  simp only [sup'_image, Function.comp_def, Val.map_rat, ← mul₀_sup' q0.le]
  rw [show (c • A) p = q * A p - (q - c) * A p by dsimp; ring, sub_right_comm, ← mul_sub]
  grw [abs_sub, abs_mul, abs_mul, near, le, abs_of_pos q0, abs_of_pos (sub_pos.2 lo), (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one), sub_lt_iff_lt_add'.2 hi]
  exact le_of_eq (by field_simp; norm_num)

end IsShape

theorem eventually_isShape (h : u ∈ X.charted) : ∀ᶠ n in atTop, X.IsShape n 1 u := by
  induction h using Submodule.closure_induction with
  | zero => exact .of_forall fun n => by simpa [Pi.zero_def] using isShape_unit (X := X) (n := n) 0
  | add _ _ _ _ a b => exact (a.and b).mono fun _ h => h.1.add h.2
  | smul_mem c u m =>
    filter_upwards [InChart.eventually m] with n ⟨φ, e⟩
    obtain z | z := le_total 0 c
    · exact e ▸ (isShape_unit φ).smul z
    · convert (isShape_unit (-φ)).smul (neg_nonneg.2 z) using 1; ext; simp [← e]

variable (X) in
def AreShapes (A : I → P → ℝ) : Prop := ∃ k, ∀ i, X.IsShape k k (A i)

namespace AreShapes
variable {A B : I → P → ℝ}

theorem eventually : X.AreShapes A → ∀ᶠ k in atTop, ∀ i, X.IsShape k k (A i) := fun ⟨k, h⟩ => (eventually_ge_atTop k).mono fun _ l i => (h i).mono l l

theorem of (h : ∀ i, X.IsShape n e (A i)) : X.AreShapes A := ⟨_, fun i => (h i).mono (le_max_left n e) (le_max_right ..)⟩

theorem unit (h : u ∈ X.charted) : X.AreShapes fun _ : I => u := .of fun _ => (eventually_isShape h).exists.choose_spec

theorem add (h : X.AreShapes A) (k : X.AreShapes B) : X.AreShapes fun i => A i + B i :=
  let ⟨_, a, b⟩ := (h.eventually.and k.eventually).exists; .of fun i => (a i).add (b i)

theorem sup (h : X.AreShapes A) (k : X.AreShapes B) : X.AreShapes fun i => A i ⊔ B i :=
  let ⟨_, a, b⟩ := (h.eventually.and k.eventually).exists; .of fun i => (a i).sup (b i)

theorem abs (h : u ∈ X.charted) : X.AreShapes fun _ : I => |u| := (unit h).sup (unit (neg_mem h))

theorem smul (h : X.AreShapes A) {c : I → ℝ} (z : ∀ i, 0 ≤ c i) : X.AreShapes fun i => c i • A i := h.imp fun _ a i => (a i).smul (z i)

theorem sum {J : Type} {s : Finset J} {A : J → I → P → ℝ} (h : ∀ j, X.AreShapes (A j)) : X.AreShapes fun i => ∑ j ∈ s, A j i :=
  sum_fn s A ▸ sum_induction _ X.AreShapes (fun _ _ => add) (unit (zero_mem _)) fun j _ => h j

end AreShapes
end FormsAsCovers.Summit.Model

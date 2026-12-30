import Gln.GaussianModel.AllRanks.Toric.Basic

noncomputable section

namespace Grand.Toric

open Finset Pointwise

variable {E : Type} [AddCommGroup E] {ι : Type*} {D P Q Z Z' : Val E → ℝ} {φ ψ : E}

def lin : E →+ Val E → ℝ := .mk' (fun φ G => G φ) fun _ _ => by ext; simp

@[simp] theorem lin_apply (φ : E) (G : Val E) : lin φ G = G φ := rfl

def seg (φ : E) (G : Val E) : ℝ := max (G φ) 0

@[simp, fun_prop] theorem isPolytope_lin (φ : E) : IsPolytope (lin φ) := isPolytope_unit φ

@[simp, fun_prop] theorem isToric_lin (φ : E) : IsToric (lin φ) := isToric_unit φ

@[simp, fun_prop] theorem isPolytope_seg (φ : E) : IsPolytope (seg φ) := (isPolytope_unit φ).sup .zero

@[simp, fun_prop] theorem isToric_seg (φ : E) : IsToric (seg φ) := (isPolytope_seg φ).toric

theorem seg_nonneg (φ : E) : 0 ≤ seg φ := fun _ => le_max_right ..

theorem lin_le_seg (φ : E) : lin φ ≤ seg φ := fun _ => le_max_left ..

theorem seg_neg (φ : E) : seg (-φ) = seg φ - lin φ := by ext G; rcases le_total (G φ) 0 with h | h <;> simp [seg, h]

theorem seg_nsmul (n : ℕ) (φ : E) : seg (n • φ) = n • seg φ := by ext; simp [seg, mul_max_of_nonneg]

theorem seg_smul [Module ℚ E] {q : ℚ} (h : 0 ≤ q) (φ : E) : seg (q • φ) = (q : ℝ) • seg φ := by
  ext; simp [seg, Val.map_rat, mul_max_of_nonneg, h]

@[elab_as_elim] theorem _root_.Grand.IsPolytope.induction {p : (Val E → ℝ) → Prop} (a : IsPolytope P) (unit : ∀ φ, p (lin φ))
    (sup : ∀ P φ, IsPolytope P → p P → p (lin φ ⊔ P)) : p P := by
  obtain ⟨s, h, rfl⟩ := a
  induction h using Finset.Nonempty.cons_induction with
  | singleton φ => exact unit φ
  | cons φ s _ h ih => convert sup _ φ ⟨s, h, rfl⟩ ih using 1; ext; simp [sup'_cons h]

inductive IsZonotope : (Val E → ℝ) → Prop
  | lin (φ : E) : IsZonotope (lin φ)
  | add_seg {Z : Val E → ℝ} : IsZonotope Z → ∀ φ, IsZonotope (Z + seg φ)

namespace IsZonotope

theorem zero : IsZonotope (0 : Val E → ℝ) := by simpa using IsZonotope.lin (0 : E)

theorem seg (φ : E) : IsZonotope (seg φ) := by simpa using zero.add_seg φ

theorem polytope (z : IsZonotope Z) : IsPolytope Z := by
  induction z with
  | lin => simp
  | add_seg _ _ h => exact h.add (by simp)

theorem add (z : IsZonotope Z) (z' : IsZonotope Z') : IsZonotope (Z + Z') := by
  induction z' with
  | add_seg _ φ h => rw [← add_assoc]; exact h.add_seg φ
  | lin ψ =>
    induction z with
    | lin φ => rw [← map_add]; exact .lin _
    | add_seg _ φ h => rw [add_right_comm]; exact h.add_seg φ

theorem sum {s : Finset ι} {Z : ι → Val E → ℝ} (z : ∀ i ∈ s, IsZonotope (Z i)) : IsZonotope (∑ i ∈ s, Z i) := sum_induction _ _ (fun _ _ => add) zero z

theorem nsmul (z : IsZonotope Z) (n : ℕ) : IsZonotope (n • Z) := by simpa only [sum_const, card_range] using sum (s := range n) fun _ _ => z

theorem exists_sum (z : IsZonotope Z) : ∃ (ψ : E) (n : ℕ) (φ : Fin n → E), Z = Toric.lin ψ + ∑ i, Toric.seg (φ i) := by
  induction z with
  | lin ψ => exact ⟨ψ, 0, ![], by simp⟩
  | add_seg _ χ h => obtain ⟨ψ, n, φ, rfl⟩ := h; exact ⟨ψ, _, Fin.cons χ φ, by simp [Fin.sum_univ_succ]; abel⟩

end IsZonotope

theorem _root_.Grand.IsPolytope.exists_zonotope (p : IsPolytope P) : ∃ Q, IsPolytope Q ∧ IsZonotope (P + Q) := by
  classical
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  refine ⟨∑ x : s × s, seg (x.1.1 - x.2) - P, ?_, by rw [add_sub_cancel]; exact .sum fun _ _ => .seg _⟩
  refine isPolytope_of_finite (fun y : s × Finset (s × s) => (∑ x : s × s, if x.1 = y.1 ∨ x ∈ y.2 then x.1.1 - x.2 else 0) - y.1) (fun y G => ?_) fun G => ?_
  · obtain ⟨w, m, e⟩ := b G
    have := single_le_sum (f := fun x : s × s => seg (x.1.1 - x.2) G - G (if x.1 = y.1 ∨ x ∈ y.2 then x.1.1 - x.2 else 0))
      (fun x _ => by split_ifs; exacts [sub_nonneg.2 (lin_le_seg _ G), by simpa using seg_nonneg _ G]) (mem_univ (y.1, ⟨w, m⟩))
    simp only [true_or, ↓reduceIte, sum_sub_distrib, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply] at this ⊢
    linarith [show 0 ≤ seg (y.1.1 - w) G from seg_nonneg _ G]
  · obtain ⟨w, m, e⟩ := b G
    refine ⟨(⟨w, m⟩, ({x | G x.2 ≤ G x.1} : Finset (s × s))), ?_⟩
    simp only [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, e, mem_filter_univ]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have := a _ x.2.2 G
    split_ifs with h
    · rcases h with h | h <;> simp [seg, h, e, this]
    · simp [seg, le_of_not_ge (not_or.1 h).2]

def points (P : Val E → ℝ) : Set E := {φ | lin φ ≤ P}

theorem mem_points : φ ∈ points P ↔ lin φ ≤ P := .rfl

@[gcongr] theorem points_mono (h : P ≤ Q) : points P ⊆ points Q := fun _ m => le_trans m h

theorem add_mem_points (a : φ ∈ points P) (b : ψ ∈ points Q) : φ + ψ ∈ points (P + Q) := by rw [mem_points, map_add]; exact add_le_add a b

theorem _root_.Grand.IsPolytope.nonempty (p : IsPolytope P) : (points P).Nonempty := (p.exists_vertex 0).imp fun _ h => h.2

theorem _root_.Grand.IsPolytope.le_of_points (p : IsPolytope P) (h : points P ⊆ points Q) : P ≤ Q := fun G =>
  have ⟨_, e, m⟩ := p.exists_vertex G
  e ▸ h m G

variable [Module ℚ E]

theorem farkas (s : Finset ι) (a : ι → E) (b : E) (h : ∀ x : E →ₗ[ℚ] ℚ, (∀ i ∈ s, 0 ≤ x (a i)) → 0 ≤ x b) :
    ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ s, c i • a i = b := by
  classical
  induction s using Finset.induction generalizing a b with
  | empty => exact ⟨0, by simp, ((Module.forall_dual_apply_eq_zero_iff ℚ b).1 fun x => le_antisymm (by simpa using h (-x)) (h x (by simp))).symm⟩
  | insert j s n ih =>
    suffices ∃ (c : ι → ℚ) (t : ℚ), (∀ i, 0 ≤ c i) ∧ 0 ≤ t ∧ t • a j + ∑ i ∈ s, c i • a i = b by
      obtain ⟨c, t, p, q, rfl⟩ := this
      refine ⟨fun i => if i = j then t else c i, fun i => by dsimp; split_ifs <;> simp [*], ?_⟩
      rw [sum_insert n, sum_congr rfl (g := fun i => c i • a i) fun i m => by simp [ne_of_mem_of_not_mem m n]]; simp
    by_cases e : ∀ x : E →ₗ[ℚ] ℚ, (∀ i ∈ s, 0 ≤ x (a i)) → 0 ≤ x b
    · exact (ih a b e).imp fun c h => ⟨0, by simpa⟩
    push Not at e
    obtain ⟨x, p, q⟩ := e
    have r : x (a j) < 0 := not_le.1 fun r => q.not_ge (h x (by simpa [r]))
    let π : E →ₗ[ℚ] E := .id - x.smulRight ((x (a j))⁻¹ • a j)
    obtain ⟨c, c0, e⟩ := ih (π ∘ a) (π b) fun y m => h (y ∘ₗ π) ((forall_mem_insert ..).2 ⟨by simp [π, r.ne], m⟩)
    have l : 0 ≤ x (∑ i ∈ s, c i • a i) := by simpa using sum_nonneg fun i m => mul_nonneg (c0 i) (p i m)
    refine ⟨c, (x b - x (∑ i ∈ s, c i • a i)) / x (a j), c0, div_nonneg_of_nonpos (by linarith) r.le, ?_⟩
    replace e : π (∑ i ∈ s, c i • a i) = π b := by simpa using e
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply] at e
    linear_combination (norm := module) e

theorem exists_mean {s : Finset ι} {a : ι → E} (h : ∀ G : Val E, ∃ i ∈ s, G ψ ≤ G (a i)) :
    ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ s, c i • a i = ψ ∧ ∑ i ∈ s, c i = 1 := by
  refine (farkas s (fun i => (a i, (1 : ℚ))) (ψ, 1) fun x p => ?_).imp fun c h => by simpa [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] using h
  obtain ⟨i, m, l⟩ := h (-(Rat.castHom ℝ).toAddMonoidHom.comp (x ∘ₗ .inl ..).toAddMonoidHom)
  have e (φ : E) : x (φ, 1) = x (φ, 0) + x (0, 1) := by simp [← map_add]
  linarith [p i m, e ψ, e (a i), show x (a i, 0) ≤ x (ψ, 0) by simpa using l]

theorem convex_points (P : Val E → ℝ) : Convex ℚ (points P) := fun φ p ψ q a b a0 b0 e G => by
  have e : (a + b : ℝ) = 1 := mod_cast e
  simp only [lin_apply, map_add, Val.map_rat]
  grw [show G φ ≤ P G from p G, show G ψ ≤ P G from q G, ← add_mul, e, one_mul]

theorem points_eq {s : Finset E} (a : ∀ φ ∈ s, φ ∈ points P) (b : ∀ G : Val E, ∃ φ ∈ s, G φ = P G) : points P = convexHull ℚ s := by
  refine Set.Subset.antisymm (fun ψ m => ?_) (convexHull_min a (convex_points P))
  obtain ⟨c, p, e, t⟩ := exists_mean (a := id) (ψ := ψ) fun G => (b G).imp fun φ h => ⟨h.1, (m G).trans h.2.ge⟩
  exact mem_convexHull'.2 ⟨c, fun i _ => p i, t, e⟩

theorem points_add (p : IsPolytope P) (q : IsPolytope Q) : points (P + Q) = points P + points Q := by
  classical
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  obtain ⟨t, c, d⟩ := isPolytope_iff.1 q
  rw [points_eq a b, points_eq c d, ← convexHull_add, ← coe_add]
  refine points_eq (forall_mem_image₂.2 fun _ m _ n => add_mem_points (a _ m) (c _ n)) fun G => ?_
  obtain ⟨φ, m, e⟩ := b G
  obtain ⟨ψ, n, f⟩ := d G
  exact ⟨_, add_mem_add m n, by simp [e, f]⟩

@[simp] theorem points_lin (φ : E) : points (lin φ) = {φ} := by simpa using points_eq (s := {φ}) (P := lin φ) (by simp [mem_points]) (by simp)

@[simp] theorem points_zero : points (0 : Val E → ℝ) = 0 := by simpa [← Set.singleton_zero] using points_lin (0 : E)

theorem points_sum {s : Finset ι} {P : ι → Val E → ℝ} (p : ∀ i, IsPolytope (P i)) : points (∑ i ∈ s, P i) = ∑ i ∈ s, points (P i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => rw [sum_cons, sum_cons, points_add (p i) (.sum fun i _ => p i), h]

theorem mem_points_seg : ψ ∈ points (seg φ) ↔ ∃ t ∈ Set.Icc (0 : ℚ) 1, t • φ = ψ := by
  classical
  rw [points_eq (s := {0, φ}) (by simp [mem_points, seg_nonneg, lin_le_seg]) fun G => by simpa [seg] using le_total ..]
  simp [segment_eq_image]

theorem exists_cover [Finite ι] {D : ι → Val E → ℝ} (a : ∀ i, IsToric (D i)) (h : ∀ G, ∃ i, D i G ≤ 0) :
    ∃ R, IsZonotope R ∧ ∀ A, IsPolytope A → ∀ ψ ∈ points (R + A), ∃ i, lin ψ + D i ≤ R + A := by
  have := Fintype.ofFinite ι
  obtain ⟨R, r, d⟩ := exists_dominates fun i => (a i).posPart
  choose s u v using fun i => isPolytope_iff.1 (d i).2
  let t := univ.sigma s
  obtain ⟨Q, q, z⟩ := (r.nsmul #t).exists_zonotope
  refine ⟨_, z, fun A p ψ m => ?_⟩
  rw [add_assoc, points_add (r.nsmul _) (q.add p)] at m
  obtain ⟨ψ, m, χ, n, rfl⟩ := m
  have w (G : Val E) : ∃ x ∈ t, G x.2 = R G :=
    have ⟨i, l⟩ := h G
    have ⟨φ, m, e⟩ := v i G
    ⟨⟨i, φ⟩, by simpa [t], by simpa [l] using e⟩
  obtain ⟨c, c0, rfl, e⟩ := exists_mean (a := fun x : Σ _ : ι, E => #t • x.2) (ψ := ψ) fun G => (w G).imp fun x h => ⟨h.1, by simpa [h.2] using m G⟩
  obtain ⟨x, k, l⟩ := exists_le_of_sum_le (f := fun _ => 1) (g := fun x => c x * #t) ((w 0).imp fun _ h => h.1) (by simp [← sum_mul, e])
  refine ⟨x.1, fun G => ?_⟩
  have b x (k : x ∈ t) : (D x.1 G)⁺ ≤ R G - G x.2 := le_sub_comm.1 (u _ _ (mem_sigma.1 k).2 G)
  have := single_le_sum (f := fun x => (c x * #t : ℝ) * (R G - G x.2)) (fun x k => mul_nonneg (by have := c0 x; positivity) ((posPart_nonneg _).trans (b x k))) k
  have l := le_mul_of_one_le_left ((posPart_nonneg _).trans (b x k)) (show (1 : ℝ) ≤ c x * #t from mod_cast l)
  have e : ∑ x ∈ t, (c x : ℝ) = 1 := mod_cast e
  have n : G χ ≤ Q G + A G := n G
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, e] at this
  simp only [Pi.add_apply, Pi.smul_apply, lin_apply]
  simp only [map_add, map_sum, Val.map_rat, map_nsmul, nsmul_eq_mul, ← mul_assoc]
  linarith [b x k, le_posPart (D x.1 G)]

end Grand.Toric

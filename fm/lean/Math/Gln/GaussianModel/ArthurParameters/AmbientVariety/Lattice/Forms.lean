import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Components

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound

open scoped MatrixGroups
open ArthurParameters.Ambient.Pair

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b a' b' : ℕ} {𝒯 : Kind F k n} {A : Affine k F.p S} {T U : Set (Pair 𝒯)}
  {f g : Marked 𝒯 → k} {m m' : Marked 𝒯}

structure Marked.Scales (m m' : Marked 𝒯) (u v : k) : Prop where
  pair : m'.pair = m.pair
  left : u ≠ 0
  right : v ≠ 0
  eq {T : Set (Pair 𝒯)} {a b : ℕ} {f : Marked 𝒯 → k} : HasWeight T a b f → m.pair ∈ T → f m' = u ^ b / v ^ a * f m

theorem Marked.exists_scales (e : m'.pair = m.pair) : ∃ u v, m.Scales m' u v := by
  obtain ⟨u, a, b⟩ := m.left.exists_mul (e ▸ m'.left)
  obtain ⟨v, c, d⟩ := m.right.exists_mul (e ▸ m'.right)
  exact ⟨_, _, e, corner_ne_zero b, corner_ne_zero d, fun w t => w m m' u v t e a c⟩

theorem Marked.exists_rescale (m : Marked 𝒯) {t : k} (h : t ≠ 0) (pos : 0 < b) : ∃ m' u, m.Scales m' u 1 ∧ u ^ b = t := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (mul_pos 𝒯.pos pos)
  obtain ⟨u, e⟩ := ((ne_zero_pow (mul_pos 𝒯.pos pos).ne' h).isUnit.map (Witt.teich (algebraMap F.𝔽 k))).map (Matrix.scalar (Fin n))
  have p : u.1 ∈ Witt.ParahoricSubring _ 𝒯.T := fun i a j b => by simp [e, ne_of_mem_of_not_mem a b]
  have key {u : GL (Fin n) (F.W k)} {c} (e : u.1 = Matrix.scalar _ c) : corner 𝒯.T u = c.res ^ 𝒯.T.card := by
    refine .trans (congrArg Matrix.det (?_ : _ = .diagonal fun _ => c.res)) (by simp)
    ext i j; simp [e, Matrix.diagonal_apply, apply_ite Witt.res]
  let m' : Marked 𝒯 := ⟨m.pair, _, m.y, m.left.mul p, m.right⟩
  exact ⟨m', _, ⟨rfl, corner_ne_zero p, one_ne_zero, fun w t => by
    simpa [key (u := 1) (map_one _).symm] using w m m' u 1 t rfl rfl (by simp [m'])⟩, by simp [key e, pow_mul]⟩

section

open Affine

variable {B : Affine k F.p S} {z : S → Pair 𝒯} {m : S → Marked 𝒯} {s₀ : S}

variable (A) in
structure Pairs (z : S → Pair 𝒯) : Prop where
  lower : A.Spanned fun s => (z s).lower
  upper : A.Spanned fun s => (z s).upper

theorem Pairs.mono (h : Pairs A z) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : Pairs B z := ⟨h.1.mono p r, h.2.mono p r⟩

theorem Pairs.closed (h : Pairs A z) (P Q : Lat F.O F.K n) : A.Closed {s | (z s).Between P Q} :=
  ((spanned_const _).closed_le h.1 fun s => (z s).level_lower).inter (h.2.closed_le (spanned_const _) fun _ => rfl)

theorem Pairs.closed_eq {w : S → Pair 𝒯} (h : Pairs A z) (h' : Pairs A w) : A.Closed {s | z s = w s} :=
  ((h.1.closed_le h'.1 fun s => (w s).level_lower).inter (h.2.closed_le h'.2 fun s => (w s).level_upper)).congr fun _ _ =>
    ⟨fun ⟨a, b⟩ => Pair.ext (Lat.eq_of_level_le a (by simp)) (Lat.eq_of_level_le b (by simp)), fun e => ⟨congr(($e).lower).le, congr(($e).upper).le⟩⟩

theorem Pairs.finite (h : Pairs A z) : ∃ I : Finset (Lat F.O F.K n), ∀ s ∈ A.pts, ∀ Q, (z s).LiesOnComponent Q → Q ∈ I := by
  obtain ⟨M, a⟩ := h.1.bounded fun s => (z s).level_lower
  obtain ⟨P, b⟩ := (M.scale (-1)).exists_le_extend
  refine ⟨Finset.Icc (P.scale (P.level - 1)) P, fun s p Q o => ?_⟩
  have l : Q ≤ P := (Lat.map_le_map _).1 ((Lat.scale_le_iff.1 (by simpa using o.1.trans (a s p))).trans b)
  exact Finset.mem_Icc.2 ⟨(Lat.scale_anti (sub_le_sub_left o.le_level _)).trans (Lat.scale_level_le l), l⟩

theorem Family.pairs (h : Family A m) : Pairs A fun s => (m s).pair :=
  ⟨(h.x.mul (.const _)).spanned fun s => (m s).left.2, h.x.spanned fun s => (m s).left.1⟩

theorem Pairs.exists_family (h : Pairs A z) (p : s₀ ∈ A.pts) :
    ∃ (f : S → k) (r : f ∈ A.ring) (m : S → Marked 𝒯), f s₀ ≠ 0 ∧ (∀ s, (m s).pair = z s) ∧ Family (A.away r) m :=
  let ⟨f, r, x, y, n, a, b, i, j⟩ := exists_marks h.1 h.2 (fun s _ => (z s).isPair.left) (fun s _ => (z s).isPair.right) (by simp) p
  ⟨f, r, fun s => ⟨z s, x s, y s, i s (z s).isPair.left, j s (z s).isPair.right⟩, n, fun _ => rfl, a, b⟩

theorem Family.mono (h : Family A m) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : Family B m := ⟨h.x.mono p r, h.y.mono p r⟩
theorem Family.sub {T : Set S} (h : Family A m) (c : A.Closed T) : Family c.sub m := h.mono Set.inter_subset_left c.le_sub
theorem Family.smul (h : Family A m) (γ : SL(n, F.K)) : Family A fun s => γ • m s := ⟨.mul (.const _) h.x, .mul (.const _) h.y⟩

end

namespace Pair

def Closed (T : Set (Pair 𝒯)) : Prop := ∀ {S : Type} {A : Affine k F.p S} {z : S → Pair 𝒯}, Pairs A z → A.Closed (z ⁻¹' T)

theorem closed_between (P Q : Lat F.O F.K n) : Closed {z : Pair 𝒯 | z.Between P Q} := fun h => h.closed P Q

theorem Closed.union (c : Closed T) (d : Closed U) : Closed (T ∪ U) := fun h => (c h).union (d h)

theorem Closed.inter (c : Closed T) (d : Closed U) : Closed (T ∩ U) := fun h => (c h).inter (d h)

theorem closed_components (I : Set (Lat F.O F.K n)) : Closed {z : Pair 𝒯 | ∃ B ∈ I, z.LiesOnComponent B} := fun {_ _ z} h =>
  let ⟨J, j⟩ := h.finite
  (Affine.closed_biUnion (I := J) fun B _ => (Affine.closed_const (B ∈ I)).inter (h.closed (B.scale 1) B)).congr fun s p => by
    simp only [Set.mem_iUnion]; exact exists_congr fun B => ⟨fun h => h.2, fun h => ⟨j s p B h.2, h⟩⟩

theorem HasWeight.eq_zero (w : HasWeight T a b f) (t : m.pair ∈ T) (e : m'.pair = m.pair) : f m' = 0 ↔ f m = 0 := by
  obtain ⟨u, v, h⟩ := Marked.exists_scales e
  simp [h.eq w t, h.left, h.right]

theorem HasWeight.div_eq (w : HasWeight T a b f) (w' : HasWeight T a b g) (t : m.pair ∈ T) (e : m'.pair = m.pair) : f m' / g m' = f m / g m := by
  obtain ⟨u, v, h⟩ := Marked.exists_scales e
  rw [h.eq w t, h.eq w' t, mul_div_mul_left _ _ (by simp [h.left, h.right])]

namespace IsForm

theorem of_eq (h : IsForm T a b f) (e : a = a' := by ring) (e' : b = b' := by ring) : IsForm T a' b' f := e ▸ e' ▸ h

theorem mono (h : IsForm T a b f) (l : U ⊆ T) : IsForm U a b f := ⟨fun m m' u v t => h.1 m m' u v (l t), fun r t => h.2 r fun s p => l (t s p)⟩

theorem congr (h : IsForm T a b f) (e : ∀ m, m.pair ∈ T → f m = g m) : IsForm T a b g :=
  ⟨fun m m' u v t p => e m t ▸ e m' (p ▸ t) ▸ h.1 m m' u v t p, fun r t => Affine.congr _ (h.2 r t) fun s p => e _ (t s p)⟩

theorem zero : IsForm T a b 0 := ⟨by simp [HasWeight], fun _ _ => zero_mem _⟩

theorem const (c : k) : IsForm T 0 0 fun _ => c := ⟨by simp [HasWeight], fun _ _ => Affine.const _ c⟩

theorem add (h : IsForm T a b f) (h' : IsForm T a b g) : IsForm T a b (f + g) :=
  ⟨fun m m' u v t p x y => by simp [h.1 m m' u v t p x y, h'.1 m m' u v t p x y, mul_add], fun r t => add_mem (h.2 r t) (h'.2 r t)⟩

theorem mul (h : IsForm T a b f) (h' : IsForm T a' b' g) : IsForm T (a + a') (b + b') (f * g) :=
  ⟨fun m m' u v t p x y => by simp [h.1 m m' u v t p x y, h'.1 m m' u v t p x y]; ring, fun r t => mul_mem (h.2 r t) (h'.2 r t)⟩

theorem sum {ι : Type*} {I : Finset ι} {f : ι → Marked 𝒯 → k} (h : ∀ i ∈ I, IsForm T a b (f i)) : IsForm T a b (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem prod {ι : Type*} {I : Finset ι} {f : ι → Marked 𝒯 → k} {a b : ι → ℕ} (h : ∀ i, IsForm T (a i) (b i) (f i)) :
    IsForm T (∑ i ∈ I, a i) (∑ i ∈ I, b i) (∏ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => exact const 1
  | cons i I _ ih => simpa using (h i).mul ih

theorem pow (h : IsForm T a b f) (d : ℕ) : IsForm T (d * a) (d * b) (f ^ d) := by simpa using prod (I := .range d) fun _ => h

theorem smul (h : IsForm .univ a b f) (γ : SL(n, F.K)) : IsForm T a b fun m => f (γ • m) := by
  refine ⟨fun m m' u v _ p x y => h.1 _ _ u v trivial (by simpa) ?_ ?_, fun r _ => h.2 (r.smul γ) (by simp)⟩ <;>
    simp only [Marked.x_smul, Marked.y_smul, x, y, mul_assoc]

theorem union (h : IsForm T a b f) (h' : IsForm U a b f) (c : Closed T) (d : Closed U) : IsForm (T ∪ U) a b f := by
  refine ⟨fun m m' u v t => t.elim (h.1 m m' u v) (h'.1 m m' u v), fun {S A m} r t => ?_⟩
  have key {T} (h : IsForm T a b f) (c : Closed T) : f ∘ m ∈ (c r.pairs).sub.ring := h.2 (r.sub _) fun _ => And.right
  exact Affine.of_closed (I := .univ) (T := fun i => cond i {s | (m s).pair ∈ U} {s | (m s).pair ∈ T})
    (Bool.forall_bool.2 ⟨fun _ => c r.pairs, fun _ => d r.pairs⟩) (by simpa using t) (Bool.forall_bool.2 ⟨fun _ => key h c, fun _ => key h' d⟩)

theorem of_components (h : ∀ B, IsForm {z | z.LiesOnComponent B} a b f) : IsForm T a b f :=
  ⟨fun m m' u v _ => (h _).1 m m' u v m.pair.on_top, fun r _ => let ⟨I, i⟩ := r.pairs.finite
    Affine.of_closed (I := I) (fun B _ => r.pairs.closed (B.scale 1) B) (fun s p => ⟨_, i s p _ (on_top _), on_top _⟩)
      fun B _ => (h B).2 (r.sub (r.pairs.closed (B.scale 1) B)) fun _ => And.right⟩

theorem div_mem (h : IsForm T a b f) (h' : IsForm T a b g) {m : S → Marked 𝒯} (r : Pairs A fun s => (m s).pair)
    (t : ∀ s ∈ A.pts, (m s).pair ∈ T) (ne : ∀ s ∈ A.pts, g (m s) ≠ 0) : (fun s => f (m s) / g (m s)) ∈ A.ring := A.of_local fun s p => by
  obtain ⟨u, i, m', n, e, r⟩ := r.exists_family p
  have t' (s) (p : s ∈ (A.away i).pts) : (m' s).pair ∈ T := e s ▸ t s p.1
  obtain ⟨N, j⟩ := (A.away i).congr (g := fun s => f (m s) / g (m s))
    (mul_mem (h.2 r t') (Affine.inv_mem (h'.2 r t') fun s p => mt (h'.1.eq_zero (t s p.1) (e s)).1 (ne s p.1)))
    fun s p => (div_eq_mul_inv ..).symm.trans (h.1.div_eq h'.1 (t s p.1) (e s))
  exact ⟨_, pow_mem i N, j, pow_ne_zero _ n⟩

end IsForm

end Pair

end ArthurParameters.Ambient

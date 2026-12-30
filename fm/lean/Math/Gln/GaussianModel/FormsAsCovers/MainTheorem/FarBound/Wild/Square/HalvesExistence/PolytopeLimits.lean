import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Grand Grand.Variety Grand.Limit Set Filter Topology

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Model P d)

structure Kind where
  Is : X.F → (P → ℝ) → Prop
  one : Is 1 0
  mul {a b u v} : Is a u → Is b v → Is (a * b) (u + v)

namespace Kind

abbrev all : Kind X := ⟨fun _ _ => True, trivial, fun _ _ => trivial⟩

variable {X} (K : Kind X) {n : ℕ} {D E : P → ℝ}

def exps (n : ℕ) : Submodule ℚ (X.E n) where
  carrier := {ψ | ∀ q : ℚ, K.Is ((X.chart n).x (q • ψ)) (X.val n · (q • ψ))}
  zero_mem' _ := by simpa using! K.one
  add_mem' a b q := by simpa only [smul_add, AddChar.map_add_eq_mul, map_add] using! K.mul (a q) (b q)
  smul_mem' c _ a q := by simpa only [mul_smul] using a (q * c)

def Has (n : ℕ) (Q : Val (X.E n) → ℝ) : Prop := ∀ G : Val (X.E n), (∀ ψ ∈ K.exps n, G ψ = 0) → Q G = 0

variable {K} in
theorem Has.is {Q ψ} (h : K.Has n Q) (m : ψ ∈ Toric.points Q) : K.Is ((X.chart n).x ψ) (X.val n · ψ) := by
  simpa only [one_smul] using (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (K.exps n) ψ).1 (fun g o =>
    have le {g} (o : g ∈ (K.exps n).dualAnnihilator) : g ψ ≤ 0 := Rat.cast_nonpos.1 ((m ((Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom)).trans_eq
      (h _ fun _ m => Rat.cast_eq_zero.2 ((Submodule.mem_dualAnnihilator _).1 o _ m)))
    (le o).antisymm (by simpa using le (neg_mem o))) 1

def cone : PointedCone ℝ (P → ℝ) where
  carrier := {E | ∃ Q, X.Near E Q ∧ ∀ n, K.Has n (Q n)}
  zero_mem' := ⟨0, .zero, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, a.add b, fun n G z => by simp [h n G z, k n G z]⟩
  smul_mem' c _ := fun ⟨_, a, h⟩ => let ⟨q, _, l, t⟩ := c.1.exists_seq_rat_strictAnti_tendsto
    ⟨_, a.smul (t := q) (fun n => mod_cast c.2.trans (l n).le) (t.mono_left Nat.hyperfilter_le_atTop), fun n G z => by simp [h n G z]⟩

variable {K}

theorem convex : E ∈ K.cone → IsConvex E | ⟨_, h, _⟩ => h.1

theorem sup_mem : D ∈ K.cone → E ∈ K.cone → D ⊔ E ∈ K.cone | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, a.sup b, fun n G z => by simp [h n G z, k n G z]⟩

theorem mem_of_near (c : IsConvex E) (h : ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ K.Has n Q ∧ ∀ p, |Q (X.val n p) - E p| ≤ ε * X.weak p) : E ∈ K.cone := by
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun n (j : ℕ) => ∃ Q, IsPolytope Q ∧ K.Has n Q ∧ ∀ p, j * |Q (X.val n p) - E p| ≤ X.weak p)
    (fun _ => ⟨0, .zero, fun _ _ => rfl, fun p => by simpa using (X.weak_pos p).le⟩) fun j => by
      obtain ⟨ε, z, small⟩ := exists_pos_mul_lt one_pos (j : ℝ)
      obtain ⟨m, Q, q, has, near⟩ := h ε z
      refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun n l => ?_)
      obtain ⟨f, maps, val⟩ := X.mono l
      refine ⟨_, q.comp f, fun G z => has _ fun ψ m => z _ fun t => ?_, fun p => by have := X.weak_pos p; grw [val, near, ← mul_assoc, small, one_mul]⟩
      simpa only [← map_rat_smul f, ← maps.x, ← val] using! m t
  choose Q q has near using h
  refine ⟨Q, ⟨c, q, fun ε z => ((tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop ε⁻¹).mono fun n l p => ?_⟩, has⟩
  exact (inv_mul_le_iff₀ z).1 ((mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (near n p))

theorem limit_mem (c : IsConvex E) (h : ∀ ε > 0, ∃ D ∈ K.cone, ∀ p, |D p - E p| ≤ ε * X.weak p) : E ∈ K.cone := mem_of_near c fun ε z =>
  let ⟨D, ⟨Q, q, has⟩, l⟩ := h _ (half_pos z); let ⟨n, k⟩ := (q.3 _ (half_pos z)).exists
  ⟨n, _, q.2 n, has n, fun p => by linarith [abs_sub_le (Q n (X.val n p)) (D p) (E p), l p, k p]⟩

theorem unit_mem {ψ} (m : ψ ∈ K.exps n) : (X.val n · ψ) ∈ K.cone := mem_of_near (Divisors.unit_mem (X.unit n ψ)) fun ε z =>
  ⟨n, _, isPolytope_unit ψ, fun _ h => h _ m, fun p => by simpa using (mul_pos z (X.weak_pos p)).le⟩

theorem mem_all (c : IsConvex D) : D ∈ (all X).cone := (X.exists_near c).imp fun Q q => ⟨q, fun n G z => by
  obtain ⟨_, _, e⟩ := q.2 n; simp [e, fun ψ => z ψ fun _ => trivial]⟩

theorem pull_mem {X' : Model P' d'} {K' : Kind X'} {π : P' → P} (f : X.Hom X' (· ∘ π))
    (h : ∀ n ψ, K.Is ((X.chart n).x ψ) (X.val n · ψ) → K'.Is (f.change.hom ((X.chart n).x ψ)) fun p => X.val n (π p) ψ) : D ∈ K.cone → D ∘ π ∈ K'.cone := fun ⟨Q, q, has⟩ => by
  obtain ⟨C, pos, le⟩ := f.weak
  refine ⟨_, ⟨f.isPull.convex q.1, fun n => (q.2 n).comp (f.exp n), fun ε z => (q.3 _ (div_pos z pos)).mono fun n l p => ?_⟩,
    fun n G z => has n _ fun ψ m => z _ fun t => ?_⟩
  · rw [show (X'.val n p).comp (f.exp n) = X.val n (π p) from AddMonoidHom.ext fun ψ => congrFun (f.val n ψ) p]
    grw [Function.comp_apply, l, show X.weak (π p) ≤ _ from le p, ← mul_assoc, div_mul_cancel₀ _ pos.ne']
  rw [← map_rat_smul (f.exp n), ← (f.maps n).x, f.val]; exact h n _ (m t)

variable (K) in
def line : Kind X.line where
  Is a u := ∃ b v, ∃ q : ℚ, K.Is b v ∧ a = (Line.rational X.k X.F ℚ).x q * emb X.F (Line.rational X.k X.F ℚ).G b ∧ u = fun p => v p.1 + q * p.2
  one := ⟨1, 0, 0, K.one, by simp; rfl, by simp; rfl⟩
  mul := by
    rintro _ _ _ _ ⟨a, u, p, h, rfl, rfl⟩ ⟨b, v, q, k, rfl, rfl⟩
    refine ⟨_, _, p + q, K.mul h k, ?_, funext fun _ => by simp; ring⟩
    rw [AddChar.map_add_eq_mul, map_mul]; exact ((Line.rational X.k X.F ℚ).commute ..).symm.mul_mul_mul_comm ..

theorem fst_mem : E ∈ K.cone → E ∘ Prod.fst ∈ K.line.cone := pull_mem X.toLine fun _ _ h => ⟨_, _, 0, h, by simp; rfl, by simp⟩

theorem snd_mem (c : ℝ) : c • Prod.snd ∈ K.line.cone := by
  have this (q : ℚ) : (q : ℝ) • Prod.snd ∈ K.line.cone := mem_of_eq_of_mem (s := (K.line.cone : Set _)) (funext fun p => show _ = X.lineVal 0 p (0, q) by simp)
    (unit_mem (K := K.line) (n := 0) (ψ := ((0, q) : X.E 0 × ℚ)) fun t => ⟨_, _, t • q, (K.exps 0).zero_mem t, rfl, rfl⟩)
  obtain z | z := le_total 0 c
  · simpa using K.line.cone.smul_mem z (this 1)
  simpa using K.line.cone.smul_mem (neg_nonneg.2 z) (this (-1))

end Kind

end FormsAsCovers.Summit.Far.Halves

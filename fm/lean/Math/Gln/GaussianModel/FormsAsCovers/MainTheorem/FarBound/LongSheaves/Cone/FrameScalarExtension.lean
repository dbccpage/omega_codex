import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Sites

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Near.Lift (fixed_of_central)
open scoped Pointwise

variable {K Φ 𝔽 V R N : Type} [OpField K] [OpField Φ] [OpField 𝔽] [Consts K Φ] [Fintype V] [Ring R] [AddCommGroup N] [Module R N] {Λ : Degrees K Φ}
  {sec sec' : V → V → AddSubgroup 𝔽} {x y : Φ} {j k : ℕ} {u v w : V}

variable (Φ) in
structure Widths where
  of : ℕ → Set Φ
  one (k : ℕ) : 1 ∈ of k
  mul {j k : ℕ} {x y : Φ} : x ∈ of j → y ∈ of k → x * y ∈ of (j + k)
  central {k : ℕ} {x : Φ} : x ∈ of k → x ∈ Submonoid.center Φ

theorem Widths.mono (W : Widths Φ) : Monotone W.of := fun j k l _ m => by simpa [l] using W.mul m (W.one (k - j))

theorem Widths.comm (W : Widths Φ) (m : x ∈ W.of k) (y) : Commute y x := Submonoid.mem_center_iff.1 (W.central m) y

theorem times_closure {φ : Φ →+* Module.End R N} (L Z) : times φ (AddSubgroup.closure L) Z ≤ times φ L Z := times_le.2 fun _ m v i => by
  induction m using AddSubgroup.closure_induction with
  | mem _ m => exact mem_times m i
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | neg _ _ a => simpa using a

variable (F : Λ.Frame sec) (ht : V → ℕ)

def Rises (k : ℕ) (x : Φ) : Prop := ∀ v w, ht w < ht v + k → F.act w w 1 * x * F.act v v 1 = 0

variable {F ht}

theorem Rises.mul (a : Rises F ht j x) (b : Rises F ht k y) : Rises F ht (j + k) (x * y) := fun v w l => by
  rw [← mul_one x, ← one_mul y, ← F.sum_one]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun u' _ => ?_
  obtain rfl | ne := eq_or_ne u u'
  · obtain p | p := lt_or_ge (ht w) (ht u + j)
    · simp only [← mul_assoc, a u w p, zero_mul]
    have := b v u (by omega)
    simp only [mul_assoc] at this ⊢; simp only [this, mul_zero]
  rw [mul_assoc x, ← mul_assoc (F.act u' u' 1), F.orth _ _ _ _ ne.symm]; simp

theorem rises_act (l : ht v + k ≤ ht w) (s) : Rises F ht k (F.act v w s) := fun v' w' lt => by
  obtain rfl | ne := eq_or_ne w' w
  · rw [mul_assoc, F.orth _ _ _ _ (by rintro rfl; omega), mul_zero]
  rw [F.orth _ _ _ _ ne, zero_mul]

theorem rises_zero (c : ∀ v, Commute (F.act v v 1) x) : Rises F ht 0 x := fun v w l => by
  rw [(c w).eq, mul_assoc, F.orth _ _ _ _ (by rintro rfl; omega), mul_zero]

variable (F ht) (W : Widths Φ)

def letters : Submonoid Φ where
  carrier := {z | ∃ k, ∃ x ∈ F.ring, Rises F ht k x ∧ ∃ y ∈ W.of k, x * y = z}
  one_mem' := ⟨0, 1, one_mem _, rises_zero fun _ => .one_right _, 1, W.one _, one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨_, x, a, b, y, c, rfl⟩ ⟨_, x', a', b', y', c', rfl⟩
    exact ⟨_, _, mul_mem a a', b.mul b', _, W.mul c c', (W.comm c x').mul_mul_mul_comm ..⟩

def ring : Subring Φ := .closure (letters F ht W)

variable {F ht W} {W' : Widths Φ}

theorem mem_ring : x ∈ ring F ht W ↔ x ∈ AddSubgroup.closure (letters F ht W : Set Φ) := by rw [ring, Subring.mem_closure_iff, Submonoid.closure_eq]

theorem mem_of_rises (m : x ∈ F.ring) (r : Rises F ht 0 x) : x ∈ ring F ht W := Subring.subset_closure ⟨0, x, m, r, 1, W.one _, mul_one _⟩

theorem rises_of_mem (m : x ∈ ring F ht W) : Rises F ht 0 x := fun v w l => by
  rw [mem_ring] at m
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨k, x, -, r, y, m, rfl⟩ := m; exact (r.mul (rises_zero fun _ => W.comm m _)) v w (by omega)
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, add_mul, a, b, add_zero]
  | neg _ _ a => simpa using a

theorem ring_mono (l : W.of ≤ W'.of) : ring F ht W ≤ ring F ht W' :=
  Subring.closure_mono fun _ ⟨k, x, a, b, y, c, e⟩ => ⟨k, x, a, b, y, l k c, e⟩

theorem ring_subset (top : ∀ v, ht v ≤ k) : (ring F ht W : Set Φ) ⊆ AddSubgroup.closure ((F.ring : Set Φ) * W.of k) := fun _ m => (AddSubgroup.closure_le _).2 (by
  rintro _ ⟨j, x, a, r, y, c, rfl⟩
  obtain l | l := le_or_gt j k
  · exact AddSubgroup.subset_closure (mul_mem_mul a (W.mono l c))
  have : (∑ v, F.act v v 1) * x * ∑ v, F.act v v 1 = 0 := by
    simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => r v w (by have := top w; omega)
  rw [F.sum_one, one_mul, mul_one] at this
  simp [this]) (mem_ring.1 m)

theorem ring_le_sup {C : Set Φ} (l : ∀ k, W'.of k ⊆ W.of k * C) : ring F ht W' ≤ ring F ht W ⊔ .closure C := Subring.closure_le.2 <| by
  rintro _ ⟨k, x, a, r, y, c, rfl⟩
  obtain ⟨y, m, z, i, rfl⟩ := l k c
  exact mul_assoc x y z ▸ mul_mem (le_sup_left (α := Subring Φ) (Subring.subset_closure ⟨k, x, a, r, y, m, rfl⟩)) (le_sup_right (α := Subring Φ) (Subring.subset_closure i))

variable (Λ W) in
def Widths.Bounded : Prop := ∀ k, ∃ (c : ℕ) (s : Φˣ), (∀ y, Commute s.1 y) ∧ ∀ x ∈ W.of k, s * x ∈ Λ.sec c

variable (lies : ∀ v, Lies F.S (F.act v v 1))
include lies

theorem const_mem (a : K) : ev (emb K Φ a) ∈ ring F ht W :=
  mem_of_rises (F.const a) (rises_zero fun v => ((lies v).apart (Words.lies_range even _) (disjoint_halves.symm.mono_left F.isRing.subset)).commute)

variable (bounded : W.Bounded Λ)
include bounded

theorem isRing : Λ.IsRing F.S (ring F ht W) where
  __ := F.isRing
  lies := Subring.closure_le (t := lying Φ _) |>.2 fun _ ⟨_, _, a, _, _, c, e⟩ => e ▸ mul_mem (F.isRing.lies a) ⟨∅, empty_subset _, countable_empty, fun g _ => fixed_of_central (W.central c) g⟩
  copy g := Subring.closure_le (t := (ring F ht W).comap (MulSemiringAction.toRingHom 𝔖 Φ (onEven g))) |>.2 <| by
    rintro _ ⟨k, x, a, r, y, c, rfl⟩
    have fix v : onEven g • F.act v v 1 = F.act v v 1 := (lies v).fixed fun t m => by obtain ⟨t, rfl⟩ := F.isRing.subset m; simp
    exact Subring.subset_closure ⟨k, _, F.isRing.copy g a, fun v w l => by rw [← fix v, ← fix w, ← smul_mul', ← smul_mul', r v w l, smul_zero], y, c,
      by simp [fixed_of_central (W.central c)]⟩
  tame e p := by
    obtain ⟨⟨c, h⟩, k, top⟩ := And.intro (F.isRing.tame e p) (Finite.exists_le ht)
    obtain ⟨d, s, comm, mem⟩ := bounded k
    refine ⟨c + d, fun R N _ _ _ G φ Z => (G.mono_left (((times_mono (ring_subset top) le_rfl).trans (times_closure ..)).trans (times_le.2 ?_))).trans
      ((h G φ (times φ (W.of k) Z)).trans (mul_le_mul' le_rfl ?_))⟩
    · rintro _ ⟨x, a, y, b, rfl⟩ v m; rw [map_mul]; exact mem_times a (mem_times b m)
    rw [← G.map_eq (f := φ s) ((Module.End.isUnit_iff _).1 (s.isUnit.map φ)).1 _ ⊥, Submodule.map_bot]
    refine G.mono_left (Submodule.map_le_iff_le_comap.2 ((times_times fun _ a _ b => mul_mem_mul a b).trans (times_le.2 ?_)))
    rintro _ ⟨x, a, y, b, rfl⟩ v i
    simpa [← (comm x).left_comm] using mem_times (φ := φ) (Λ.mul a (mem y b)) i

omit lies bounded in
variable (F ht W) in
def products (v w : V) : Set 𝔽 := {t | ∃ s ∈ sec v w, ∃ z ∈ Submonoid.center 𝔽, s * z = t ∧ ∃ k, ht v + k ≤ ht w ∧ ∃ y ∈ W.of k, ∀ u u' t, F.act u u' (t * z) = F.act u u' t * y}

variable (spans : ∀ v w, sec' v w ≤ .closure (products F ht W v w))

abbrev frame : Λ.Frame sec' :=
  have key {v w s} (m : s ∈ sec' v w) : F.act v w s ∈ ring F ht W ∧ (∀ u t, F.act w u t * F.act v w s = F.act v u (t * s)) ∧ ∀ g : 𝔖, F.act v w (g • s) = onEven g • F.act v w s := by
    replace m := spans v w m
    induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨s, a, z, c, rfl, k, l, y, b, e⟩ := m
      exact ⟨Subring.subset_closure ⟨k, _, F.mem a, rises_act l s, y, b, (e ..).symm⟩, fun u t => by rw [← mul_assoc t, e, e, ← mul_assoc, F.mul _ _ a],
        fun g => by rw [smul_mul', fixed_of_central c, e, e, smul_mul', F.copy g a, fixed_of_central (W.central b)]⟩
    | zero => simp
    | add _ _ _ _ a b => exact ⟨by simpa using add_mem a.1 b.1, by simp [mul_add, a.2, b.2]⟩
    | neg _ _ a => simpa using a
  { F with
    ring := ring F ht W
    isRing := isRing lies bounded
    const := const_mem lies
    mem m := (key m).1
    mul w t m := (key m).2.1 w t
    copy g _ _ _ m := (key m).2.2 g }

end FormsAsCovers.Summit.Far.Wide

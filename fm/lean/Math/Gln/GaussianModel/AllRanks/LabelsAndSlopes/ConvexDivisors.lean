import Gln.GaussianModel.AllRanks.LabelsAndSlopes.UnitMajorant
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Slope

namespace Grand.Label
open Set Tube Limit Filter Topology
open scoped ComplexOrder
variable {n : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} (U : Chart n N) (S Z : Set P) {ι : Type*}

def NefOn (u : P → ℝ) : Prop := ∃ Y, IsConvex Y ∧ Trivial (fun p => cols U (chain p)) S Y ∧ IsConvex fun p => u p + Y p

structure Inside (D : P → ℝ) : Prop where
  supports : U.Supports D
  mem : ∀ p ∈ Z, D p ≠ 0 → p ∈ S

def positive : Subsemiring (Class P) where
  carrier := {x | ∃ y ∈ nef P, ∀ D, Inside U S Z D → cls (z : P → ℝ) * cls D * x = cls (z : P → ℝ) * cls D * y}
  zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl⟩
  one_mem' := ⟨1, one_mem _, fun _ _ => rfl⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, fun D h => by rw [mul_add, mul_add, b D h, d D h]⟩
  mul_mem' {_ x} := fun ⟨y, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, fun D h => by linear_combination x * b D h + y * d D h⟩

variable {U S Z} {u v D B : P → ℝ} {x : Class P} {C : ℝ}

theorem LivesOn.norm_num_le (h : LivesOn x Z) (hx : x ∈ nef P) (t : Tame B) (l : ∀ p ∈ Z, |D p| ≤ C * B p) :
    ‖num (x * cls D)‖ ≤ |C| * ‖num (x * cls B)‖ := by
  by_cases tD : Tame D
  swap; · rw [cls_of_not_tame tD, mul_zero, map_zero, norm_zero]; positivity
  have := (Limit.norm_num_le (tD.abs.max (t.mul C)) (fun _ => le_max_left _ _) hx).trans (Complex.re_le_norm _)
  rw [mul_comm, mul_comm _ x, h.congr (tD.abs.max (t.mul C)) (t.mul C) fun p hp => max_eq_right (l p hp), cls_real_mul] at this
  simpa using this

theorem Inside.norm_num_le (hD : Inside U S Z D) (hB : Inside U S Z B) (hZ : LivesOn (cls (z : P → ℝ)) Z) (hx : x ∈ positive U S Z)
    (l : ∀ p ∈ S, |D p| ≤ C * B p) : ‖num (cls (z : P → ℝ) * cls D * x)‖ ≤ |C| * ‖num (cls (z : P → ℝ) * cls B * x)‖ := by
  obtain ⟨y, hy, e⟩ := hx
  rw [e D hD, e B hB, mul_right_comm, mul_right_comm _ _ y]
  refine (hZ.mul_right y).norm_num_le (mul_mem isConvex_z.mem_nef hy) hB.supports.tame fun p hp => ?_
  by_cases m : p ∈ S; · exact l p m
  simp [not_imp_comm.1 (hD.mem p hp) m, not_imp_comm.1 (hB.mem p hp) m]

theorem Inside.num_nonneg (hD : Inside U S Z D) (h0 : 0 ≤ D) (hx : x ∈ positive U S Z) : 0 ≤ num (cls (z : P → ℝ) * cls D * x) := by
  obtain ⟨y, hy, e⟩ := hx
  rw [e D hD, mul_assoc, mul_left_comm]; exact Limit.num_nonneg h0 (mul_mem isConvex_z.mem_nef hy)

namespace NefOn

theorem tame (h : NefOn U S u) : Tame u := let ⟨_, a, _, b⟩ := h; (b.tame.sub a.tame).congr fun _ => add_sub_cancel_right _ _

theorem mono {S'} (h : NefOn U S u) (s : S' ⊆ S) : NefOn U S' u := h.imp fun _ h => ⟨h.1, h.2.1.mono s, h.2.2⟩

theorem of_convex (h : IsConvex u) : NefOn U S u := ⟨_, .zero, .of_zero fun _ _ => rfl, h.add .zero⟩

theorem of_concave (h : IsConvex u) (t : Trivial (fun p => cols U (chain p)) S u) : NefOn U S fun p => -u p := ⟨u, h, t, by simpa using .zero⟩

protected theorem add (h : NefOn U S u) (h' : NefOn U S v) : NefOn U S fun p => u p + v p :=
  let ⟨_, a, t, b⟩ := h; let ⟨_, a', t', b'⟩ := h'; ⟨_, a.add a', t.add t', (b.add b').congr fun _ => by ring⟩

protected theorem max (h : NefOn U S u) (h' : NefOn U S v) : NefOn U S fun p => max (u p) (v p) :=
  let ⟨_, a, t, b⟩ := h; let ⟨_, a', t', b'⟩ := h'
  ⟨_, a.add a', t.add t', ((b.add a').max (b'.add a)).congr fun _ => by rw [← max_add_add_right]; congr 1 <;> ring⟩

protected theorem mul (h : NefOn U S u) (hC : 0 ≤ C) : NefOn U S fun p => C * u p :=
  let ⟨_, a, t, b⟩ := h; ⟨_, a.const_mul hC, t.mul (.const C), (b.const_mul hC).congr fun _ => mul_add ..⟩

protected theorem sum {s : Finset ι} {u : ι → P → ℝ} (h : ∀ i ∈ s, NefOn U S (u i)) : NefOn U S fun p => ∑ i ∈ s, u i p := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction u (NefOn U S) (fun _ _ => .add) (of_convex .zero) h

theorem mem_positive (h : NefOn U S u) (sub : S ⊆ placesNotOverInfinity P U) (hZ : LivesOn (cls (z : P → ℝ)) Z) : cls u ∈ positive U S Z := by
  have ⟨Y, a, t, b⟩ := h
  refine ⟨_, b.mem_nef, fun D hD => ?_⟩
  rw [cls_add h.tame a.tame, mul_add, ((separation P U).some.mono sub zero_le_one fun _ _ => (one_mul _).ge).mul_eq_zero (U.tame_time P)
    (fun _ => U.time_nonneg _) hD.supports hZ hD.mem t, add_zero]

end NefOn

variable (P U)

theorem exists_nefOn_enter : ∃ u, NefOn U (placesNotOverInfinity P U) u ∧ (U.datum.Clean → ∀ p ∈ placesNotOverInfinity P U, u p = U.enter (chain p)) := by
  have : NeZero n := ⟨by have := Setting.two_le_dim P; omega⟩
  choose Y cY eY using exists_convex_single P U
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun j p => -Y j p, Finset.sup'_induction _ _ (fun _ a _ b => NefOn.max a b) fun j _ =>
    .of_concave (cY j) ((trivialOn_arrivalTime U (atom_mem U _)).neg.congr fun p hp => (eY j p hp).symm), fun cl p hp => ?_⟩
  obtain ⟨j, e⟩ := exists_arrivalTime_eq_enter hp cl.1
  simp only [Finset.sup'_apply, eY _ p hp, neg_neg]
  exact le_antisymm (Finset.sup'_le _ _ fun j _ => arrivalTime_le_enter hp (atom_mem U _) (atom_single_ne U j)) (Finset.le_sup'_of_le _ (Finset.mem_univ j) e.le)

noncomputable def first : P → ℝ := (exists_nefOn_enter P U).choose

noncomputable def last (p : P) : ℝ := -(exists_convex_leave P U).choose p

theorem nefOn_first : NefOn U (placesNotOverInfinity P U) (first P U) := (exists_nefOn_enter P U).choose_spec.1

theorem convex_last : IsConvex fun p => -last P U p := (exists_convex_leave P U).choose_spec.1.congr fun _ => (neg_neg _).symm

theorem tame_first : Tame (first P U) := (nefOn_first P U).tame

theorem tame_last : Tame (last P U) := (exists_convex_leave P U).choose_spec.1.tame.neg

variable {P U}

theorem first_eq (cl : U.datum.Clean) : ∀ p ∈ placesNotOverInfinity P U, first P U p = U.enter (chain p) := (exists_nefOn_enter P U).choose_spec.2 cl

theorem last_eq (p) (h : p ∈ placesNotOverInfinity P U) : last P U p = U.leave (chain p) := neg_eq_iff_eq_neg.2 ((exists_convex_leave P U).choose_spec.2 p h)

variable (U) in
theorem exists_before_le {B : Test (Fin n) ℝ} (f : N.Fits B) {R : ℝ} (sB : ∀ x, B x ≠ 0 → ‖𝔸.real x‖ ≤ R) : ∃ s : Finset U.datum.atoms, 0 ∉ s ∧
    ∀ c, U.IsSharp c → c.before N.mod (U.enter c) B ≤ B 0 * U.enter c + ∑ a ∈ s, B.seminorm 0 * (U.leave c - arr U a c) := by
  classical
  let s := (grid (Fin n) (R / spacing U) ×ˢ Finset.univ).subtype (· ∈ U.datum.atoms)
  refine ⟨s.erase 0, s.notMem_erase 0, fun c h => ?_⟩
  have zero (a : U.datum.atoms) (ha : a ∉ insert 0 s) : B (N.point (Datum.point N (U.g c) a)) = 0 := not_not.1 fun z => ha <| by
    replace z := sB _ z
    rw [point_eq] at z
    exact Finset.mem_insert_of_mem (Finset.mem_subtype.2 (Finset.mem_product.2 ⟨mem_grid fun i => (norm_le_pi_norm (pt a.1.1) i).trans
      ((le_div_iff₀' (spacing_pos U)).2 ((le_norm_pos h _).trans z)), Finset.mem_univ _⟩))
  have s₁ := (hasSum_atoms h fun x => B (N.point x) * entryTime c N x).1 (hasSum_sum_of_ne_finset_zero fun a ha => mul_eq_zero_of_left (zero a ha) _)
  have s₂ := ((c.hasSum_mass N h.z_eq (enter_mem h) f).mul_right (U.enter c)).sub (hasSum_entryTime h.z_eq (enter_mem h) f s₁.summable)
  simp only [← mul_sub, sub_sub_cancel] at s₂
  rw [((hasSum_atoms h fun x => B (N.point x) * (U.enter c - entryTime c N x)).2 s₂).unique (hasSum_sum_of_ne_finset_zero fun a ha => mul_eq_zero_of_left (zero a ha) _),
    ← Finset.add_sum_erase _ _ (s.mem_insert_self 0), Finset.erase_insert_eq_erase, ZeroMemClass.coe_zero, map_zero, Window.point_zero, entryTime_zero, sub_zero]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a ha => ?_)
  exact mul_le_mul ((le_abs_self _).trans (B.norm_le_seminorm 0 _)) (sub_le_sub_right h.enter_lt.le _)
    (sub_nonneg.2 (arrivalTime_le_enter h a.2 fun e => Finset.ne_of_mem_erase ha (Subtype.ext e))) (B.seminorm_nonneg 0)

variable (P) in
theorem exists_nefOn_le (cl : U.datum.Clean) (φ : Exponent n) : ∃ d ≠ 0, ∀ᶠ ε in 𝓝 0, ∀ S ⊆ placesNotOverInfinity P U, (∀ p ∈ S, ¬(chain p).leg ∣ d) →
    (∀ p ∈ S, ∀ q ∈ S, dist (cols U (chain p)) (cols U (chain q)) ≤ ε) → ∃ v, NefOn U S v ∧ ∀ p ∈ S, |(chain p).val φ| + v p ≤ 0 := by
  obtain ⟨F, B, b, R, d, hd, f, sB, le⟩ := exists_bound U φ
  obtain ⟨s, s0, le'⟩ := exists_before_le U f sB
  refine ⟨d, hd, ?_⟩
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ s, n * ε * ‖pt a.1.1‖ < spacing U / 4 :=
    (eventually_all_finset s).2 fun a _ => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using spacing_pos U)
  filter_upwards [ev] with ε hε S sub leg near
  obtain rfl | ⟨q, hq⟩ := S.eq_empty_or_nonempty; · exact ⟨_, .of_convex .zero, by simp⟩
  choose! Y cY eY using fun a (ha : a ∈ s) => exists_convex_neg_arrivalTime P U a.2 (fun e => s0 ((Subtype.ext e : a = 0) ▸ ha)) (chain q)
  replace eY (a) (ha : a ∈ s) (p) (hp : p ∈ S) := eY a ha p (sub hp)
    (((dist_eq_norm _ _).trans_le (norm_pos_sub_le ..)).trans (le_trans (by gcongr; exact near p hp q hq) (hε a ha).le))
  have l : NefOn U S _ := .of_convex (convex_last P U)
  refine ⟨_, (((NefOn.of_convex (isConvex_G (-F))).add (l.mul (posPart_nonneg (b + B 0)))).add (((nefOn_first P U).mono sub).mul (negPart_nonneg (b + B 0)))).add
    (.sum (s := s) fun a ha => (l.add (.of_concave (cY a ha) (((trivialOn_arrivalTime U a.2).mono sub).neg.congr fun p hp => (eY a ha p hp).symm))).mul (B.seminorm_nonneg 0)),
    fun p hp => ?_⟩
  have h : U.IsSharp (chain p) := sub hp
  rw [map_neg, first_eq cl p h, last_eq p h, Finset.sum_congr (g := fun a => -(B.seminorm 0 * (U.leave (chain p) - arr U a.1 (chain p)))) rfl
    fun a ha => by rw [eY a ha p hp]; ring, Finset.sum_neg_distrib]
  linarith [le _ h (leg p hp), le' _ h, mul_le_mul_of_nonneg_left h.enter_lt.le (posPart_nonneg (b + B 0)), congrArg (· * U.enter (chain p)) (posPart_sub_negPart (b + B 0))]

end Grand.Label

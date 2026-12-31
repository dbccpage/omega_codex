import Gln.GaussianModel.ArthurParameters.BottSamelson.Cell

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open Matrix Cartan Word Chevalley
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n}
  {w : List C.Node} [CommRing R] [CommRing S] {K : Type} [Field K] {s : C.Node} {e e' : ℕ → Bool} {i j N : ℕ}

variable (G) in
def Like (g h : GL n R⸨X⸩) : Prop := g⁻¹ * h ∈ G.I (loop R)

namespace Like
variable {f g h : GL n R⸨X⸩}

theorem refl : Like G g g := by simp [Like]
theorem symm (p : Like G g h) : Like G h g := by simpa [Like] using inv_mem p
theorem trans (p : Like G f g) (q : Like G g h) : Like G f h := by simpa [Like, mul_assoc] using mul_mem p q
@[simp] theorem mul_iff : Like G (f * g) (f * h) ↔ Like G g h := by simp [Like, mul_assoc]
theorem congr {g' h'} (p : Like G g g') (q : Like G h h') : Like G g h ↔ Like G g' h' := ⟨fun r => (p.symm.trans r).trans q, fun r => (p.trans r).trans q.symm⟩

theorem map (p : Like G g h) (φ : R →+* S) : Like G (.map (Loop.map φ) g) (.map (Loop.map φ) h) := by
  rw [Like, ← map_inv, ← map_mul]; exact (Loop.maps φ).mem_group G p

theorem of_map {φ : R →+* S} (p : Like G (.map (Loop.map φ) g) (.map (Loop.map φ) h)) (inj : Function.Injective φ) : Like G g h := by
  rw [Like, ← map_inv, ← map_mul] at p
  unfold Like; generalize g⁻¹ * h = g at p
  refine ⟨G.mem_scheme_of_map _ (fun a b e => HahnSeries.ext (funext fun i => inj (congrArg (HahnSeries.coeff · i) e))) p.1, fun a b => Loop.mem_pow.2 fun i l => inj ?_⟩
  rw [← Loop.coeff_map, map_zero, ← Loop.mem_pow.1 (p.2 a b) i l]
  congr 1; simp [one_apply]

theorem pos {m : Gal K} {h} (p : Like G (G.chamber w m j) h) : G.pos (loop K) (G.chamber w m j) = G.pos (loop K) h := by
  rw [← G.pos_mul_I _ (G.chamber_mem _ _ _) p, mul_inv_cancel_left]

end Like

theorem like_affineRootSL2_iff {m m' : SL(2, R⟦X⟧)} : Like G (G.affineRootSL2 (loop R) s.aff m) (G.affineRootSL2 (loop R) s.aff m') ↔
    (m 0 0).constantCoeff * (m' 1 0).constantCoeff = (m 1 0).constantCoeff * (m' 0 0).constantCoeff := by
  rw [Like, ← map_inv, ← map_mul, affineRootSL2_mem_iwahori_iff, Loop.t_dvd, SL2.mul_apply]
  simp [adjugate_fin_two, neg_add_eq_sub, sub_eq_zero]

theorem like_loopSL {m m' : SL(2, R)} : Like G (G.loopSL s.aff m) (G.loopSL s.aff m') ↔ m 0 0 * m' 1 0 = m 1 0 * m' 0 0 := by simp [loopSL, like_affineRootSL2_iff]

theorem exists_follow (Q : SL(2, R) → Prop) {u} {m m₀ : Gal R} {g} (start : ∀ i, Q (m₀ i)) (like : Like G (G.chamber u m₀ j) (g * G.chamber u m j))
    (le : j ≤ N) (top : N ≤ u.length) (reach : ∀ i < N, ∀ b : SL(2, R), Associated (m i 1 0) (b 1 0) → ∃ r, Q r ∧ r 0 0 * b 1 0 = r 1 0 * b 0 0) :
    ∃ m' : Gal R, (∀ i, Q (m' i)) ∧ (∀ i < j, m' i = m₀ i) ∧ ∀ i ≥ j, i ≤ N → Like G (G.chamber u m' i) (g * G.chamber u m i) := by
  induction N, le using Nat.le_induction with
  | base => exact ⟨m₀, start, by simp, fun i a b => le_antisymm a b ▸ like⟩
  | succ N le ih =>
    obtain ⟨m', all, pre, like⟩ := ih (by omega) fun i l => reach i (by omega)
    obtain ⟨v, hv, z, e⟩ := (G.mem_I _).1 (like N le le_rfl)
    obtain ⟨c, rule⟩ := G.iwahori_mul_affineRootSL2 _ u[N] hv
    obtain ⟨v', hv', rule⟩ := rule z ((m N).map PowerSeries.C)
    obtain ⟨r, good, line⟩ := reach N (by omega) ((SL2.upper c * SL2.twist (char u[N].aff.root.wt z) ((m N).map PowerSeries.C)).map PowerSeries.constantCoeff)
      ⟨Units.map PowerSeries.constantCoeff.toMonoidHom (char u[N].aff.root.wt z)⁻¹, by simp [mul_apply, mul_comm]⟩
    have old (i) (l : i ≤ N) : G.chamber u (Function.update m' N r) i = G.chamber u m' i := G.chamber_congr fun _ _ => ⟨rfl, Function.update_of_ne (by omega) ..⟩
    refine ⟨Function.update m' N r, fun i => by grind, fun i l => (Function.update_of_ne (by omega) ..).trans (pre i l), fun i a b => ?_⟩
    obtain b | rfl := Nat.le_succ_iff.1 b
    · exact old i b ▸ like i a b
    rw [G.chamber_succ _ _ top, G.chamber_succ _ _ top, old N le_rfl, ← mul_assoc, eq_mul_of_inv_mul_eq e, mul_assoc, Like.mul_iff, Function.update_self]
    generalize SL2.upper c * _ = x at rule line
    refine (congrArg (Like G _) rule).mpr (((like_affineRootSL2_iff (m' := x)).2 (by simpa using line)).trans ?_)
    rw [Like, inv_mul_cancel_left]
    exact mul_mem (G.proUnipotentIwahori_le _ (G.radical_le _ _ hv')) (G.affTorus_mem ..)

theorem exists_schubert {m : Gal R} {v g} (p : G.InCell (loop R) (G.I (loop R)) v (G.chamber w m j)) (q : G.InCell (loop R) (G.I (loop R)) v g)
    (le : j ≤ w.length) (unit : ∀ i < j, IsUnit (m i 1 0)) (all : ∀ i < j, e i) : ∃ y, Like G (G.chamber w (chart e y) j) g := by
  obtain ⟨⟨a, ha, b, hb, eq⟩, c, hc, d, hd, rfl⟩ := And.intro p q
  obtain ⟨m', form, -, like⟩ := exists_follow (G := G) (u := w) (j := 0) (m := m) (g := c * a⁻¹) (∃ y, · = SL2.weyl * SL2.lower y) (fun _ => ⟨0, rfl⟩)
    (by simpa [Like] using mul_mem hc (inv_mem ha)) j.zero_le le fun i l b h => by
    obtain ⟨u, e⟩ := h.isUnit (unit i l)
    exact ⟨_, ⟨-(b 0 0 * u⁻¹), rfl⟩, by simp only [SL2.mul_apply]; simp [← e]⟩
  choose y form using form
  refine ⟨y, .trans (G.chamber_congr (m := chart e y) (m' := m') (fun i l => ⟨rfl, by simp [chart, all i l, form]⟩) ▸ like j j.zero_le le_rfl) ?_⟩
  simpa [Like, eq, mul_assoc] using mul_mem (inv_mem hb) hd

theorem length_path (w : List C.Node) (e) (l : i ≤ j) : (path w e j).length + i ≤ (path w e i).length + j := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have : (path w e (j + 1)).length ≤ (path w e j).length + 1 := (AffWeyl.length_mul_le ..).trans (by cases e j <;> cases w[j]? <;> simp)
    omega

theorem length_path_le (w : List C.Node) (e j) : (path w e j).length ≤ j := by simpa [path] using length_path w e j.zero_le

theorem of_reduced (red : (path w e j).length = j) (le : j ≤ w.length) (l : i < j) : e i ∧ IsFree w e i := by
  have a := length_path w e (i := i + 1) l
  have b := length_path_le w e i
  have step := path_succ w e (l.trans_le le)
  have t : e i := by_contra fun h => by simp only [h, Bool.false_eq_true, ite_false, mul_one] at step; rw [step] at a; omega
  refine ⟨t, l.trans_le le, fun p => ?_⟩
  have := AffWeyl.length_up p
  rw [show path w e (i + 1) * _ = path w e i by simp [step, t, mul_assoc]] at this
  omega

theorem pos_chart {m : Gal K} {c} (le : j ≤ w.length) (h : ∀ i < j, m i = chart e c i ∧ (¬IsFree w e i → c i = 0)) :
    G.pos (loop K) (G.chamber w m j) = path w e j := by
  rw [G.chamber_congr (w' := w) (m' := chart e fun i => if i < j then c i else 0) fun i l => by simp [(h i l).1, chart, l]]
  exact G.retracts_chart w e (fun i _ f => ite_eq_right_iff.2 fun l => (h i l).2 f) j le

theorem pos_move {g : GL n K⸨X⸩} {h} (mem : g ∈ G.scheme _) (up : (G.pos (loop K) g • s.aff).Pos) (ne : ¬Like G g (g * G.affineRootSL2 (loop K) s.aff h)) :
    (G.pos (loop K) (g * G.affineRootSL2 (loop K) s.aff h)).length = (G.pos (loop K) g).length + 1 := by
  rw [G.pos_up _ s mem up (by simpa [Like, affineRootSL2_mem_iwahori_iff] using ne), AffWeyl.length_up up]

theorem same_of_end {m m' : Gal K} (red : (path w e j).length = j) (le : j ≤ w.length) (p : ∀ i ≤ j, G.pos (loop K) (G.chamber w m i) = path w e i)
    (q : ∀ i ≤ j, G.pos (loop K) (G.chamber w m' i) = path w e i) (like : Like G (G.chamber w m j) (G.chamber w m' j)) : G.SameChambers w m m' j := by
  refine fun i l => Nat.decreasingInduction (motive := fun i _ => Like G (G.chamber w m i) (G.chamber w m' i)) (fun i l ih => by_contra fun ne => ?_) like l
  obtain ⟨t, lt, free⟩ := of_reduced red le l
  obtain ⟨h, b, hb, eq⟩ := G.exists_affineRootSL2_mul_iwahori _ w[i] ih ((m' i)⁻¹.map PowerSeries.C)
  have : Like G (G.chamber w m' i) (G.chamber w m i * G.affineRootSL2 (loop K) w[i].aff ((m i).map PowerSeries.C * h)) := .symm <| by
    simpa [← inv_mul_eq_of_eq_mul eq, G.chamber_succ _ _ lt, loopSL, Like, mul_assoc] using hb
  have e := pos_move (G.chamber_mem _ _ _) (by simpa [p i l.le, path_succ w e lt, t, mul_smul] using free) fun h => ne (h.trans this.symm)
  rw [← this.pos, p i l.le, q i l.le] at e; omega

theorem chart_inj {c c' : ℕ → R} (le : j ≤ w.length) (h : G.SameChambers w (chart e c) (chart e c') j) : ∀ i < j, c i = c' i :=
  have ⟨_, h⟩ := (G.sameChambers_iff (k := ℤ) le).1 h; fun i l => (h.chart_eq i l).2

theorem exists_integral (V : ValuationSubring K) {c : ℕ → K} (l : j < w.length) (pole : c j ∉ V) (pre : ∀ i < j, c i ∈ V) :
    ∃ m : Gal K, (∀ i a b, m i a b ∈ V) ∧ (∀ i ≤ j, m i = chart (Function.update e j !e j) (Function.update c j (-(c j)⁻¹)) i) ∧
      G.SameChambers w m (chart e c) w.length := by
  have ne : c j ≠ 0 := fun z => pole (z ▸ zero_mem _)
  let m₀ : Gal K := chart (Function.update e j !e j) fun i => if i ≤ j then Function.update c j (-(c j)⁻¹) i else 0
  have old (i) (l : i < j) : m₀ i = chart e c i := by simp [m₀, chart, l.le, l.ne]
  obtain ⟨m, int, eq, like⟩ := exists_follow (G := G) (u := w) (j := j + 1) (m := chart e c) (m₀ := m₀) (g := 1) (∀ a b, · a b ∈ V) (fun i a b => by
      have : (if i ≤ j then Function.update c j (-(c j)⁻¹) i else 0) ∈ V := by
        obtain h | rfl | h := lt_trichotomy i j
        exacts [by simp [h.le, h.ne, pre i h], by simpa using (V.mem_or_inv_mem _).resolve_left pole, by simp [h.not_ge]]
      simp only [m₀, chart, SL2.mul_apply]
      generalize (if i ≤ j then Function.update c j (-(c j)⁻¹) i else 0) = x at this
      split_ifs <;> fin_cases a <;> fin_cases b <;> simp [this])
    (by
      rw [one_mul, G.chamber_succ _ _ l, G.chamber_succ _ _ l, G.chamber_congr fun i l => ⟨rfl, old i l⟩, Like.mul_iff, like_loopSL]
      simp only [m₀, chart, SL2.mul_apply]; cases e j <;> simp [ne]) l le_rfl fun _ _ b _ => by
    obtain ⟨x, mem, h | h⟩ : ∃ x ∈ V, b 1 0 = x * b 0 0 ∨ b 0 0 = x * b 1 0 := by
      by_cases p : b 0 0 = 0; exact ⟨0, by simp [p]⟩
      by_cases q : b 1 0 = 0; exact ⟨0, by simp [q]⟩
      exact (V.mem_or_inv_mem (b 1 0 / b 0 0)).elim (⟨_, ·, by simp [p]⟩) (⟨_, ·, by simp [q]⟩)
    · exact ⟨SL2.lower x, by simp [Fin.forall_fin_two, mem, h]⟩
    · exact ⟨SL2.weyl * SL2.lower (-x), by simp only [SL2.mul_apply]; simp [Fin.forall_fin_two, mem, h]⟩
  refine ⟨m, int, fun i l => by simp [eq i (by omega), m₀, chart, l], fun i top => ?_⟩
  obtain low | high := le_or_gt i j
  · simp [G.chamber_congr (j := i) fun a _ => ⟨rfl, (eq a (by omega)).trans (old a (by omega))⟩]
  · simpa [Like] using like i high top

end ArthurParameters.Carrier.Extend

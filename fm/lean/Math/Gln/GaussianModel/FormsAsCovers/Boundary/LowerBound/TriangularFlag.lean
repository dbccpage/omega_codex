import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.FlagConfinement
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.BallPoints

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Filter Topology Finset
open Bars (Whole HasBars Std slack triangularExceptionalSet)
open scoped Matrix
variable {n k : ℕ} {c : Chain n} {s : ℝ} {x y : Fin n → 𝔸} {i j : Fin n} {u : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}

theorem mem_stab_moved {g : GL (Fin n) 𝔸} : x ∈ (g⁻¹ • c).fwd.stab s ↔ g.1 *ᵥ x ∈ c.fwd.stab s := by
  rw [← (c.carries_smul g⁻¹).mem_stab_iff, inv_mulVec_mulVec]; rfl

theorem isBall_smul (h : IsBall c.fwd.1 s) (g : GL (Fin n) 𝔸) : IsBall (g • c).fwd.1 s := ⟨fun a => Radii.ae_move g one_pos (h.1 a), h.2⟩

@[simp] theorem integral_up {g : GL (Fin n) ℝ} : Integral ((up g).1 *ᵥ x) ↔ Integral x := by rw [up_mulVec]; rfl

theorem Integral.sub_zsmul (a : Integral x) (b : Integral y) (m : ℤ) : Integral (x - m • y) := fun i => sub_mem (a i) (zsmul_mem (b i) m)

theorem Born.reduce (B : Born c k s) (m : x ∈ c.fwd.stab s) (int : Integral x) :
    ∃ y ∈ c.fwd.stab s, Integral y ∧ (∀ j : Fin n, j < k → |(y j).1| ≤ 2⁻¹) ∧ ∀ j : Fin n, k ≤ j → y j - x j ∈ null := by
  induction k generalizing x with
  | zero => exact ⟨x, m, int, by simp, by simp⟩
  | succ k ih =>
    replace ih {x} := @ih x (B.mono le_rfl)
    obtain l | l := le_or_gt n k
    · exact (ih m int).imp fun y h => ⟨h.1, h.2.1, fun j _ => h.2.2.1 j (by omega), by omega⟩
    obtain ⟨t, mt, v⟩ := B ⟨k, l⟩ (by simp)
    obtain ⟨y, a, b, lo, hi⟩ := ih (sub_mem m (zsmul_mem mt (round (x ⟨k, l⟩).1))) (int.sub_zsmul v.int _)
    refine ⟨y, a, b, fun j le => (Nat.lt_succ_iff_lt_or_eq.1 le).elim (lo j) ?_, fun j le => ?_⟩
    · rintro rfl
      simpa [sub_eq_zero.1 (mem_null.1 (hi j le_rfl)).1, sub_eq_zero.1 (mem_null.1 v.one).1] using abs_sub_round (x j).1
    · convert sub_mem (hi j (by omega)) (zsmul_mem (v.zero j le) (round (x ⟨k, l⟩).1)) using 1
      simp only [Pi.sub_apply, Pi.smul_apply]; abel

theorem Born.reduced (B : Born c (i + 1) s) : ∃ t ∈ c.fwd.stab s, IsVec i t ∧ ∀ j < i, |(t j).1| ≤ 2⁻¹ :=
  have ⟨x, m, v⟩ := B i (by simp)
  have ⟨y, m, int, lo, hi⟩ := (B.mono (l := i) le_rfl).reduce m v.int
  ⟨y, m, ⟨int, by simpa using add_mem (hi i le_rfl) v.one, fun j l => by simpa using add_mem (hi j l.le) (v.zero j l)⟩, lo⟩

theorem IsVec.real (v : IsVec i x) (l : i ≤ j) : (x j).1 = if j = i then 1 else 0 := by
  simpa [sub_eq_zero, Pi.single_apply, apply_ite Prod.fst] using v.high l

def Unipotent (u : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ ⦃i j⦄, j ≤ i → u i j = (1 : Matrix _ _ ℝ) i j

theorem Unipotent.apply (h : Unipotent u) (z : ∀ l > j, v l = 0) : (u *ᵥ v) j = v j := by
  rw [← congrFun (Matrix.one_mulVec v) j]; simp only [Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun l _ => (le_or_gt l j).elim (by simp only [h ·]) (by simp [z l ·])

theorem Unipotent.zero (h : Unipotent u) (z : ∀ l > j, (u *ᵥ v) l = 0) (l) : j < l → v l = 0 := by
  induction l using WellFoundedGT.induction with | _ l ih
  exact fun a => (h.apply fun k b => ih k b (a.trans b)).symm.trans (z l a)

theorem Unipotent.eventually {V} (h : Unipotent u) (m : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∀ᶠ T in 𝓝 u, ∃ g ∈ V, IsLower g ∧ ∃ w, Unipotent w ∧ T * w = g.1 := by
  obtain ⟨A, eA⟩ : ∃ A : Fin n → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ, ∀ i T a b, A i T a b = if a < i then T a b else if a = b then 1 else 0 := ⟨_, fun _ _ _ _ => rfl⟩
  have cA (i) : Continuous (A i) := continuous_matrix fun a b => by simp only [eA]; split_ifs <;> fun_prop
  have det (i) : (A i u).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun a b (l : b < a) => by simp [eA, h l.le, l.ne']]; simp [eA, h le_rfl]
  obtain ⟨w, ew⟩ : ∃ w : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ, ∀ T a i, w T a i = (A i T)⁻¹ a i := ⟨_, fun _ _ _ => rfl⟩
  have cw : ContinuousAt w u := continuousAt_pi.2 fun a => continuousAt_pi.2 fun i => by
    have := (continuousAt_matrix_inv (A i u) (by rw [det, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)).comp (cA i).continuousAt
    simp only [ew]; exact continuousAt_pi.1 (continuousAt_pi.1 this a) i
  have good : ∀ᶠ T in 𝓝 u, Unipotent (w T) ∧ ∀ ⦃a i⦄, a < i → (T * w T) a i = 0 := by
    filter_upwards [eventually_all.2 fun i => (cA i).matrix_det.continuousAt.eventually_ne ((det i).trans_ne one_ne_zero)] with T z
    have e (a i) := congrFun₂ (Matrix.mul_nonsing_inv _ (z i).isUnit) a i
    exact ⟨fun a i l => by simpa [Matrix.mul_apply, eA, ew, l.not_gt, Matrix.one_apply] using e a i, fun a i l => by simpa [Matrix.mul_apply, eA, ew, l, l.ne] using e a i⟩
  have one : u * w u = 1 := Matrix.ext fun a i => have g := good.self_of_nhds; (lt_or_ge a i).elim (fun l => by simp [g.2 l, l.ne]) fun l =>
    (h.apply (v := (w u · i)) fun k m => by simp [g.1 (l.trans m.le), (l.trans_lt m).ne']).trans (g.1 l)
  have lim := tendsto_id.mul cw.tendsto
  rw [one] at lim
  filter_upwards [good, lim (map_nhds_one ▸ image_mem_map (m := Units.val) m)] with T a ⟨g, m, e⟩
  exact ⟨g, m, fun _ _ l => e ▸ a.2 l, _, a.1, e.symm⟩

theorem exists_lower {V} (m : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∀ᶠ ε in 𝓝[>] 0, ∀ t : Fin n → Fin n → 𝔸, (∀ i, Std ε 2 i (t i)) →
    ∃ g ∈ V, IsLower g ∧ ∃ w, Unipotent w ∧ (Matrix.of fun j i => (t i j).1) * w = g.1 := by
  let U (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := fun j i => if j < i then A j i else if j = i then 1 else 0
  have cU : Continuous U := continuous_pi fun _ => continuous_pi fun _ => by simp only [U]; split_ifs <;> fun_prop
  obtain ⟨δ, z, h⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := (0 : Fin n → Fin n → ℝ)) (P := fun E A => ∃ g ∈ V, IsLower g ∧ ∃ w, Unipotent w ∧ Matrix.of (E + U A) * w = g.1) fun A _ =>
      ((continuous_fst.add (cU.comp continuous_snd)).tendsto' (0, A) (U A) (zero_add _)).eventually
        (Unipotent.eventually (u := .of (U A)) (fun i j l => by simp [U, l.not_gt, Matrix.one_apply]) m)
  filter_upwards [Ioo_mem_nhdsGT z] with ε l t s
  simpa using h (y := (fun j i => (t i j).1) - U fun j i => if j < i then (t i j).1 else 0) ((dist_pi_lt_iff z).2 fun j => (dist_pi_lt_iff z).2 fun i =>
    (lt_or_ge j i).elim (by simpa [U, ·]) fun a => by simpa [U, a.not_gt] using ((s i).high j a).trans l.2) (fun j i => if j < i then (t i j).1 else 0)
    ((dist_pi_le_iff zero_le_one).2 fun j => (dist_pi_le_iff zero_le_one).2 fun i => by split_ifs with a; exacts [by simpa using ((s i).low j a).le, by simp])

theorem slack_pos : 0 < slack n := by unfold slack; positivity

theorem exists_standard {V} (m : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∃ ε > 0, ε ≤ slack n ∧ ∀ {c : Chain n} {t y d}, HasBars c ε 2 t y d → Whole c → c.z = 0 →
    c.mirror.z = 0 ∧ ∃ g ∈ V, IsLower g ∧ Tri c g ∧ ∀ k : Fin n, Born ((up g)⁻¹ • c) (k + 1) (y k) ∧ HasIntegerLeadingCoords ((up g)⁻¹ • c) k (d k) := by
  obtain ⟨ε, gauss, ⟨zε, le⟩, -, tiny⟩ := ((exists_lower m).and (Eventually.and (Ioc_mem_nhdsGT (slack_pos (n := n))) (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 2⁻¹ / (n + 1))))).exists
  rw [le_div_iff₀ (by positivity)] at tiny
  refine ⟨ε, zε, le, fun {c t y d} h w z => ?_⟩
  obtain ⟨z', b, T, eb⟩ := h.triangular w le dvd_rfl z
  obtain ⟨g, m, low, u, hu, e⟩ := gauss t h.std
  suffices key : _ from ⟨z', g, m, low, ⟨fun s => isBall_smul (T.ball s) _, fun k => ⟨_, (key k).1, HasIntegerLeadingCoords.mono (key k).2 (h.lt k).le le_rfl⟩⟩, key⟩
  have repr (x : Fin n → 𝔸) : b.repr (real ((up g).1 *ᵥ x)) = u *ᵥ fun j => (x j).1 := by
    rw [← b.repr_sum_self (u *ᵥ _), up_mulVec, ← e, ← Matrix.mulVec_mulVec]
    generalize (u *ᵥ _ : Fin n → ℝ) = v
    congr 2; ext j; simp [eb, Matrix.mulVec, dotProduct, mul_comm]
  have mem (i) := w.mem_stab (T.ball _) (h.born i)
  have born (k : Fin n) : Born ((up g)⁻¹ • c) (k + 1) (y k) := fun i l => by
    obtain ⟨x, ex⟩ : ∃ x, (up g).1 *ᵥ x = t i := (mulEquiv (up g)).surjective _
    have r := repr x
    have f (j) (l : i ≤ j) := (h.std i).residue j l
    rw [ex, ← eb, b.repr_self] at r
    simp only [← ex, up_mulVec, finite_apply] at f
    have z := hu.zero (j := i) (v := fun j => (x j).1) fun l a => by simp [← r, a.ne]
    exact ⟨x, mem_stab_moved.2 (ex ▸ c.stab_mono (h.mono (Nat.le_of_lt_succ l)) (mem i)), integral_up.1 (ex ▸ integral_iff.2 (h.std i).int),
      mem_null.2 ⟨by simp [← hu.apply z, ← r], by simpa using f i le_rfl⟩, fun j l => mem_null.2 ⟨z j l, by simpa [l.ne'] using f j l.le⟩⟩
  have alive {k j : Fin n} {x} (l : k ≤ j) (m : x ∈ ((up g)⁻¹ • c).fwd.stab (d k)) (int : Integral x) (z : ∀ l > j, (x l).1 = 0) : ∃ m : ℤ, (x j).1 = m := by
    simpa only [repr, hu.apply z] using T.alive (u := real ((up g).1 *ᵥ x)) ⟨_, ⟨mem_stab_moved.1 m, integral_iff.1 (integral_up.2 int)⟩, rfl⟩ l fun i a => by
      rw [repr, hu.apply fun _ b => z _ (a.trans b), z i a]
  have even {k : Fin n} {x} (m : x ∈ ((up g)⁻¹ • c).fwd.stab (d k)) (int : Integral x) (z : ∀ l ≥ k, (x l).1 = 0) (j) (l : k ≤ j) : (x j).2 ∈ multiples 2 := by
    set r := u *ᵥ fun j => (x j).1
    let v := (up g).1 *ᵥ x - ∑ i ∈ Iio k, ⌊r i⌋ • t i
    have bound (j) {R} (p : 0 ≤ R) (le : ∀ i < k, |real (t i) j| ≤ R) : |real v j| ≤ n * R := by
      have : real v = ∑ i ∈ Iio k, Int.fract (r i) • real (t i) := by
        simp only [v, Int.fract, sub_smul, sum_sub_distrib, map_sub, map_sum, map_zsmul, Int.cast_smul_eq_zsmul, sub_left_inj]
        rw [← b.sum_repr (real _), repr, ← sum_subset (subset_univ (Iio k)) fun i _ a => by
          rw [hu.apply fun l _ => z l (by grind), z i (by grind), zero_smul]]
        simp only [eb, r]
      simp only [this, WithLp.ofLp_sum, Finset.sum_apply]
      grw [abs_sum_le_sum_abs, sum_le_card_nsmul _ _ R fun i a => by
        simpa [-real_apply, Int.abs_fract] using mul_le_mul (Int.fract_lt_one (r i)).le (le i (mem_Iio.1 a)) (abs_nonneg _) zero_le_one]
      simp; gcongr; exact k.2.le
    have iff : finite v j ∈ multiples 2 ↔ (x j).2 ∈ multiples 2 := by
      simp only [v, map_sub, map_sum, map_zsmul, Pi.sub_apply, Finset.sum_apply, up_mulVec]
      rw [sub_eq_add_neg]
      exact add_mem_cancel_right (neg_mem <| sum_mem fun i a => zsmul_mem (by simpa [show j ≠ i by grind] using (h.std i).residue j (by grind)) _)
    refine iff.1 (by_contra fun odd => (h.clean k).notMem_of_mem_left (a := v) (Bars.points_of_stab (sub_mem (mem_stab_moved.1 m) (sum_mem fun i a =>
      zsmul_mem (c.stab_mono ((h.mono (mem_Iio.1 a).le).trans (h.lt k).le) (mem i)) _))) ⟨?_, fun j => ?_, j, l, .inr odd⟩)
    · simp only [v, map_sub, map_sum, map_zsmul]; exact sub_mem (integral_iff.1 (integral_up.2 int)) (sum_mem fun i _ => zsmul_mem (h.std i).int _)
    split_ifs with a
    · linarith [bound j zero_le_two fun i _ => by
        have := (h.std i).low j; have := (h.std i).high j; have : ε ≤ 1 := by nlinarith [n.cast_nonneg (α := ℝ)]
        grind only [abs_lt, abs_le]]
    · linarith [bound j zε.le fun i l => by simpa [show j ≠ i by omega] using ((h.std i).high j (by omega)).le]
  have sub {i : Fin n} {x t : Fin n → 𝔸} {m : ℤ} (v : IsVec i t) (e : (x i).1 = m) (z : ∀ l > i, (x l).1 = 0) (l) (a : i ≤ l) : ((x - m • t) l).1 = 0 := by
    obtain rfl | b := a.eq_or_lt
    exacts [by simp [v.real a, e], by simp [v.real a, z l b, b.ne']]
  refine fun k => ⟨born k, fun j l x m int z => ?_⟩
  obtain ⟨a, e⟩ := alive l m int (z · · |>.1)
  obtain ⟨t, mt, v⟩ := born j j (by simp)
  replace mt := stab_mono _ (h.lt j).le mt
  suffices ((x - a • t) j).2 ∈ multiples 2 from ⟨a, mem_null.2 ⟨by simp [e], by simpa [mul_sub] using add_mem this (zsmul_mem (mem_null.1 v.one).2 a)⟩⟩
  replace z := sub v e (z · · |>.1)
  replace int := int.sub_zsmul v.int a
  obtain le | le := le_total (d k) (d j)
  · exact even (sub_mem (stab_mono _ le m) (zsmul_mem mt a)) int z j le_rfl
  replace m := sub_mem m (zsmul_mem (stab_mono _ le mt) a)
  have (i : ℕ) (ki : k ≤ i) : i ≤ j → ∀ x ∈ ((up g)⁻¹ • c).fwd.stab (d k), Integral x → (∀ l : Fin n, i ≤ l → (x l).1 = 0) → (x j).2 ∈ multiples 2 := by
    induction i, ki using Nat.le_induction with
    | base => exact fun l x m int z => even m int z j l
    | succ i ki ih =>
      intro ij x m int z
      obtain ⟨a, e⟩ := alive (j := ⟨i, by omega⟩) ki m int z
      obtain ⟨t, mt, v⟩ := born j ⟨i, by omega⟩ (by simp; omega)
      simpa using add_mem (ih (by omega) _ (sub_mem m (zsmul_mem (stab_mono _ ((h.lt j).le.trans le) mt) a)) (int.sub_zsmul v.int a) (sub v e z))
        (zsmul_mem (mem_null.1 (v.zero j ij)).2 a)
  exact this j l le_rfl _ m int z

end FormsAsCovers.Boundary.Lower

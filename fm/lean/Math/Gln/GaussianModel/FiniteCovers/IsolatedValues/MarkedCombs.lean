import Gln.GaussianModel.FiniteCovers.IsolatedValues.LowCostMarks
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Lemmas
import Gln.GaussianModel.FiniteCovers.Probes.Average
import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Probes Set Real MeasureTheory
open scoped BigOperators

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {Q R ε : ℝ} {β : Z → ℝ} {z : Z}

variable (P) in
structure Mark where
  y : Z → L.SubspaceFlag
  stepwise : Stepwise y
  rat (z t) : P.Rat (y z t)
  inW (z t) : P.IsSubspaceOfW (y z t)

theorem Mark.cellIn (m : Mark P) : CellIn P.IsSubspaceOfW m.y := ⟨m.stepwise, m.inW⟩

def Mark.const (x : ℝ) : Mark P := ⟨fun _ => Flag.const x, .const _, fun _ => (isLat_class P.Rat).const x, fun _ => (isLat_class (On _)).const x⟩

structure Mark.IsStepwiseBoundedMark (m : Mark P) (C : ℕ) (Q : ℝ) : Prop where
  flag : IsBoundedMark P C Q m.y
  step {w h ξ ℓ} : Bounds Q w h ξ ℓ → ∀ t, NearBoundedHeightSubbundle (Q ^ C) Q⁻¹ (cellwise (P.K w) (strip h ξ ℓ) (m.y · t))

namespace Comb
variable (c : Comb)

abbrev interval (i : Fin c.J) : Set ℝ := Ioo (c.ξ i) (c.ξ i + c.ℓ)

abbrev tooth (i : Fin c.J) : Z → ℝ := strip (c.h i) (c.ξ i) c.ℓ

def profile : Z → ℝ := ∑ i, c.tooth i

abbrev Thresholds := Fin c.J → Fin (2 * c.b ^ 9)

instance : NeZero (2 * c.b ^ 9) := ⟨by have := c.two_le; positivity⟩

def free : Mark P := .const c.b

theorem b_pos : (0 : ℝ) < c.b := by have := c.two_le; positivity

theorem ℓ_le_half : c.ℓ ≤ 1 / 2 := c.ℓ_le.trans (tolerance_le_half c.two_le)

theorem mass_le_one (i) : c.h i * c.ℓ ≤ 1 := by
  have b : (2 : ℝ) ≤ c.b := by exact_mod_cast c.two_le
  refine (c.mass_le i).trans ?_
  rw [toleranceBound, mul_inv_le_iff₀ (by positivity), one_mul]
  exact le_trans (by nlinarith) (pow_le_pow_right₀ (m := 2) (by linarith) (by norm_num))

theorem isOpenProfile_tooth (i) : IsOpenProfile (c.tooth i : Z → ℝ) := FiniteCoverTheory.Cells.isOpenProfile_strip (c.h_pos i).le ..

theorem mass_tooth (i) : mass (c.tooth i : Z → ℝ) = c.h i * c.ℓ := by
  rw [FiniteCoverTheory.Cells.mass_strip (by linarith [c.ℓ_pos])]; ring

theorem mass_tooth_pos (i) : 0 < mass (c.tooth i : Z → ℝ) := c.mass_tooth (Z := Z) i ▸ mul_pos (c.h_pos i) c.ℓ_pos

theorem fibred_tooth (P : Plane L Z) (i) (l : 2 ≤ w) : Fibred (P.K w) (c.tooth i) w P.IsSubspaceOfW :=
  P.fibred (c.isOpenProfile_tooth i) (((c.mass_tooth i).trans_le (c.mass_le_one i)).trans_lt (by exact_mod_cast l))

theorem isOpenProfile : IsOpenProfile (c.profile : Z → ℝ) :=
  Finset.sum_induction _ IsOpenProfile (fun _ _ => .add) .zero fun i _ => c.isOpenProfile_tooth i

theorem mass_profile : mass (c.profile : Z → ℝ) = 2 * c.b := by
  simp only [mass, profile, Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => (c.isOpenProfile_tooth i).profile.integrable, ← c.total]
  exact Finset.sum_congr rfl fun i _ => c.mass_tooth i

open Classical in
def marking (m : Fin c.J → Mark P) (t : c.Thresholds) : Marking P where
  ψ := c.profile
  N z := Finset.univ.inf fun i => if Z.pos z ∈ c.interval i then (m i).y z (threshold c.b (t i)) else ⊤
  profile := c.isOpenProfile
  stepwise := (Stepwise.pi fun i => Stepwise.ite (.pos_mem (c.ξ i) (c.ξ i + c.ℓ)) ((m i).stepwise.comp (· (threshold c.b (t i)))) (.const ⊤)).comp
    Finset.univ.inf
  rat z := Class.finsetInf _ fun i _ => by split; exacts [(m i).rat _ _, Class.top _]
  inW z := Class.finsetInf _ fun i _ => by split; exacts [(m i).inW .., Class.top _]

def strength (m : Mark P) : ℝ := 𝔼 t : c.Thresholds, (c.marking (fun _ => m) t).var

variable {c} {m : Fin c.J → Mark P} {t : c.Thresholds} {i : Fin c.J}

@[simp] theorem marking_ψ : (c.marking m t).ψ = c.profile := rfl

theorem eq_of_mem {x : ℝ} {j} (a : x ∈ c.interval i) (b : x ∈ c.interval j) : i = j := by
  by_contra n
  rcases lt_or_gt_of_ne n with l | l <;> linarith [c.apart l, c.ℓ_pos, a.1, a.2, b.1, b.2]

theorem mem_of_tooth (h : c.tooth i z ≠ 0) : Z.pos z ∈ c.interval i := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' c.interval i) h

theorem tooth_eq (h : Z.pos z ∈ c.interval i) : c.tooth i z = c.h i := indicator_of_mem (s := Z.pos ⁻¹' c.interval i) h _

theorem exists_of_profile (h : c.profile z ≠ 0) : ∃ i, Z.pos z ∈ c.interval i := by
  rw [profile, Finset.sum_apply] at h
  obtain ⟨i, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, mem_of_tooth k⟩

theorem profile_eq (h : Z.pos z ∈ c.interval i) : c.profile z = c.h i := by
  rw [profile, Finset.sum_apply, Finset.sum_eq_single i (fun j _ n => not_not.1 fun k => n (eq_of_mem (mem_of_tooth k) h)) (by simp), tooth_eq h]

theorem profile_ne (h : Z.pos z ∈ c.interval i) : c.profile z ≠ 0 := profile_eq h ▸ (c.h_pos i).ne'

theorem indicator_profile : (Z.pos ⁻¹' c.interval i).indicator c.profile = c.tooth i := indicator_congr fun _ => profile_eq

theorem isOpen_interval : IsOpen (Z.pos ⁻¹' c.interval i) := isOpen_Ioo.preimage (by fun_prop)

theorem marking_N (h : Z.pos z ∈ c.interval i) : (c.marking m t).N z = (m i).y z (threshold c.b (t i)) := by
  dsimp only [marking]
  refine le_antisymm ((Finset.inf_le (Finset.mem_univ i)).trans (by simp only [h, ↓reduceIte, le_rfl])) (Finset.le_inf fun j _ => ?_)
  split_ifs with k
  · rw [eq_of_mem h k]
  · exact le_top

@[simp] theorem free_apply (z : Z) (s) : (c.free : Mark P).y z (threshold c.b s) = ⊤ := by
  have b := c.b_pos
  have l : ((s : ℕ) : ℝ) + 1 ≤ 2 * c.b ^ 9 := by exact_mod_cast s.2
  have : threshold c.b s ≤ c.b := by
    rw [threshold, toleranceBound, sub_le_iff_le_add, mul_inv_le_iff₀ (by positivity)]; linarith
  simp [free, Mark.const, Flag.const_apply, this]

theorem exists_of_marked (h : (c.marking m t).Marked z) : ∃ i, Z.pos z ∈ c.interval i ∧ m i ≠ c.free :=
  (exists_of_profile h.1).imp fun i k => ⟨k, fun e => h.2 (by rw [marking_N k, e, free_apply])⟩

namespace Bounded
variable (h : c.Bounded Q)
include h

theorem large : 6 ≤ Q := by
  have b : (2 : ℝ) ≤ c.b := by exact_mod_cast c.two_le
  linarith [h.b]

theorem pos : 0 < Q := by linarith [h.large]

theorem one_le_log : 1 ≤ log Q := by
  rw [le_log_iff_exp_le h.pos]; linarith [h.large, exp_one_lt_d9]

theorem mono {Q' : ℝ} (l : Q ≤ Q') : c.Bounded Q' :=
  have k := inv_anti₀ h.pos l
  ⟨h.b.trans l, h.J.trans l, k.trans h.ℓ, fun i => Icc_subset_Icc k l (h.h i), fun i => (h.ξ i).trans l⟩

theorem pow {n : ℕ} (p : n ≠ 0) : c.Bounded (Q ^ n) := h.mono (le_self_pow₀ (by linarith [h.large]) p)

theorem abs_le (i) : |c.ξ i| ≤ log Q := (le_log_iff_exp_le h.pos).2 (h.ξ i)

theorem abs_pos_le (p : c.profile z ≠ 0) : |Z.pos z| ≤ 2 * log Q := by
  obtain ⟨i, a, b⟩ := exists_of_profile p
  have := _root_.abs_le.1 (h.abs_le i)
  rw [_root_.abs_le]; constructor <;> linarith [h.one_le_log, c.ℓ_le_half, this.1, this.2]

theorem free (o : IsOpenProfile β) (high : ∀ z, β z ≠ 0 → 2 * log Q < Z.pos z) (l : 2 * c.b + mass β < w) : (c.marking m t).Free w β :=
  ⟨o, fun {z} k => not_not.1 fun n => (high z n).not_ge ((le_abs_self _).trans (h.abs_pos_le k.1)), by rwa [marking_ψ, mass_profile]⟩

theorem combed_on {h' ξ η H : ℝ} (s : Finset (Fin c.J)) (f : ∀ i, m i ≠ c.free → i ∈ s) (l : β ≤ strip h' ξ c.ℓ) (p : 0 ≤ h') (thin : h' * s.card ≤ η)
    (v : ∀ u, variation β u ≤ Q * dist u 1) (k : ∀ i, c.h i ≤ H) (q : H ∈ Icc 0 Q) : (c.marking m t).SeparatedStripHypotheses β ξ η Q H := by
  refine ⟨⟨Fin c.J, s, c.ξ, c.h, c.ℓ, h', le_trans (by simpa using s.card_le_univ) h.J, ⟨h.ℓ, c.ℓ_le_half⟩, fun i _ => ⟨⟨c.h_pos i, k i⟩, h.ξ i⟩,
    fun i _ j _ n => ?_, fun i _ z => profile_eq, fun z k => (exists_of_marked k).imp fun i a => ⟨f i a.2, a.1⟩, l, le_trans ?_ thin⟩, q, v⟩
  · rcases lt_or_gt_of_ne n with l | l <;> linarith [c.apart l, le_abs_self (c.ξ i - c.ξ j), neg_le_abs (c.ξ i - c.ξ j)]
  · gcongr; exact mul_le_of_le_one_right (by simp) (by linarith [c.ℓ_le_half])

theorem combed {h' ξ η H : ℝ} (l : β ≤ strip h' ξ c.ℓ) (p : 0 ≤ h') (thin : h' * c.J ≤ η) (v : ∀ u, variation β u ≤ Q * dist u 1) (k : ∀ i, c.h i ≤ H)
    (q : H ∈ Icc 0 Q) : (c.marking m t).SeparatedStripHypotheses β ξ η Q H := h.combed_on .univ (by simp) l p (by simpa) v k q

theorem bounds (l : (w : ℝ) ∈ Icc 2 Q) (i) : Bounds Q w (c.h i) (c.ξ i) c.ℓ :=
  ⟨⟨by linarith [c.mass_le_one i, l.1], l.2⟩, h.h i, ⟨h.ℓ, c.ℓ_le_half⟩, h.ξ i⟩

omit h in
theorem _root_.FiniteCoverTheory.Isolation.Comb.poly_eq (l : 2 * c.b + 2 ≤ w) :
    (c.marking m t).poly w = Finset.univ.inf fun i => cellwise (P.K w) (c.tooth i) ((m i).y · (threshold c.b (t i))) := by
  have f := P.fibred (w := w) c.isOpenProfile (by rw [mass_profile]; exact_mod_cast (by omega : 2 * c.b < w))
  refine (f.cellwise_eq_inf (c.marking m t).stepwise (c.marking m t).inW (s := .univ) (U := fun i => Z.pos ⁻¹' c.interval i)
    ⟨fun _ => isOpen_interval, fun i _ j _ n => disjoint_left.2 fun _ a b => n (eq_of_mem a b),
      .of_forall fun z k => by simpa using exists_of_profile k⟩).trans (Finset.inf_congr rfl fun i _ => ?_)
  rw [indicator_profile]
  exact (c.fibred_tooth P i (by omega)).cellwise_congr (c.marking m t).stepwise (c.marking m t).inW ((m i).stepwise.comp (· _)) (fun _ => (m i).inW ..)
    (.of_forall fun z k => marking_N (mem_of_tooth k))

theorem nearBdl {C : ℕ} (k : ∀ i, (m i).IsStepwiseBoundedMark C (Q ^ 11)) (l : (w : ℝ) ∈ Icc (2 * c.b + 2 : ℝ) Q) :
    NearBoundedHeightSubbundle (Q ^ (11 * C + 1)) (Q⁻¹ ^ 10) ((c.marking m t).poly w) := by
  have p := h.pos
  have j : ((Finset.univ : Finset (Fin c.J)).card : ℝ) ≤ Q := by simpa using h.J
  rw [poly_eq (by exact_mod_cast l.1)]
  refine (NearBoundedHeightSubbundle.finsetInf fun i _ => (k i).step ((h.pow (n := 11) (by simp)).bounds
    ⟨by linarith [l.1, c.b_pos], l.2.trans (le_self_pow₀ (by linarith [h.large]) (by simp))⟩ i) _).mono ?_ ?_
  · rw [pow_succ' Q (11 * C), pow_mul]; gcongr
  · calc _ ≤ Q * (Q ^ 11)⁻¹ := by gcongr
      _ = _ := by field_simp

end Bounded

theorem le_expect_integral (m : Mark P) {x : L.SubspaceFlag} (e : x.mean = 0) {κ : ℝ} (l : ∀ z, c.profile z ≠ 0 → κ ≤ pair x (bar c.b (m.y z))) :
    κ ≤ 𝔼 t : c.Thresholds, ∫ z, c.profile z * x.meanOn ((c.marking (fun _ => m) t).N z) := by
  have b := c.b_pos
  have i := (c.isOpenProfile (Z := Z)).profile.integrable
  have j (t) := ((c.marking (fun _ => m) t).stepwise.comp x.meanOn).integrable i
  rw [Finset.expect_eq_sum_div_card, ← integral_finsetSum _ fun t _ => j t, ← integral_div]
  refine le_trans (b := ∫ z : Z, c.profile z * (κ / (2 * c.b))) ?_
    (integral_mono (i.mul_const _) ((integrable_finsetSum _ fun t _ => j t).div_const _) fun z => ?_)
  · rw [integral_mul_const, ← mass, mass_profile]; apply le_of_eq; field_simp
  · dsimp only
    rw [← Finset.expect_eq_sum_div_card, ← Finset.mul_expect]
    by_cases p : c.profile z = 0; · simp [p]
    obtain ⟨i, k⟩ := exists_of_profile p
    refine mul_le_mul_of_nonneg_left ?_ (c.isOpenProfile.nonneg z)
    simp only [marking_N k]
    refine le_of_le_of_eq ?_ ((Entropy.Lens.apply (A := fun _ : Fin c.J => Fin (2 * c.b ^ 9)) i).uniform fun s => x.meanOn (m.y z (threshold c.b s))).symm
    rw [div_le_iff₀' (by positivity)]
    simpa [pair_bar, e] using l z p

theorem strength_nonneg (m : Mark P) : 0 ≤ c.strength m := Finset.expect_nonneg fun _ _ => Marking.var_nonneg _

theorem expect_sqrt_le (m : Mark P) : 𝔼 t : c.Thresholds, √(c.marking (fun _ => m) t).var ≤ √(c.strength m) := le_sqrt_of_sq_le <| by
  simpa [sq_sqrt (Marking.var_nonneg _), strength] using
    Finset.expect_mul_sq_le_sq_mul_sq .univ (fun t : c.Thresholds => √(c.marking (fun _ => m) t).var) fun _ => 1

@[simp] theorem strength_free : c.strength (c.free : Mark P) = 0 :=
  Finset.expect_eq_zero fun _ _ => Marking.var_eq_zero _ fun _ k => (exists_of_marked k).elim fun _ n => n.2 rfl

theorem le_sqrt_strength (m : Mark P) {x : L.SubspaceFlag} (k : x.In P.ConstW) (e : x.mean = 0) {κ : ℝ}
    (l : ∀ z, c.profile z ≠ 0 → κ ≤ pair x (bar c.b (m.y z))) : κ ≤ √(c.strength m) * ‖x‖ := by
  refine (le_expect_integral m e l).trans ((Finset.expect_le_expect fun t _ => (c.marking (fun _ => m) t).le_sqrt_var k e).trans ?_)
  rw [← Finset.expect_mul]; exact mul_le_mul_of_nonneg_right (expect_sqrt_le m) (by simp)

variable (c)

def lean (w : ℕ) (M : Marking P) (i : Fin c.J) (m : Mark P) : ℝ :=
  pair (M.on w (c.tooth i)) (bar c.b (cellFlag (P.K w) (c.tooth i) m.y)) - M.mean * (bar c.b (cellFlag (P.K w) (c.tooth i) m.y)).mean

def interpolatedMark (e : Equiv.Perm (Fin c.J)) (m m' : Mark P) (i j : Fin c.J) : Mark P := if j = i then c.free else if e j < e i then m else m'

@[simp] theorem interpolatedMark_self (e) (m m' : Mark P) : c.interpolatedMark e m m' i i = c.free := by simp [interpolatedMark]

theorem free_tooth (e : m i = c.free) (l : 2 * c.b + 2 ≤ w) : (c.marking m t).Free w (c.tooth i) := by
  refine ⟨c.isOpenProfile_tooth i, fun {z} k => not_not.1 fun n => k.2 (by rw [marking_N (mem_of_tooth n), e, free_apply]), ?_⟩
  have : 2 * (c.b : ℝ) + 2 ≤ w := by exact_mod_cast l
  rw [marking_ψ, mass_profile, mass_tooth]; linarith [c.mass_le_one i]

theorem expect_update (e : m i = c.free) (l : 2 * c.b + 2 ≤ w) (x : Mark P) :
    |(𝔼 s, (c.marking (Function.update m i x) (Function.update t i s)).var) - (c.marking m t).var -
      c.h i * c.ℓ / c.b * c.lean w (c.marking m t) i x| ≤ (c.h i * c.ℓ) ^ 2 := by
  have f := c.free_tooth (t := t) e l
  have F := c.fibred_tooth P i (w := w) (by omega)
  have b := c.b_pos
  set M := c.marking m t
  set y := cellFlag (P.K w) (c.tooth i) x.y
  have key (s) : |(c.marking (Function.update m i x) (Function.update t i s)).var - M.var -
      2 * (c.h i * c.ℓ) * ((M.on w (c.tooth i)).meanOn (y (threshold c.b s)) - M.mean * rk (y (threshold c.b s)))| ≤ (c.h i * c.ℓ) ^ 2 := by
    set M' := c.marking (Function.update m i x) (Function.update t i s)
    have E : (Z.pos ⁻¹' c.interval i).indicator M.ψ = c.tooth i := indicator_profile
    have k := Marking.var_update (M := M) (M' := M') (w := w) (isOpen_interval (i := i)) rfl (E ▸ f) fun z n p => by
      obtain ⟨j, k⟩ := exists_of_profile p
      have : j ≠ i := fun e => n (e ▸ k)
      simp [M, M', marking_N k, this]
    rw [E, mass_tooth] at k
    rwa [F.cellFlag_apply x.cellIn, F.cellwise_congr (x.stepwise.comp (· _)) (fun _ => x.inW ..) M'.stepwise M'.inW
      (.of_forall fun z k => by simp [M', marking_N (mem_of_tooth k)])]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ => key s))
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const, lean, pair_bar, mean_bar, f.mean_on (c.mass_tooth_pos i),
    F.rk_jets_top (c.mass_tooth_pos i), y]
  field_simp; ring

theorem strength_sub_le (e : Equiv.Perm (Fin c.J)) (m m' : Mark P) (l : 2 * c.b + 2 ≤ w) {κ : ℝ}
    (h : ∀ i t, c.lean w (c.marking (c.interpolatedMark e m m' i) t) i m - c.lean w (c.marking (c.interpolatedMark e m m' i) t) i m' ≤ κ) :
    c.strength m - c.strength m' ≤ 2 * κ + 8 * c.b ^ 2 * toleranceBound c.b := by
  have b := c.b_pos
  let S (r : ℕ) : ℝ := 𝔼 t : c.Thresholds, (c.marking (fun j => if e j < r then m else m') t).var
  have step (i) : S (e i + 1) - S (e i) ≤ c.h i * c.ℓ * (κ / c.b + 4 * c.b * toleranceBound c.b) := by
    have a : (fun j => if (e j : ℕ) < e i + 1 then m else m') = Function.update (c.interpolatedMark e m m' i) i m := by
      ext1 j; by_cases n : j = i; · simp [n]
      have : (e j : ℕ) ≠ e i := by simpa [Fin.val_inj]
      simp only [Function.update_of_ne n, interpolatedMark, n, ↓reduceIte, Fin.lt_def]; grind
    have a' : (fun j => if (e j : ℕ) < e i then m else m') = Function.update (c.interpolatedMark e m m' i) i m' := by
      ext1 j; by_cases n : j = i <;> simp [n, interpolatedMark]
    have u (f : c.Thresholds → ℝ) : 𝔼 t, f t = 𝔼 t, 𝔼 s, f (Function.update t i s) :=
      (Entropy.Lens.apply (A := fun _ : Fin c.J => Fin (2 * c.b ^ 9)) i).expect_eq f
    simp only [S, a, a']
    rw [u fun t => (c.marking (Function.update _ i m) t).var, u fun t => (c.marking (Function.update _ i m') t).var, ← Finset.expect_sub_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun t _ => ?_
    have k (x) := abs_le.1 (c.expect_update (t := t) (c.interpolatedMark_self (i := i) e m m') l x)
    have p := mul_pos (c.h_pos i) c.ℓ_pos
    have q := mul_le_mul_of_nonneg_left (h i t) (div_pos p b).le
    have r := mul_le_mul_of_nonneg_left (c.mass_le i) p.le
    linear_combination (k m).2 + (k m').1 + q + 2 * r
  have := Finset.sum_le_sum (s := .univ) fun i _ => step i
  rw [← Finset.sum_mul, c.total, Equiv.sum_comp e fun r : Fin c.J => S (r + 1) - S r, ← Finset.sum_range fun r => S (r + 1) - S r, Finset.sum_range_sub] at this
  refine le_trans (by simp [S, strength]) (this.trans (le_of_eq ?_))
  field_simp; ring

end Comb
end FiniteCoverTheory.Isolation

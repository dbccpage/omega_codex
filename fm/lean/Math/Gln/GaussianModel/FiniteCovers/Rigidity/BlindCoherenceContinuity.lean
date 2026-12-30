import Gln.GaussianModel.FiniteCovers.Rigidity.Coherence

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {Z : Flow} {ι : Type} (W : Loads Z ι)

@[simps] def only (P : ι → Prop) [DecidablePred P] : Loads Z ι :=
  { W with index := W.index.filter P
           leStrengthBoundPrice ζ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => W.nonneg ..).trans (W.leStrengthBoundPrice ζ) }

variable {L : Lin} [World L] {ℓ N n k : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Leads R) {x y y' : L.SubspaceFlag} {g : State ℓ → UnitAddCircle}

variable (R N n k) in
structure Ignores (y : L.SubspaceFlag) : Prop where
  lies : LiesOn R (Set.range (digit 1 k))ᶜ y
  turn {h} : Plain h → R.gate (turn N n k h) • y = y

variable [Sheaves L] [Places L]

omit [Fact ℓ.Prime] in
theorem LiesOn.response_eq_zero_of_disjoint {S S'} (h : LiesOn R S x) (k : LiesOn R S' y) (d : Disjoint S S') (m : x.mean = 0) (v a) : response v a x y = 0 := by
  simpa [m] using rampPairing_add_disjoint_right v a (z := (0 : ℝ) • x) h (h.smul 0) (k.compl d.symm)

variable [NeZero N]

theorem Ignores.abs_response_mark_le (h : Ignores N n k R y) (p : Plain g) (v a) : |response v a (mark c N n k g) y| ≤ slack c n * ‖y‖ := by
  have e : response v a (R.gate (Rigid.turn N n k g) • mark c N n k fun _ => 0) y = 0 := by
    rw [← h.turn p, rampPairing_aut]
    exact (liesOn_mark c (fun _ _ _ => rfl) Set.mem_range_self).response_eq_zero_of_disjoint h.lies disjoint_compl_right (mean_mark ..) v a
  have l := abs_rampPairing_sub_left v a (R.gate (Rigid.turn N n k g) • mark c N n k fun _ => 0) (mark c N n k g) y
  rw [e, zero_sub, abs_neg] at l
  exact l.trans (mul_le_mul_of_nonneg_right ((rampDist_le_l2Dist ..).trans (by simpa using d2_turn c (.const 0) p)) (Flag.norm_nonneg _))

variable {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) (M : Frame Z) (μ : ι → ℕ) {δ δ' : ι → Z → Controls ℓ → UnitAddCircle}

theorem Frame.liesOn_mixed (h : IsShift δ) {K S} (d : ∀ i ζ, DependsOn (δ i ζ) K) (a : ↑(digits M.D (-n) n) ⊆ S)
    (b : ∀ i ∈ W.index, ∀ e, digit 1 (μ i) e ∈ S) (k : ∀ j ∈ K, .inr j ∈ S) (t z) : LiesOn R S (T.mixed W (M.marks c μ N n δ) t z) :=
  T.on_mixed W (M.bddFlags_marks c μ h) t z fun i m ζ => M.liesOn_marks c μ (d i ζ) a (b i m) k

theorem Frame.ignores (h : IsShift δ) (t z) : Ignores N n k R (T.mixed (only W (μ · ≠ k)) (M.marks c μ N n δ) t z) := by
  refine ⟨M.liesOn_mixed _ c T μ h (fun _ _ => dependsOn_univ _) (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp)
    (by simp +contextual [eq_comm]) (by simp) t z, fun p => ?_⟩
  rw [← T.mixed_aut _ (M.bddFlags_marks c μ h)]
  exact T.mixed_congr _ t z fun i m => .of_forall fun _ _ => by simp [marks, gate_turn_smul_mark c (M.plain h ..) p, (Finset.mem_filter.1 m).2]

structure Separate (κ : Z → ℝ) : Prop where
  injective : Injective μ
  κ_eq (i) : W.κ i = κ
  confined : Confined κ
  nonneg (ζ) : 0 ≤ κ ζ
  load : ∫ ζ, κ ζ = 1

def gap (m m' : ι → Z → L.SubspaceFlag) (ζ : Z) : ℝ := ∑ i ∈ W.index, d2 (m i ζ) (m' i ζ)

variable {W μ} {κ f : Z → ℝ} {m m' : ι → Z → L.SubspaceFlag}

theorem Separate.only (s : Separate W μ κ) (P : ι → Prop) [DecidablePred P] : Separate (only W P) μ κ := { s with }

theorem Separate.weigh_le (s : Separate W μ κ) (h : ∀ i, BddFlags (m i)) (h' : ∀ i, BddFlags (m' i)) (b : BddReal f)
    (l : ∀ ζ, κ ζ ≠ 0 → gap W m m' ζ ≤ f ζ) (z) : (T.weigh W z fun i ζ => d2 (m i ζ) (m' i ζ)) ≤ T.total (fun ζ => κ ζ * f ζ) z := by
  have k i (_ : i ∈ W.index) := T.integrable_total (s.confined.mul ((h i).d2 (h' i))) z
  simp only [Frobenius.weigh, Frobenius.total, s.κ_eq]; rw [← integral_finsetSum _ k]
  refine integral_mono (integrable_finsetSum _ k) (T.integrable_total (s.confined.mul b) z) fun ω => ?_
  by_cases e : κ (T.θ ω * z⁻¹) = 0
  · simp [e]
  · exact (Finset.mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (l _ e) (s.nonneg _))

theorem Separate.d2_only (s : Separate W μ κ) (h : ∀ i, BddFlags (m i)) (l : ∀ i ζ, ‖m i ζ‖ ≤ 1) {i} (k : i ∈ W.index) (t z) :
    d2 (T.mixed W m t z) (T.mixed (Rigid.only W (μ · ≠ μ i)) m t z) ≤ T.total κ z := by
  classical
  refine (T.d2_mixed_loads W h t z (Rigid.only W (μ · ≠ μ i)) (Finset.filter_subset ..) rfl).trans ?_
  rw [Finset.sum_eq_single_of_mem i k fun j m n => by simp [m, s.injective.ne n]]
  refine T.total_mono (by simpa using (W.confined i).abs.mul (h i).norm) s.confined (fun ζ => ?_) z
  simpa [s.κ_eq, abs_of_nonneg (s.nonneg _)] using mul_le_of_le_one_right (s.nonneg _) (l i ζ)

theorem respond_le_add {m m' : Z → L.SubspaceFlag} (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ) (h : BddFlags m) (h' : BddFlags m') (b : BddReal f)
    (l : ∀ ζ, κ ζ ≠ 0 → ∀ v a, response v a (m ζ) y ≤ response v a (m' ζ) y' + f ζ) (t z) :
    T.respond κ m t z y ≤ T.respond κ m' t z y' + T.total (fun ζ => κ ζ * f ζ) z := by
  rw [Frobenius.respond, Frobenius.respond, Frobenius.total, ← integral_add (T.integrable_respond k h' z y') (T.integrable_total (k.mul b) z)]
  refine integral_mono (T.integrable_respond k h z y) ((T.integrable_respond k h' z y').add (T.integrable_total (k.mul b) z)) fun ω => ?_
  by_cases e : κ (T.θ ω * z⁻¹) = 0
  · simp [e]
  · exact (mul_le_mul_of_nonneg_left (l _ e ..) (p _)).trans_eq (mul_add ..)

theorem total_affine (k : Confined κ) (h : BddReal f) (a b : ℝ) (z) :
    T.total (fun ζ => κ ζ * (f ζ * a + b)) z = T.total (fun ζ => κ ζ * f ζ) z * a + T.total κ z * b := by
  simp only [mul_add, ← mul_assoc]; rw [T.total_add ((k.mul h).mul (.const a)) (k.mul (.const b)), T.total_mul_const, T.total_mul_const]

theorem norm_only_le (P : ι → Prop) [DecidablePred P] (h : ∀ i, BddFlags (m i)) (l : ∀ i ζ, ‖m i ζ‖ ≤ 1) (t z) :
    ‖T.mixed (only W P) m t z‖ ≤ T.burden W z := (norm_le_burden _ T h l t z).trans
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun i _ _ => T.total_nonneg (W.nonneg i) z)

namespace Separate
variable (s : Separate W μ κ)
include s

theorem norm_sq_le (h : IsShift δ) (h' : IsShift δ') (b : BddReal f) (l : ∀ ζ, κ ζ ≠ 0 → gap W (M.marks c μ N n δ) (M.marks c μ N n δ') ζ ≤ f ζ) (t z) :
    ‖T.mixed W (M.marks c μ N n δ) t z‖ ^ 2 ≤
      ‖T.mixed W (M.marks c μ N n δ') t z‖ ^ 2 + 2 * (T.total (fun ζ => κ ζ * f ζ) z * T.total κ z) + 4 * T.burden W z ^ 2 * slack c n := by
  have k := M.bddFlags_marks (N := N) (n := n) c μ h
  have k' := M.bddFlags_marks (N := N) (n := n) c μ h'
  have r := (T.isAverage W k t z).le_rise (T.isAverage W k' t z)
  have u := Finset.sum_le_sum (s := W.index) fun i m => (respond_le_add (y := T.mixed W (M.marks c μ N n δ) t z) (y' := T.mixed W (M.marks c μ N n δ) t z)
    T (W.confined i) (W.nonneg i) (k i) (k' i) ((((k i).d2 (k' i)).mul (.const (T.total κ z))).add (.const (2 * (slack c n * T.burden W z))))
    (fun ζ e v a => by
      have o := M.ignores (N := N) (n := n) (k := μ i) W c T μ h t z
      have p : |response v a (M.marks c μ N n δ i ζ) _| ≤ _ := o.abs_response_mark_le c (M.plain h ..) v a
      have q : |response v a (M.marks c μ N n δ' i ζ) _| ≤ _ := o.abs_response_mark_le c (M.plain h' ..) v a
      have w := (response_four_point v a (M.marks c μ N n δ i ζ) (M.marks c μ N n δ' i ζ) _ _).trans
        (mul_le_mul (rampDist_le_l2Dist ..) (s.d2_only T k (M.norm_marks_le c μ) m t z) (d2_nonneg ..) (d2_nonneg ..))
      rw [abs_le] at p q w
      linarith [p.2, q.1, w.2, mul_le_mul_of_nonneg_left (norm_only_le (W := W) T (μ · ≠ μ i) k (M.norm_marks_le c μ) t z) (slack_nonneg c n)])
    t z).trans_eq (congrArg _ (total_affine T (W.confined i) ((k i).d2 (k' i)) ..))
  have w := mul_le_mul_of_nonneg_right (s.weigh_le T k k' b l z) (T.total_nonneg s.nonneg z)
  simp only [Frobenius.gain, Frobenius.weigh, Finset.sum_add_distrib, ← Finset.sum_mul] at r u w
  rw [← Frobenius.burden] at u
  linarith [sq_nonneg (d2 (T.mixed W (M.marks c μ N n δ) t z) (T.mixed W (M.marks c μ N n δ') t z))]

variable [SlidingFunctions.Values T]

variable (N) in
theorem eventually_le {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ δ δ' f, IsShift δ → IsShift δ' → BddReal f →
    (∀ ζ, κ ζ ≠ 0 → gap W (M.marks c μ N n δ) (M.marks c μ N n δ') ζ ≤ f ζ) →
      (∀ t z, ‖T.mixed W (M.marks c μ N n δ) t z‖ ^ 2 ≤
        ‖T.mixed W (M.marks c μ N n δ') t z‖ ^ 2 + 2 * (T.total (fun ζ => κ ζ * f ζ) z * T.total κ z) + ε) ∧
      T.remoteBandCoherence W (M.marks c μ N n δ) ≤ T.remoteBandCoherence W (M.marks c μ N n δ') + 2 * (∫ ζ, κ ζ * f ζ) + ε := by
  obtain ⟨B, -, l⟩ := exists_burden_le W T
  filter_upwards [((slack_arbitrarily_small c).const_mul (4 * B ^ 2)).eventually_le_const (u := ε) (by simpa)] with n e δ δ' f h h' b k
  have r t z := (s.norm_sq_le c T M h h' b k t z).trans (add_le_add le_rfl (le_trans
    (by have := slack_nonneg c n; have := T.burden_nonneg W z; gcongr; exact l z) e))
  exact ⟨r, by simpa [s.load] using le_of_tendsto_of_tendsto' (tendsto_remoteBandCoherence W T (M.constantMarks c μ h)) (((tendsto_remoteBandCoherence W T
    (M.constantMarks c μ h')).add (((T.total_remote (s.confined.mul b)).mul (T.total_remote s.confined)).const_mul 2)).add_const ε) (r 0)⟩

theorem coh_le (h : IsShift δ) (h' : IsShift δ') (b : BddReal f) (l : ∀ n ζ, κ ζ ≠ 0 → gap W (M.marks c μ N n δ) (M.marks c μ N n δ') ζ ≤ f ζ) :
    M.coh W T c μ N δ ≤ M.coh W T c μ N δ' + 2 * ∫ ζ, κ ζ * f ζ := le_of_forall_pos_le_add fun _ p =>
  le_of_tendsto_of_tendsto (M.tendsto_coh W T c μ h) (((M.tendsto_coh W T c μ h').add_const _).add_const _)
    ((s.eventually_le N c T M p).mono fun n k => (k _ _ _ h h' b (l n)).2)

end Separate
end FiniteCoverTheory.Rigid

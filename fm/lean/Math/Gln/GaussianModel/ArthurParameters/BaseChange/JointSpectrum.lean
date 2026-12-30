import Gln.GaussianModel.ArthurParameters.BaseChange.HilbertUnitaryRepresentations
import Gln.GaussianModel.ArthurParameters.Spectrum.Ultrapower
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open Filter Topology Spectrum
variable {V H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_peripheral_approx_eigenvalue [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [Nontrivial V] (T : V →L[ℂ] V) :
    ∃ z : ℂ, (∀ y ∈ spectrum ℂ T, ‖y‖ ≤ ‖z‖) ∧ ∀ ε > 0, ∃ x, ‖T x - z • x‖ < ε * ‖x‖ := by
  obtain ⟨z, mem, max⟩ := (spectrum.isCompact (𝕜 := ℂ) T).exists_isMaxOn (spectrum.nonempty T) continuous_norm.continuousOn
  refine ⟨z, max, fun ε pos => ?_⟩
  by_contra! low
  have : z ∈ closure (Metric.closedBall 0 ‖z‖)ᶜ := by simp [interior_closedBall']
  obtain ⟨y, out, near⟩ := Metric.mem_closure_iff.1 this (ε / 2) (by positivity)
  obtain ⟨u, e⟩ := spectrum.notMem_iff.1 fun m => out (mem_closedBall_zero_iff.2 (max m))
  rw [dist_eq_norm] at near
  have : ‖u⁻¹.1‖ ≤ (ε / 2)⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    have h : y • u⁻¹.1 x - T (u⁻¹.1 x) = x := by simpa [e, -Units.mul_inv] using congr($u.mul_inv x)
    have := (low (u⁻¹.1 x)).trans ((norm_sub_le_norm_sub_add_norm_sub _ (y • u⁻¹.1 x) _))
    rw [norm_sub_rev, h, ← sub_smul, norm_smul, norm_sub_rev] at this
    rw [le_inv_mul_iff₀ (by positivity)]
    nlinarith [norm_nonneg (u⁻¹.1 x)]
  exact mem (u.ofNearby (algebraMap _ _ z - T) (by
    rw [e, sub_sub_sub_cancel_right, ← map_sub, norm_algebraMap']
    exact near.trans_le (le_inv_of_le_inv₀ u⁻¹.norm_pos this))).isUnit

open UniformSpace in
theorem exists_approx [SeminormedAddCommGroup V] [NormedSpace ℂ V] {x : V} (ne : ‖x‖ ≠ 0) (T : V →L[ℂ] V) :
    ∃ z : ℂ, ∀ ε > 0, ∃ x, ‖T x - z • x‖ < ε * ‖x‖ := by
  have : Nontrivial (Completion V) := ⟨x, 0, fun e => ne (by simpa using congrArg norm e)⟩
  obtain ⟨S, e⟩ : ∃ S : Completion V →L[ℂ] Completion V, ∀ x : V, S x = T x := ⟨T.completion, by simp⟩
  obtain ⟨z, -, h⟩ := exists_peripheral_approx_eigenvalue S
  refine ⟨z, fun ε pos => ?_⟩
  have o : IsOpen {x | ‖S x - z • x‖ < ε * ‖x‖} := isOpen_lt (S.continuous.sub (continuous_const_smul z)).norm (continuous_const.mul continuous_norm)
  obtain ⟨x, h⟩ := (Completion.denseRange_coe (α := V)).exists_mem_open o (h ε pos)
  rw [Set.mem_ofPred_eq, e, ← Completion.coe_smul, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe] at h
  exact ⟨x, h⟩

variable {T : J → H →L[ℂ] H} {s t : Finset J} {z y : J → ℂ}

def Approx (T : J → H →L[ℂ] H) (s : Finset J) (z : J → ℂ) : Prop := ∀ ε > 0, ∃ x, x ≠ 0 ∧ ∀ j ∈ s, ‖T j x - z j • x‖ < ε * ‖x‖

theorem Approx.mono (h : Approx T s z) (le : t ⊆ s) : Approx T t z := fun ε p => (h ε p).imp fun _ h => ⟨h.1, fun j m => h.2 j (le m)⟩

theorem isClosed_approx : IsClosed {z | Approx T s z} := isClosed_iff_frequently.2 fun z h ε pos => by
  obtain ⟨y, h, near⟩ := (h.and_eventually (s.eventually_all.2 fun j _ => Metric.tendsto_nhds.1 ((continuous_apply j).tendsto z) _ (half_pos pos))).exists
  refine (h _ (half_pos pos)).imp fun x h => ⟨h.1, fun j m => (norm_sub_le_norm_sub_add_norm_sub _ (y j • x) _).trans_lt ?_⟩
  rw [← sub_smul, norm_smul, ← dist_eq_norm (y j)]
  nlinarith [h.2 j m, near j m, norm_nonneg x]

theorem Approx.norm_le (h : Approx T s z) {j} (m : j ∈ s) : ‖z j‖ ≤ ‖T j‖ := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨x, ne, h⟩ := h ε pos
  nlinarith [h j m, (T j).le_opNorm x, norm_le_insert (T j x) (z j • x), norm_smul (z j) x, norm_pos_iff.2 ne]

def Acts (φ : ℕ → H) (A : H →L[ℂ] H) (a : ℂ) : Prop := Tendsto (fun k => A (φ k) - a • φ k) atTop (𝓝 0)

theorem exists_acts {s : ℕ → Finset J} (h : ∀ k, Approx T (s k) z) : ∃ φ : ℕ → H, (∀ k, ‖φ k‖ = 1) ∧ ∀ j, (∀ᶠ k in atTop, j ∈ s k) → Acts φ (T j) (z j) := by
  choose x ne h using fun k : ℕ => h k (1 / (k + 1)) (by positivity)
  refine ⟨fun k => (‖x k‖⁻¹ : ℂ) • x k, fun k => norm_smul_inv_norm (𝕜 := ℂ) (ne k), fun j m =>
    squeeze_zero_norm' (m.mono fun k m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [map_smul, smul_comm (z j), ← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' (by simp [ne])]
  exact (h k j m).le

set_option maxHeartbeats 1000000 in
theorem Approx.extend [DecidableEq J] (h : Approx T s z) (comm : ∀ i j, Commute (T i) (T j)) (j) :
    ∃ y, Approx T (insert j s) y ∧ ∀ i ∈ s, y i = z i := by
  by_cases out : j ∈ s
  · exact ⟨z, by simpa [out], by simp⟩
  obtain ⟨φ, one, h⟩ := exists_acts fun _ => h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let lift (A : H →L[ℂ] H) : Net H U →L[ℂ] Net H U := LinearMap.mkContinuous
    ⟨⟨fun x => ⟨fun k => A (x.1 k), x.2.elim fun c h => ⟨_, fun k => A.le_opNorm_of_le (h k)⟩⟩, fun _ _ => Subtype.ext (funext fun _ => A.map_add _ _)⟩,
      fun c _ => Subtype.ext (funext fun _ => A.map_smul c _)⟩ ‖A‖
    fun x => le_of_tendsto_of_tendsto' (Net.tendsto _) (x.tendsto.const_mul _) fun _ => A.le_opNorm _
  let W : Submodule ℂ (Net H U) := ⨅ i ∈ s, (nullSubmodule ℂ _).comap (lift (T i - z i • 1)).toLinearMap
  have mem (x) : x ∈ W ↔ ∀ i ∈ s, ‖lift (T i - z i • 1) x‖ = 0 := by simp only [W, Submodule.mem_iInf]; rfl
  have stable (x) (m : x ∈ W) : lift (T j) x ∈ W := (mem _).2 fun i k => by
    rw [show lift (T i - z i • 1) (lift (T j) x) = lift (T j) (lift (T i - z i • 1) x) from
      Subtype.ext (funext fun k => congr($(((comm i j).sub_left ((Commute.one_left _).smul_left (z i))).eq) (x.1 k)))]
    exact le_antisymm (((lift _).le_opNorm _).trans (by rw [(mem _).1 m i k, mul_zero])) (norm_nonneg _)
  let x : Net H U := ⟨φ, 1, fun k => (one k).le⟩
  have : x ∈ W := (mem _).2 fun i m => (tendsto_nhds_unique (Net.tendsto _) ((h i (by simp [m])).norm.mono_left (Ultrafilter.of_le _))).trans norm_zero
  obtain ⟨c, h⟩ := exists_approx (V := W) (x := ⟨x, this⟩)
    ((tendsto_nhds_unique (x.tendsto.congr one) tendsto_const_nhds).trans_ne one_ne_zero) ((lift (T j)).restrict stable)
  refine ⟨Function.update z j c, fun ε pos => ?_, by grind⟩
  obtain ⟨⟨x, m⟩, lt : ‖lift (T j) x - c • x‖ < ε * ‖x‖⟩ := h ε pos
  have p := (norm_nonneg _).trans_lt lt
  obtain ⟨k, a, b⟩ := (((Net.tendsto _).eventually_lt (x.tendsto.const_mul ε) lt).and (s.eventually_all.2 fun i k =>
    (Net.tendsto _).eventually_lt (x.tendsto.const_mul ε) (((mem x).1 m i k).trans_lt p))).exists
  refine ⟨x.1 k, fun e => (norm_nonneg _).not_gt (a.trans_eq (by simp [e])), (Finset.forall_mem_insert ..).2 ⟨by rwa [Function.update_self], fun i m => ?_⟩⟩
  rw [Function.update_of_ne (by grind)]
  exact b i m

variable (T) in
theorem isCompact_joint : IsCompact (joint T) :=
  (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) ‖T j‖).of_isClosed_subset
    (by rw [joint, Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_approx)
    fun _ h j _ => mem_closedBall_zero_iff.2 (Approx.norm_le (h {j}) (Finset.mem_singleton_self j))

theorem exists_joint (comm : ∀ i j, Commute (T i) (T j)) (S : Set J) (h : ∀ s : Finset J, ↑s ⊆ S → Approx T s z) : ∃ y ∈ joint T, ∀ j ∈ S, y j = z j := by
  classical
  have step {s} (h : Approx T s z) (t) : ∃ y, Approx T (t ∪ s) y ∧ ∀ i ∈ s, y i = z i := by
    induction t using Finset.induction with
    | empty => exact ⟨z, by simpa, by simp⟩
    | insert j t _ ih =>
      obtain ⟨y, h, e⟩ := ih
      exact (h.extend comm j).imp fun x h => ⟨by simpa using h.1, by grind⟩
  choose y a e using fun t : Finset J => step (h (t.filter (· ∈ S)) (by grind)) t
  obtain ⟨x, -, c⟩ := (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) ‖T j‖).exists_mapClusterPt (f := atTop)
    (u := fun (t : Finset J) j => if j ∈ t then y t j else 0) (tendsto_principal.2 (.of_forall fun t j _ => by
      by_cases m : j ∈ t <;> simp [m, (a t).norm_le]))
  refine ⟨x, fun s => isClosed_approx.mem_of_mapClusterPt c ((eventually_ge_atTop s).mono fun t le ε pos => ?_), fun j m =>
    (isClosed_eq (continuous_apply j) continuous_const).mem_of_mapClusterPt c ((eventually_ge_atTop {j}).mono fun t le => by simp_all)⟩
  exact (a t ε pos).imp fun x h => ⟨h.1, fun j m => by simpa [le m] using h.2 j⟩

theorem mem_joint [Countable J] : z ∈ joint T ↔ ∃ φ : ℕ → H, (∀ k, ‖φ k‖ = 1) ∧ ∀ j, Acts φ (T j) (z j) := by
  refine ⟨fun h => ?_, fun ⟨φ, one, h⟩ s ε pos => ?_⟩
  · obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
    exact (exists_acts fun k => h (s k)).imp fun φ h => ⟨h.1, fun j => h.2 j ((t.eventually_ge_atTop {j}).mono (by simp))⟩
  obtain ⟨k, h⟩ := (s.eventually_all.2 fun j _ => Metric.tendsto_nhds.1 (h j) ε pos).exists
  exact ⟨φ k, fun e => by simpa [e] using one k, by simpa [one] using h⟩

namespace Acts
variable {φ : ℕ → H} {A B : H →L[ℂ] H} {a b : ℂ}

theorem one : Acts φ 1 1 := by simp [Acts]
theorem zero : Acts φ 0 0 := by simp [Acts]
theorem add (p : Acts φ A a) (q : Acts φ B b) : Acts φ (A + B) (a + b) := by simpa [Acts, add_smul, add_sub_add_comm] using Tendsto.add p q
theorem sub (p : Acts φ A a) (q : Acts φ B b) : Acts φ (A - B) (a - b) := by simpa [Acts, sub_smul, sub_sub_sub_comm] using Tendsto.sub p q
theorem smul (p : Acts φ A a) (c : ℂ) : Acts φ (c • A) (c * a) := by simpa [Acts, smul_sub, mul_smul] using Tendsto.const_smul p c

theorem mul (p : Acts φ A a) (q : Acts φ B b) : Acts φ (A * B) (a * b) := by
  simpa [Acts, smul_sub, smul_smul, mul_comm] using ((A.continuous.tendsto 0).comp q).add (Tendsto.const_smul p b)

theorem pow (p : Acts φ A a) (k : ℕ) : Acts φ (A ^ k) (a ^ k) := by induction k <;> simp only [pow_zero, one, pow_succ, mul, *]

theorem unique (p : Acts φ A a) (q : Acts φ A b) (one : ∀ k, ‖φ k‖ = 1) : a = b := by
  simpa [← sub_smul, norm_smul, one, sub_eq_zero] using (Tendsto.sub q p).norm

theorem inner (p : Acts φ A a) (one : ∀ k, ‖φ k‖ = 1) : Tendsto (fun k => inner ℂ (φ k) (A (φ k))) atTop (𝓝 a) :=
  tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm (fun k => by simpa [one, inner_sub_right, inner_smul_right] using norm_inner_le_norm (𝕜 := ℂ) (φ k) (A (φ k) - a • φ k))
    (tendsto_zero_iff_norm_tendsto_zero.1 p)

end Acts

theorem decay_of_joint [CompleteSpace H] [Countable J] (comm : ∀ i j, Commute (T i) (T j)) {A : H →L[ℂ] H} (c : ∀ j, Commute A (T j))
    (h : ∀ (φ : ℕ → H) (z : J → ℂ), (∀ k, ‖φ k‖ = 1) → (∀ j, Acts φ (T j) (z j)) → ∃ a, Acts φ A a ∧ ‖a‖ < 1) (d : ℕ) :
    Tendsto (fun m : ℕ => m ^ d * ‖A ^ m‖) atTop (𝓝 0) := by
  obtain _ | _ := subsingleton_or_nontrivial H
  · simp [ContinuousLinearMap.opNorm_subsingleton]
  obtain ⟨a, max, app⟩ := exists_peripheral_approx_eigenvalue A
  obtain ⟨z, m, e⟩ := exists_joint (T := Option.elim' A T) (z := fun _ => a) (by rintro (_ | i) (_ | j); exacts [.refl _, c j, (c i).symm, comm i j]) {none}
    fun s sub ε pos => (app ε pos).imp fun x h => ⟨by rintro rfl; simp at h, fun j m => by rwa [show j = none from sub m]⟩
  obtain ⟨φ, one, acts⟩ := mem_joint.1 m
  obtain ⟨b, p, lt⟩ := h φ _ one fun j => acts (some j)
  obtain rfl := (p.unique (acts none) one).trans (e _ rfl)
  obtain ⟨r, l, u⟩ := exists_between (α := NNReal) (a₁ := ‖b‖₊) (a₂ := 1) lt
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ (tendsto_pow_const_mul_const_pow_of_lt_one d r.2 u)
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const
    (spectrum.spectralRadius_lt_of_forall_lt A fun y m => lt_of_le_of_lt (max y m) l), eventually_gt_atTop 0] with m lt pos
  gcongr
  simpa using (Real.rpow_inv_le_iff_of_pos (norm_nonneg (A ^ m)) r.2 (Nat.cast_pos.2 pos)).1 (by simpa using lt.le)

end ArthurParameters.Change

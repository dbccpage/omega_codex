import Gln.GaussianModel.AllRanks.CuspForms.Operations
import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open Bounded (Grows IsBump IsKernel conv spread)
open scoped ComplexConjugate BoundedContinuousFunction Pointwise
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {f f' : GA n E → ℂ} {V : Set (GA n E)} {β : GA n E → ℝ}

namespace Decays
theorem add (d : Decays f) (e : Decays f') : Decays fun g => f g + f' g := fun k => by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (d k) (e k)
  exact ⟨A + B, fun g => by have := height_pos g; grw [norm_add_le, mul_add, a, b]⟩

theorem const_mul (d : Decays f) (z : ℂ) : Decays fun g => z * f g := fun k =>
  (d k).elim fun A a => ⟨‖z‖ * A, fun g => by grw [norm_mul, mul_left_comm, a]⟩

theorem conjugate (d : Decays f) : Decays fun g => conj (f g) := by simpa [Decays] using d

theorem comp (d : Decays f) {u : GA n E → GA n E} {B : ℝ} {m : ℕ} (l : ∀ g, height g ≤ B * height (u g) ^ m) : Decays fun g => f (u g) := fun k =>
  (d (m * k)).elim fun A a => ⟨|B| ^ k * A, fun g => by
    have := height_pos g
    have := height_pos (u g)
    grw [← a (u g), l g, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exacts [(height_pos g).le.trans (l g), le_abs_self B]⟩

theorem translate (d : Decays f) (h : GA n E) : Decays fun g => f (g * h) :=
  (height_compact (isCompact_singleton (x := h))).exists.elim fun B b => d.comp (B := B) (m := 1) fun g => by simpa using b g h rfl

protected theorem dual (d : Decays f) : Decays fun g => f (dual g) := (height_dual n E).elim fun _ b => d.comp fun g => b (dual g)
end Decays

theorem decays_iff (left : ∀ γ g, f (global γ * g) = f g) : Decays f ↔ ∀ s, Bounded.Grows s f := by
  refine ⟨fun d s C cpt => ?_, fun G k => ?_⟩
  · obtain ⟨B, b⟩ := height_siegel cpt
    obtain ⟨k, l⟩ := exists_nat_ge (-s)
    obtain ⟨A, a⟩ := d k
    refine ⟨B ^ k * A, fun t _ c m => ?_⟩
    have := Bounded.spread_nonneg (t := t)
    rw [← inv_mul_le_iff₀' (Real.exp_pos _), ← Real.exp_neg, ← neg_mul]
    have : 0 < B := pos_of_mul_pos_left ((Real.exp_pos _).trans_le (b t c m).1) (height_pos _).le
    grw [l, Real.exp_nat_mul, (b t c m).1, mul_pow, mul_assoc, a]
  · obtain ⟨C, cpt, red⟩ := reduction n E
    obtain ⟨B, b⟩ := height_siegel cpt
    obtain ⟨A, a⟩ := G (-(k * n)) C cpt
    refine ⟨B ^ k * A, fun g => ?_⟩
    obtain ⟨γ, t, anti, c, m, rfl⟩ := red g
    have p := (height_pos (torus E t * c)).le
    rw [mul_assoc, height_global_mul, left]
    refine (mul_le_mul (pow_le_pow_left₀ p (b t c m).2 k) (a t anti c m) (norm_nonneg _) (pow_nonneg (p.trans (b t c m).2) k)).trans_eq ?_
    rw [mul_pow, mul_mul_mul_comm, ← Real.exp_nat_mul, ← Real.exp_add]; simp [mul_assoc]

theorem exists_chain {X : Type} [MetricSpace X] [CompleteSpace X] {T : ℕ → X → X} (lip : ∀ k, LipschitzWith 1 (T k)) {x : X} {ε : ℝ}
    (near : ∀ k, dist x (T k x) ≤ ε / 2 / 2 ^ k) : ∃ U : ℕ → X, dist x (U 0) ≤ ε ∧ (∀ k, U k = T k (U (k + 1))) ∧
      ∀ s, IsClosed s → x ∈ s → (∀ k, Set.MapsTo (T k) s s) → ∀ k, U k ∈ s := by
  let u : ℕ → ℕ → X := Nat.rec (fun _ => x) fun _ u k => T k (u (k + 1))
  have step (m k) : dist (u m k) (u (m + 1) k) ≤ ε / 2 ^ k / 2 / 2 ^ m := by
    induction m generalizing k with
    | zero => exact (near k).trans_eq (by ring)
    | succ m h => exact ((lip k).dist_le_mul_of_le (h (k + 1))).trans_eq (by push_cast; ring)
  choose U lim using fun k => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (step · k))
  refine ⟨U, (dist_le_of_le_geometric_two_of_tendsto₀ (step · 0) (lim 0)).trans_eq (by simp),
    fun k => tendsto_nhds_unique ((lim k).comp (tendsto_add_atTop_nat 1)) (((lip k).continuous.tendsto _).comp (lim (k + 1))),
    fun s c o keep k => c.mem_of_tendsto (lim k) (.of_forall fun m => ?_)⟩
  induction m generalizing k with
  | zero => exact o
  | succ m h => exact keep k (h _)

theorem conv_eq_integral (β : GA n E → ℝ) (f) : conv β f = fun g => ∫ h, (β h : ℂ) * f (g * h) ∂.haar := rfl

theorem IsCusp.conv (c : IsCusp f) (k : IsKernel β) : IsCusp (conv β f) :=
  c.integral (k.1.integrable_of_hasCompactSupport k.2).ofReal measurable_id

theorem IsForm.conv (c : IsForm S α f) (b : IsBump V β) (l : V ⊆ unitsOff n (∅ : Finset (Place E))) : IsForm S α (conv β f) :=
  c.integral (b.continuous.integrable_of_hasCompactSupport b.compact).ofReal measurable_id <| .of_forall fun h ne =>
    mem_unitsOff.2 fun p _ => mem_unitsOff.1 (l (b.mem h (by simpa using ne))) p (by simp)

theorem exists_smoothing (b : IsBump V β) : ∃ T : (GA n E →ᵇ ℂ) → GA n E →ᵇ ℂ, LipschitzWith 1 T ∧ ∀ f, T f = conv β f := by
  have le (f : GA n E →ᵇ ℂ) (g) : ‖conv β f g‖ ≤ ‖f‖ := by
    simpa using b.norm_sub_le f.continuous.locallyIntegrable (z := 0) (g := g) (ε := ‖f‖) fun _ _ => by simpa using f.norm_coe_le_norm _
  refine ⟨fun f => .ofNormedAddCommGroup _ (b.continuous_conv f.continuous.locallyIntegrable) _ (le f),
    .mk_one fun f f' => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun g => ?_, fun _ => rfl⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (congrArg norm ((integral_sub (b.integrable f.continuous.locallyIntegrable g) (b.integrable f'.continuous.locallyIntegrable g)).symm.trans ?_)).trans_le (le _ g)
  simp only [← smul_sub]; rfl

theorem eventually_conv (k : IsKernel β) (f : GA n E →ᵇ ℂ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ h in 𝓝 1, ∀ g, ‖conv β f (g * h) - conv β f g‖ ≤ ε := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (1 : GA n E)
  have z {h x} (a : h ∈ C) (b : x ∉ C * tsupport β) : β (h⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport fun r => b ⟨h, a, _, r, by simp⟩
  have cont := k.1
  have := (continuousOn_integral_of_compact_support (μ := .haar) (f := fun h x => ‖β (h⁻¹ * x) - β x‖ * ‖f‖) (s := C) (c.mul k.2)
    (Continuous.continuousOn (by fun_prop)) fun h x a b => by simpa [z a b] using .inl (by simpa using z (mem_of_mem_nhds m) b)).continuousAt m
  filter_upwards [this.eventually_le_const (u := ε) (by simpa)] with h l g
  have k' := k.translate h⁻¹
  rw [Bounded.conv_mul, conv, conv, ← integral_sub (k'.integrable f.continuous.locallyIntegrable g) (k.integrable f.continuous.locallyIntegrable g)]
  refine (norm_integral_le_of_norm_le (((k'.1.integrable_of_hasCompactSupport k'.2).sub (k.1.integrable_of_hasCompactSupport k.2)).norm.mul_const ‖f‖)
    (.of_forall fun x => ?_)).trans l
  grw [← sub_smul, norm_smul, f.norm_coe_le_norm]; rfl

theorem IsCusp.exists_near (c : IsCusp f) (b : IsBump V β) (l : V ⊆ unitsOff n (∅ : Finset (Place E))) {ε : ℝ} (p : 0 < ε) :
    ∃ F, (IsCusp F ∧ Decays F ∧ ∀ S α, IsForm S α f → IsForm S α F) ∧ ∀ g, dist (Bounded.conv β f g) (F g) ≤ ε := by
  obtain ⟨f, rfl⟩ := c.exists_bounded
  obtain ⟨x, e⟩ := (c.conv b.1).exists_bounded
  choose κ bump lip using fun k : ℕ => Bounded.exists_lip (inter_mem (eventually_conv b.1 f (ε := ε / 2 / 2 ^ k) (by positivity))
    ((isOpen_unitsOff (S := ∅)).mem_nhds (one_mem _)))
  choose T contr t using fun k => exists_smoothing (bump k)
  obtain ⟨U, near, chain, closed⟩ := exists_chain contr (x := x) (ε := ε) fun k => (BoundedContinuousFunction.dist_le (by positivity)).2 fun g => by
    rw [dist_eq_norm', t]
    exact (bump k).norm_sub_le x.continuous.locallyIntegrable fun h m => e ▸ m.1 g
  have cusp : ∀ k, IsCusp (U k) := closed _ isClosed_cusps (show IsCusp x from e ▸ c.conv b.1) fun k F (d : IsCusp F) =>
    show IsCusp (T k F) from t k F ▸ d.conv (bump k).1
  refine ⟨U 0, ⟨cusp 0, (decays_iff (cusp 0).left).2 fun s => ?_, fun S α d => closed _ isClosed_forms (mem_forms.2 (e ▸ d.conv b l))
    (fun k F d => mem_forms.2 (t k F ▸ (mem_forms.1 d).conv (bump k) Set.inter_subset_right)) 0⟩,
    fun g => e ▸ (BoundedContinuousFunction.dist_coe_le_dist g).trans near⟩
  have easy (k s) (h : ∀ t : Fin n → ℝ, 0 ≤ s * spread t) : Grows s (U k) := fun _ _ =>
    ⟨‖U k‖, fun t _ _ _ => ((U k).norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (h t)))⟩
  obtain small | two := lt_or_ge n 2
  · exact easy 0 s fun t => by
      rw [(Bounded.spread_le le_rfl fun i j => by simp [show i = j by omega]).antisymm (Bounded.spread_nonneg (t := t)), mul_zero]
  obtain ⟨m, le⟩ : ∃ m : ℕ, 0 ≤ s + m * (n : ℝ)⁻¹ := (exists_nat_ge (-s * n)).imp fun m le =>
    neg_le_iff_add_nonneg'.1 ((le_mul_inv_iff₀ (by positivity)).2 le)
  suffices ∀ k, Grows s (U k) from this 0
  induction m generalizing s with
  | zero => exact fun k => easy k s fun _ => mul_nonneg (by simpa using le) Bounded.spread_nonneg
  | succ m h =>
    intro k
    have d := cusp (k + 1)
    rw [chain, t, ← add_sub_cancel_right s (n : ℝ)⁻¹]
    exact (h _ (by push_cast at le; linarith) _).conv two d.1 d.left ((isCuspidal_iff d.1 d.left).2 d.cuspidal) (bump k).1 (lip k)

theorem IsCusp.exists_tendsto (c : IsCusp f) : ∃ F : ℕ → GA n E → ℂ, (∀ j, IsCusp (F j) ∧ Decays (F j) ∧ ∀ S α, IsForm S α f → IsForm S α (F j)) ∧
    (∃ C, ∀ j g, ‖F j g‖ ≤ C) ∧ ∀ g, Tendsto (F · g) atTop (𝓝 (f g)) := by
  obtain ⟨V, basis⟩ := (𝓝 (1 : GA n E)).exists_antitone_basis
  obtain ⟨A, a⟩ := c.bounded
  choose β b using fun j => Bounded.exists_bump (inter_mem (basis.mem j) ((isOpen_unitsOff (S := ∅)).mem_nhds (one_mem _)))
  choose F good near using fun j => c.exists_near (b j) Set.inter_subset_right (Nat.one_div_pos_of_nat (n := j))
  refine ⟨F, good, ⟨A + 1, fun j g => (norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le (near j g))).trans (add_le_add ?_ ?_)⟩,
    fun g => .congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
      (squeeze_zero (fun _ => dist_nonneg) (near · g) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  · simpa using (b j).norm_sub_le c.1.locallyIntegrable (z := 0) (g := g) (ε := A) fun _ _ => by simpa using a _
  · exact div_le_one_of_le₀ (by simp) (by positivity)
  · filter_upwards [basis.eventually_subset (mem_map.1 ((c.1.comp' (continuous_const_mul g)).tendsto' 1 (f g) (by simp) (Metric.closedBall_mem_nhds _ p)))] with j l
    exact mem_closedBall_iff_norm.2 ((b j).norm_sub_le c.1.locallyIntegrable fun _ m => mem_closedBall_iff_norm.1 (l m.1))

theorem IsForm.exists_decays_at (c : IsForm S α f) {g} (ne : f g ≠ 0) : ∃ f, IsForm S α f ∧ Decays f ∧ f g = 1 := by
  obtain ⟨F, good, -, lim⟩ := c.1.exists_tendsto
  obtain ⟨j, ne⟩ := ((lim g).eventually_ne ne).exists
  exact ⟨_, ((good j).2.2 S α c).const_mul (F j g)⁻¹, (good j).2.1.const_mul _, inv_mul_cancel₀ ne⟩

theorem IsForm.exists_decays (c : IsForm S α f) {g} (m : g ∈ unitsOff n S) (ne : f g ≠ 0) : ∃ f, IsForm S α f ∧ Decays f ∧ f 1 = 1 :=
  (c.translate m).exists_decays_at (by rwa [one_mul])

theorem IsForm.eventually_decays (c : IsForm S α f) (ne : f ≠ 0) : ∀ᶠ T in atTop, ∃ f, IsForm T α f ∧ Decays f ∧ f 1 = 1 := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  filter_upwards [eventually_unitsOff g, eventually_ge_atTop S] with T m l using (c.mono l).exists_decays m ne

end Grand.Cusp

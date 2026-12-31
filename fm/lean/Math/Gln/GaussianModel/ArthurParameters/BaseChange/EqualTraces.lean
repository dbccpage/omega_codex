import Gln.GaussianModel.ArthurParameters.BaseChange.TraceIdentity

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open Matrix (vecCons)
open scoped InnerProductSpace CompactlySupported Pointwise
variable {A A' R H ι : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_functional {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [T2Space Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {p q : Ω → H}
    (i : Integrable w μ) (k : HasCompactSupport w) (a : Continuous p) (b : Continuous q) : ∃ f : (H →L[ℂ] H) →ₗ[ℂ] ℂ, ∀ B, f B = ∫ x, w x * ⟪p x, B (q x)⟫_ℂ ∂μ :=
  ⟨⟨⟨fun B => ∫ x, w x * ⟪p x, B (q x)⟫_ℂ ∂μ, fun B D => by
    rw [← integral_add (integrable_mul i k (by fun_prop)) (integrable_mul i k (by fun_prop))]; simp [inner_add_right, mul_add]⟩,
    fun c B => by simp [inner_smul_right, mul_left_comm _ c, integral_const_mul]⟩, fun _ => rfl⟩

abbrev Operator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ

def HasTrace (T P : H →L[ℂ] H) (r : ℂ) : Prop :=
  ∃ (d : ℕ) (u v : Fin d → H), (∀ i, T (u i) = u i) ∧ (∀ i, T (v i) = v i) ∧ (∀ x, P x = ∑ i, ⟪v i, x⟫_ℂ • u i) ∧ ∑ i, ⟪v i, u i⟫_ℂ = r

variable [Group A] [TopologicalSpace A] [Group R] [TopologicalSpace R] [Group A'] [TopologicalSpace A'] {m : ℕ} (U : Ascent A A' R m) {Λ' : Subgroup A'}
  [MeasurableSpace (A' ⧸ Λ')] (σ : A' ⧸ Λ' → A' ⧸ Λ') (Flat : A → A' ⧸ Λ' → A' ⧸ Λ' → Prop)

variable (ι) in
structure Cutoff where
  height : A' ⧸ Λ' → ι → ℝ
  measurable : Measurable height
  level : ∀ k ∈ U.S'.K, ∀ x, height (k • x) = height x
  lipschitz (Z : Set A') : IsCompact Z → ∃ c, ∀ z ∈ Z, ∀ x, ‖height (z • x) - height x‖ ≤ c
  τ : (ι → ℝ) → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) τ
  compact : HasCompactSupport τ
  zero : τ 0 = 1
  mean (Z : Set A) (Y : Set R) : IsCompact Z → IsCompact Y → ∃ c : ℝ, ∀ N : ℕ, ∀ T ≥ c * (N + 1), ∀ h ∈ Z ^ N, ∀ (y : Fin (m + 1) → R) (x x'), (∀ k, y k ∈ Y ^ N) →
    σ x = x → Flat h x x' → τ (T⁻¹ • height (U.S'.inc y • x')) = τ (T⁻¹ • (m + 1 : ℝ)⁻¹ • ∑ k, height (U.j (U.S.inc (y k)) • x))

def Matched (a : A) (a' : A') : Prop := U.S.index a = U.S'.index a' ∧ U.S.real a = 1 ∧ U.S'.real a' = 1 ∧ ∃ M : Matching U.j U.θ σ U.S'.L (U.S.cell a) (U.S'.cell a'),
  (∀ c, U.S'.real (M.δ c) = Pi.mulSingle (Fin.last m) (U.S.real (M.h c))) ∧ ∀ c g, Flat (g * M.h c * g⁻¹) (U.j g • M.ω c) (U.j g • M.ω' c)

def Proper {Λ : Subgroup A} (f : A ⧸ Λ → ℝ) : Prop := ∀ r : ℝ, ∃ W, Narrow W ∧ ∀ (N : ℕ) x, f x ≤ r * (N + 1) → x ∈ W N

variable [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [IsTopologicalGroup A'] [T2Space A'] [MeasurableSpace A'] [BorelSpace A'] [LocallyCompactSpace A'] [SecondCountableTopology A'] [DiscreteTopology Λ']
  [BorelSpace (A' ⧸ Λ')] (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] (ψ : C_c(R, ℝ)) (k : ℕ)

local notation "ρ'" => Measure.pi fun _ => ρ

variable (m) in
theorem exists_reach : ∃ Y : Set R, IsCompact Y ∧ 1 ∈ Y ∧ ∀ N (z : Fin m → R), chain (power ρ ψ (k * (N + 1) + 1)) 1 z ≠ 0 →
    (∀ j, vecCons 1 z j ∈ Y ^ (N + 1)) ∧ ∀ r, power ρ ψ (k * (N + 1) + 1) (vecCons 1 z (.last m) * r) ≠ 0 → r ∈ Y ^ (N + 1) := by
  obtain ⟨Y, c, one, sym, sub⟩ : ∃ Y : Set R, IsCompact Y ∧ 1 ∈ Y ∧ Y⁻¹ = Y ∧ ∀ r, ψ r ≠ 0 → r ∈ Y :=
    ⟨_, (IsCompact.union ψ.2 (IsCompact.inv ψ.2)).insert 1, .inl rfl, by simp [Set.union_comm], fun _ ne => .inr (.inl (subset_closure ne))⟩
  have inv {n : ℕ} {r} (h : r ∈ Y ^ n) : r⁻¹ ∈ Y ^ n := by rwa [← Set.mem_inv, ← inv_pow, sym]
  refine ⟨Y ^ ((k + 2) * (m + 1)), isCompact_pow c _, Set.one_mem_pow one, fun N z ne => ?_⟩
  have mem := mem_of_chain (Set.one_mem_pow one) (fun _ ne => inv (power_mem ρ ψ sub ne)) ne
  simp only [inv_one, mul_one, ← pow_mul] at mem ⊢
  refine ⟨fun j => Set.pow_subset_pow_right one (by ring_nf; omega) (mem j), fun r ne => ?_⟩
  have := Set.mul_mem_mul (inv (mem (.last m))) (power_mem ρ ψ sub ne)
  rw [inv_mul_cancel_left, ← pow_add] at this
  exact Set.pow_subset_pow_right one (by ring_nf; omega) this

theorem Level.inner_compress {Λ : Subgroup A} [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure A _ μ] [(lift μ).IsMulRightInvariant] (S : Level A R) (B : Operator μ) (x y) :
    ⟪S.probe ρ μ ψ x, (proj (regular A μ) S.K * B * proj (regular A μ) S.K) ((S.smooth ρ (regular A μ) ψ ^ k) (S.probe ρ μ ψ y))⟫_ℂ =
      ⟪S.probe ρ μ ψ x, B ((S.smooth ρ (regular A μ) ψ ^ k) (S.probe ρ μ ψ y))⟫_ℂ := by
  have e (x : A ⧸ Λ) : proj (regular A μ) S.K (S.probe ρ μ ψ x) = S.probe ρ μ ψ x := ext_inner_right ℂ fun φ => by
    rw [inner_proj]
    exact (row_eq (B := proj (regular A μ) S.K) (by rw [S.conv_test_one, S.smooth_proj ρ]) x φ).symm
  simp only [mul_apply_eq_comp]
  rw [← inner_proj, e]
  cases k
  · rw [pow_zero, one_apply_eq_self, e]
  rw [pow_succ', ← mul_apply_eq_comp (proj _ _), ← mul_assoc, S.proj_smooth ρ]

theorem Level.inner_const {Λ : Subgroup A} [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure A _ μ] [(lift μ).IsMulRightInvariant] (S : Level A R) {r : ℕ} (le : r ≤ 1)
    (e : S.smooth ρ (regular A μ) ψ (Lp.const 2 μ (r : ℂ)) = Lp.const 2 μ (r : ℂ)) (x y) :
    ⟪S.probe ρ μ ψ x, (ℂ ∙ Lp.const 2 μ (r : ℂ)).starProjection (S.probe ρ μ ψ y)⟫_ℂ = r := by
  have := isOpenPosMeasure μ
  have a := coe_conv (S.test (lift μ) ρ 1 ψ) μ (Lp.const 2 μ (r : ℂ))
  rw [S.conv_test_one, e] at a
  have b (x) : r = ⟪S.probe ρ μ ψ x, Lp.const 2 μ (r : ℂ)⟫_ℂ := congrFun (Measure.eq_of_ae_eq ((Lp.coeFn_const ..).symm.trans a) continuous_const (by fun_prop)) x
  rw [Submodule.starProjection_singleton, inner_smul_right, ← inner_conj_symm, ← b, ← b]
  interval_cases r <;> simp [Lp.norm_const']

namespace Cutoff
variable {U σ Flat} (X : Cutoff ι U σ Flat) (O : Orbit U.j Λ') {c : ℝ}

def weight (c : ℝ) (N : ℕ) (z : Fin m → R) (x : A' ⧸ Λ') : ℝ := X.τ (((c * (N + 1))⁻¹ * (m + 1 : ℝ)⁻¹) • ∑ j, X.height (U.j (U.S.inc (vecCons 1 z j)) • x))

theorem measurable_weight (c N) : Measurable ↿(X.weight c N) := X.smooth.continuous.measurable.comp
  ((Finset.measurable_sum _ fun _ _ => X.measurable.comp (Continuous.measurable (by fun_prop))).const_smul (_ : ℝ))

theorem exists_low (pos : 0 < c) : ∃ r, ∀ N z x, X.weight c N z x * chain (power ρ ψ (k * (N + 1) + 1)) 1 z ≠ 0 → ‖X.height x‖ ≤ r * (N + 1) := by
  obtain ⟨Y, compact, -, reach⟩ := exists_reach m ρ ψ k
  obtain ⟨a, step⟩ := X.lipschitz _ (compact.image (U.continuous_j.comp U.S.continuous_inc))
  have far (x) (N : ℕ) : ∀ y ∈ Y ^ N, ‖X.height (U.j (U.S.inc y) • x) - X.height x‖ ≤ a * N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ']
      rintro _ ⟨y, p, z, q, rfl⟩
      simpa [mul_smul, mul_add, add_comm a] using norm_add_le_of_le (step _ ⟨y, p, rfl⟩ (U.j (U.S.inc z) • x)) (ih z q)
  obtain ⟨b, le⟩ := X.compact.isBounded.exists_norm_le
  refine ⟨b * c + a, fun N z x ne => ?_⟩
  have p := le _ (subset_tsupport X.τ (left_ne_zero_of_mul ne))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at p
  have := norm_sub_le_of_le p (norm_sum_le_of_le .univ fun j _ => far x _ _ ((reach N z (right_ne_zero_of_mul ne)).1 j))
  simp only [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, RCLike.norm_nsmul ℝ] at this
  simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_succ] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (by positivity)

theorem tendsto_inv (pos : 0 < c) : Tendsto (fun N : ℕ => (c * (N + 1))⁻¹) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c⁻¹

variable (μ : Measure (A' ⧸ Λ')) [IsProbabilityMeasure μ] [SMulInvariantMeasure A' _ μ] [(lift μ).IsMulRightInvariant] {J : Type} [Fintype J]

set_option maxHeartbeats 1600000 in
theorem count (O : J → Orbit U.j Λ') [∀ i, (lift (O i).μ).IsMulRightInvariant] (cont : Continuous σ) (onto : Function.Surjective U.θ) (spin : ∀ g x, σ (g • x) = U.θ g • σ x)
    (orbits : Set.BijOn (fun p : Σ i, A ⧸ (O i).Λ => (O p.1).emb p.2) .univ {x | σ x = x}) (proper' : Proper (‖X.height ·‖))
    (proper : ∀ i, Proper fun x => ‖X.height ((O i).emb x)‖) (d : Damps ρ ψ) {Z : Set A} (hZ : IsCompact Z) {B' : ℕ → Operator μ} {B : ∀ i, ℕ → Operator (O i).μ}
    {P' : Operator μ} {P : ∀ i, Operator (O i).μ} {r'} {r : J → ℂ}
    (span : ∀ N, (proj (regular A' μ) U.S'.K * B' N * proj (regular A' μ) U.S'.K, fun i => proj (regular A (O i).μ) U.S.K * B i N * proj (regular A (O i).μ) U.S.K) ∈
      Submodule.span ℂ {p | ∃ a ∈ Z ^ (N + 1), ∃ a', Matched U σ Flat a a' ∧ p = (coset (regular A' μ) U.S'.K a', fun i => coset (regular A (O i).μ) U.S.K a)})
    (rapid' : Rapid fun N => ‖B' N * U.S'.smooth ρ' (regular A' μ) (tensor _ ψ) ^ (k * (N + 1)) - P'‖)
    (rapid : ∀ i, Rapid fun N => ‖B i N * U.S.smooth ρ (regular A (O i).μ) ψ ^ (k * (N + 1)) - P i‖)
    (trace' : ∀ x y, ⟪U.S'.probe ρ' μ (tensor _ ψ) x, P' (U.S'.probe ρ' μ (tensor _ ψ) y)⟫_ℂ = r')
    (trace : ∀ i, HasTrace (U.S.smooth ρ (regular A (O i).μ) ψ) (P i) (r i)) : r' = ∑ i, r i := by
  obtain ⟨c, pos, mean⟩ : ∃ c > (0 : ℝ), ∀ N : ℕ, ∀ a ∈ Z ^ (N + 1), U.S.real a = 1 → ∀ h ∈ U.S.cell a, ∀ z x x', tensor _ (power ρ ψ (k * (N + 1) + 1)) (steps z (U.S.real h)) ≠ 0 →
      σ x = x → Flat h x x' → X.τ ((c * (N + 1))⁻¹ • X.height (U.up z • x')) = X.weight c N z x := by
    obtain ⟨Y, hY, one, reach⟩ := exists_reach m ρ ψ k
    obtain ⟨c, mean⟩ := X.mean _ Y ((hY.image U.S.continuous_inc).union (hZ.union U.S.isCompact)) hY
    refine ⟨5 * (|c| + 1), by positivity, fun N a ma e h mem z x x' ne fix flat => ?_⟩
    rw [tensor_steps] at ne
    obtain ⟨p, q⟩ := reach N z (left_ne_zero_of_mul ne)
    rw [weight, mul_smul]
    refine mean (N + 1 + (1 + (N + 1) + 1)) _ (by push_cast; nlinarith [le_abs_self c, abs_nonneg c, N.cast_nonneg (α := ℝ)]) h ?_ _ x x'
      (fun j => Set.pow_subset_pow_right one (by omega) (p j)) fix flat
    refine Set.mem_of_mem_of_subset (U.S.mem_product e mem (q _ (right_ne_zero_of_mul ne))) ?_
    rw [pow_add _ (N + 1), pow_succ _ (1 + _), pow_add _ 1, pow_one, Set.image_pow]
    gcongr
    exacts [Set.subset_union_left, fun _ m => .inr (.inr m), Set.singleton_subset_iff.2 (Set.pow_subset_pow_left (Set.subset_union_left.trans Set.subset_union_right) ma),
      fun _ m => .inr (.inr m)]
  obtain ⟨b, bound⟩ := X.compact.exists_bound_of_continuous X.smooth.continuous
  obtain ⟨s, low⟩ := X.exists_low ρ ψ k pos
  choose W narrow sub using fun i => proper i (max s 1)
  have inside (i N z x ne) := sub i N x ((low N z _ ne).trans (by gcongr; simp))
  obtain ⟨s', low'⟩ := X.compact.isBounded.exists_norm_le
  obtain ⟨W', narrow', sub'⟩ := proper' (s' * c)
  let w (N : ℕ) (x) := X.τ ((c * (N + 1))⁻¹ • X.height x)
  have inside' (N x) (ne : w N x ≠ 0) : x ∈ W' N := sub' N x (by
    have := low' _ (subset_tsupport X.τ ne)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at this
    linarith)
  have mw (N) : Measurable (w N) := X.smooth.continuous.measurable.comp (X.measurable.const_smul (_ : ℝ))
  have int (N) : Integrable (w N) μ := .of_bound (mw N).aestronglyMeasurable b (.of_forall fun _ => bound _)
  have compact (N) : HasCompactSupport (w N) := .of_support_subset_isCompact (narrow'.isCompact N) (inside' N)
  choose f' e' using fun N => exists_functional (p := U.S'.probe ρ' μ (tensor _ ψ))
    (q := fun x => (U.S'.smooth ρ' (regular A' μ) (tensor _ ψ) ^ (k * (N + 1))) (U.S'.probe ρ' μ (tensor _ ψ) (σ x))) (int N) (compact N) (by fun_prop) (by fun_prop)
  choose f e using fun i N => exists_functional (μ := (ρ').prod (O i).μ) (w := fun p => X.weight c N p.1 ((O i).emb p.2) * chain (power ρ ψ (k * (N + 1) + 1)) 1 p.1)
    (p := fun p => U.S.probe ρ (O i).μ ψ (U.S.inc (vecCons 1 p.1 (.last m)) • p.2))
    (q := fun p => (U.S.smooth ρ (regular A (O i).μ) ψ ^ (k * (N + 1))) (U.S.probe ρ (O i).μ ψ p.2))
    ((((continuous_chain _ 1).integrable_of_hasCompactSupport (hasCompactSupport_chain ..)).comp_fst _).bdd_mul
      ((X.measurable_weight c N).comp (measurable_id.prodMap ((O i).continuous_emb U.continuous_j).measurable)).aestronglyMeasurable (.of_forall fun _ => bound _))
    (.of_support_subset_isCompact (IsCompact.prod (hasCompactSupport_chain (power ρ ψ (k * (N + 1) + 1)) 1) ((narrow i).isCompact N)) fun _ ne =>
      ⟨subset_closure (right_ne_zero_of_mul ne), inside i N _ _ ne⟩) (by fun_prop) (by fun_prop)
  refine tendsto_nhds_unique (f := fun N => f' N (B' N)) (l := atTop) ?_ ((tendsto_finsetSum (f := fun i N => f i N (B i N)) _ fun i _ => ?_).congr fun N => ?_)
  · simp only [e']
    have lim (x : A' ⧸ Λ') := (X.smooth.continuous.tendsto' ((0 : ℝ) • X.height x) 1 (by simp [X.zero])).comp ((tendsto_inv pos).smul_const (X.height x))
    exact tendsto_twisted (w := w) (P := P') (B := fun N => B' N * U.S'.smooth ρ' (regular A' μ) (tensor _ ψ) ^ (k * (N + 1))) μ narrow'
      (U.S'.test (lift μ) ρ' 1 (tensor _ ψ)) U.continuous_θ cont onto spin mw (fun _ _ => bound _) inside' lim rapid' trace'
  · obtain ⟨_, u, v, hu, hv, rank, sum⟩ := trace i
    simp only [e, weight, ← Orbit.emb_smul, ← sum] at inside ⊢
    exact tendsto_loops (h := X.height ∘ (O i).emb) (t := fun N => (c * (N + 1))⁻¹ * (m + 1 : ℝ)⁻¹) (Ψ := fun N => power ρ ψ (k * (N + 1) + 1)) (P := P i)
      (B := fun N => B i N * U.S.smooth ρ (regular A (O i).μ) ψ ^ (k * (N + 1))) ρ (O i).μ U.S ψ (narrow i) (fun x => (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖X.height ((O i).emb x)‖).mono fun N le =>
        sub i N x (by grw [← le_max_right]; linarith)) X.smooth X.compact X.zero (X.measurable.comp ((O i).continuous_emb U.continuous_j).measurable)
      (fun g h x => (congrArg _ ((O i).emb_smul ..)).trans (X.level _ ⟨(U.mem g).2 h.1, funext fun _ => (U.real_j ..).trans h.2⟩ _))
      (zero_mul (m + 1 : ℝ)⁻¹ ▸ (tendsto_inv pos).mul_const _) rfl (U.S.norm_smooth _ d) (fun N => ⟨_, (U.S.smooth_power ..).trans (pow_succ' ..)⟩) (inside i) (rapid i) hu hv rank
  have := LinearMap.eqOn_span (f := f' N ∘ₗ .fst ℂ _ _) (g := ∑ i, f i N ∘ₗ .proj i ∘ₗ .snd ℂ _ _) ?_ (span N)
  · simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, e, e', Level.inner_compress] using this.symm
  rintro _ ⟨a, mem, a', ⟨index, p, q, M, root, flat⟩, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, e, e', coset, Level.inner_compress, op_apply]
  exact U.trace_eq ρ ψ μ O M cont spin orbits root index p q d _ (mw N) (X.measurable_weight c N) (int N) (compact N) (by simp +contextual [w, X.level])
    fun c g z m ne => mean N a mem p _ m z _ _ ne (by rw [spin, U.θ_j, M.fixed]) (flat c g)

end Cutoff
end ArthurParameters.Change

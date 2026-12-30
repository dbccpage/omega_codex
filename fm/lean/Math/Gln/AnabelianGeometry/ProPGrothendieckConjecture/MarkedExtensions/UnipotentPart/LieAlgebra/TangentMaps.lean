import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.Logarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Asymptotics
variable {p : ℕ} [Fact p.Prime] {M G : Type} [NormedRing M] [Group G] (ρ : G →* M)
def laT (T : Type) [NormedAddCommGroup T] : AddSubmonoid (T → M) where
  carrier := {f | (f =O[𝓝 0] fun t => ‖t‖) ∧ ∃ x : T → G, (fun t => ρ (x t) - 1 - f t) =O[𝓝 0] fun t => ‖t‖ * ‖t‖}
  zero_mem' := ⟨isBigO_zero _ _, 1, by simpa using isBigO_zero _ _⟩
  add_mem' := by
    rintro f g ⟨a, x, b⟩ ⟨c, y, d⟩
    have q : (fun t : T => ‖t‖ * ‖t‖) =O[𝓝 0] fun t => ‖t‖ := by
      simpa using ((continuous_norm.tendsto (0 : T)).isBigO_one ℝ).mul (isBigO_refl (fun t : T => ‖t‖) _)
    refine ⟨a.add c, x * y, ((b.add d).add (((b.trans q).add a).mul ((d.trans q).add c))).congr_left fun t => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, map_mul]
    noncomm_ring
theorem comp_mem_tangentMaps {T T' : Type} [NormedAddCommGroup T] [NormedAddCommGroup T'] [NormedSpace ℚ_[p] T] [NormedSpace ℚ_[p] T'] (φ : T →L[ℚ_[p]] T') {f} (h : f ∈ laT ρ T') : f ∘ φ ∈ laT ρ T := by
  obtain ⟨a, x, b⟩ := h
  have t : Tendsto φ (𝓝 0) (𝓝 0) := φ.continuous.tendsto' _ _ (map_zero φ)
  have q := (φ.isBigO_id (𝓝 0)).norm_norm
  exact ⟨(a.comp_tendsto t).trans q, x ∘ φ, (b.comp_tendsto t).trans (q.mul q)⟩
variable [NormedAlgebra ℚ_[p] M]
variable (p) in
def tangentConeSubmodule : Submodule ℚ_[p] M where
  carrier := {A | (fun s : ℚ_[p] => s • A) ∈ laT ρ ℚ_[p]}
  zero_mem' := by simp only [Set.mem_ofPred_eq, smul_zero]; exact (laT ρ ℚ_[p]).zero_mem
  add_mem' a b := by simp only [Set.mem_ofPred_eq, smul_add]; exact add_mem a b
  smul_mem' c A a := by simp only [Set.mem_ofPred_eq, smul_smul]; exact comp_mem_tangentMaps ρ (ContinuousLinearMap.toSpanSingleton ℚ_[p] c) a
variable [FiniteDimensional ℚ_[p] M]
theorem tangentCone_val_mem_laT : (fun a : tangentConeSubmodule p ρ => a.1) ∈ laT ρ (tangentConeSubmodule p ρ) := by
  let b := Module.finBasis ℚ_[p] (tangentConeSubmodule p ρ)
  convert sum_mem (t := Finset.univ) fun i _ => comp_mem_tangentMaps ρ (LinearMap.toContinuousLinearMap (b.coord i)) (b i).2 with a
  simpa [-Module.Basis.sum_repr] using congrArg Subtype.val (b.sum_repr a).symm
variable [IsUltrametricDist M] [TopologicalSpace G] [CompactSpace G] {ρ} (c : Continuous ρ)
include c
omit [FiniteDimensional ℚ_[p] M] in
theorem log_mem_tangentCone {x A} (h : laL p (ρ x) A) : A ∈ tangentConeSubmodule p ρ := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  obtain ⟨k, e⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog h)).eventually (ge_mem_nhds (pow_pos r0 2))).exists
  have a := isLog_pow h (p ^ k)
  rw [← (tangentConeSubmodule p ρ).smul_mem_iff (pow_ne_zero k (padic_prime_ne_zero (p := p))), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  generalize p ^ k • A = B at a
  rw [← map_pow] at e a
  generalize x ^ p ^ k = y at e a
  have H : ∀ s : ℤ_[p], s ∈ Prod.fst '' {z : ℤ_[p] × G | ‖ρ z.2 - 1 - z.1.1 • B‖ ≤ 4 * p * ‖B‖ ^ 2 * (‖z.1‖ * ‖z.1‖)} := fun s => by
    refine PadicInt.denseRange_natCast.induction_on s (isClosedMap_fst_of_compactSpace _ (isClosed_le ?_ (by fun_prop))) fun n => ⟨(n, y ^ n), ?_, rfl⟩
    · exact (((c.comp continuous_snd).sub continuous_const).sub ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).norm
    have w := norm_pow_sub_one_le₆ e (by nlinarith) n
    have h1 := norm_log_sub_log_sub_le_half w (v := 1) (by simp) (isLog_pow a n) log_one_eq_zero
    have h2 := lipschitz_norm_log_sub_log_sub_le le_rfl (v := 1) (by simp) (w.trans (by nlinarith)) (isLog_pow a n) log_one_eq_zero
    rw [sub_zero, norm_sub_rev, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at h1 h2
    have h3 := norm_le_norm_sub_add (ρ y ^ n - 1) ((n : ℚ_[p]) • B)
    rw [norm_smul] at h3
    have h4 : ‖ρ y ^ n - 1‖ ≤ 2 * (‖(n : ℚ_[p])‖ * ‖B‖) := by linarith
    show ‖ρ (y ^ n) - 1 - (n : ℚ_[p]) • B‖ ≤ _ * (‖(n : ℚ_[p])‖ * ‖(n : ℚ_[p])‖)
    rw [map_pow]
    refine h2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h4 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have K : ∀ s : ℚ_[p], ∃ z, ‖s‖ ≤ 1 → ‖ρ z - 1 - s • B‖ ≤ 4 * p * ‖B‖ ^ 2 * (‖s‖ * ‖s‖) := fun s => by
    by_cases l : ‖s‖ ≤ 1
    · obtain ⟨⟨_, z⟩, t, rfl⟩ := H ⟨s, l⟩
      exact ⟨z, fun _ => t⟩
    · exact ⟨1, fun t => (l t).elim⟩
  choose z hz using K
  refine ⟨((ContinuousLinearMap.toSpanSingleton ℚ_[p] B).isBigO_id _).norm_right, z, .of_bound (4 * p * ‖B‖ ^ 2) ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds 0 one_pos] with s l
  simpa using hz s (by simpa using l)
theorem exists_log_eq_smul_of_mem_tangentConeSubmodule {A} (h : A ∈ tangentConeSubmodule p ρ) : ∃ (s : ℚ_[p]) (x : G), s ≠ 0 ∧ ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ laL p (ρ x) (s • A) := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  obtain ⟨-, z, b⟩ := tangentCone_val_mem_laT (p := p) ρ
  have b' := (b.trans_isLittleO (((isLittleO_one_iff ℝ).2 (continuous_norm.tendsto' (0 : tangentConeSubmodule p ρ) _ norm_zero)).mul_isBigO (isBigO_refl (fun t : tangentConeSubmodule p ρ => ‖t‖) _))).def (c := 2⁻¹) (by norm_num)
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 b'
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε > 0, ε ≤ η ∧ ε ≤ (p : ℝ)⁻¹ ^ 2 := ⟨_, lt_min η0 (pow_pos r0 2), min_le_left _ _, min_le_right _ _⟩
  have e3 : ε ≤ 2⁻¹ := by nlinarith
  obtain ⟨s, s1, s0⟩ := ((((continuous_id.smul (continuous_const (y := A))).norm.tendsto' (0 : ℚ_[p]) 0 (by simp)).eventually (ge_mem_nhds ε0)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ)) |>.exists
  replace h := (tangentConeSubmodule p ρ).smul_mem s h
  refine ⟨s, ?_⟩
  change ‖s • A‖ ≤ ε at s1
  generalize s • A = A at s1 h
  choose! L hL using fun u : M => exists_isLog_of_norm_sub_one_le (p := p) (u := u)
  have lp : ∀ u v : M, ‖u - 1‖ ≤ ε → ‖v - 1‖ ≤ ε → ‖L u - L v - (u - v)‖ ≤ 2⁻¹ * ‖u - v‖ := fun u v a b => norm_log_sub_log_sub_le_half (a.trans e2) (b.trans e2) (hL u (a.trans e2)) (hL v (b.trans e2))
  have hf : ∀ w : M, 2⁻¹ * ‖w‖ ≤ ‖w‖ := fun w => mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have ct : ContinuousOn L {u | ‖u - 1‖ ≤ ε} := (LipschitzOnWith.mk_one fun u a v b => by
    rw [dist_eq_norm, dist_eq_norm, ← sub_add_cancel (L u - L v) (u - v)]
    exact norm_add_le_of_le_ultrametric₃ ((lp u v a b).trans (hf _)) le_rfl).continuousOn
  obtain ⟨x, m, mn⟩ := (isClosed_le (c.sub continuous_const).norm continuous_const).isCompact.exists_isMinOn (s := {x | ‖ρ x - 1‖ ≤ ε}) ⟨1, by simpa using ε0.le⟩
    ((continuousOn_const (c := A)).sub (ct.comp c.continuousOn fun _ a => a)).norm
  change ‖ρ x - 1‖ ≤ ε at m
  have lx := hL _ (m.trans e2)
  let D : tangentConeSubmodule p ρ := ⟨A - L (ρ x), sub_mem h (log_mem_tangentCone c lx)⟩
  have d1 : ‖D.1‖ ≤ ε := norm_sub_le_of_le_ultrametric s1 (by
    have := norm_log_sub_log_sub_le_half (m.trans e2) (v := 1) (by simp) lx log_one_eq_zero
    rw [← sub_add_cancel (L _) (ρ x - 1)]
    exact norm_add_le_of_le_ultrametric₃ (by simpa only [sub_zero] using this.trans ((hf _).trans m)) m)
  have w1 : ‖ρ (z D) - 1 - D.1‖ ≤ 2⁻¹ * ‖D.1‖ := by simpa using hη (x := D) (by simpa using d1.trans e1)
  have w2 : ‖ρ (z D) - 1‖ ≤ ‖D.1‖ := by
    rw [← sub_add_cancel (_ - _) D.1]; exact norm_add_le_of_le_ultrametric₃ (w1.trans (hf _)) le_rfl
  have w3 := norm_mul_le_mul_of_le (m.trans e3) w2
  have w4 : ‖ρ x * ρ (z D) - ρ x‖ ≤ ‖D.1‖ := by
    rw [show ρ x * ρ (z D) - ρ x = (ρ x - 1) * (ρ (z D) - 1) + (ρ (z D) - 1) by noncomm_ring]
    exact norm_add_le_of_le_ultrametric₃ (w3.trans (hf _)) w2
  have w5 : ‖ρ x * ρ (z D) - 1‖ ≤ ε := by
    rw [← sub_add_sub_cancel _ (ρ x)]; exact norm_add_le_of_le_ultrametric₃ (w4.trans d1) m
  have w6 := norm_add_le_of_le_ultrametric₃ (norm_add_le_of_le_ultrametric₃ ((lp _ _ w5 m).trans (by gcongr)) w3) w1
  have w7 : ‖D.1‖ ≤ ‖A - L (ρ (x * z D))‖ := mn (show ‖ρ (x * z D) - 1‖ ≤ ε by rwa [map_mul])
  rw [map_mul] at w7
  rw [show _ + _ + _ = -(A - L (ρ x * ρ (z D))) by simp only [D]; noncomm_ring, norm_neg] at w6
  refine ⟨x, s0, m.trans e2, ?_⟩
  rwa [show A = L (ρ x) from sub_eq_zero.1 (norm_le_zero_iff.1 (show ‖D.1‖ ≤ 0 by linarith))]
theorem conj_mem_tangentCone (y : G) {B} (h : B ∈ tangentConeSubmodule p ρ) : ρ y * B * ρ y⁻¹ ∈ tangentConeSubmodule p ρ := by
  obtain ⟨s, x, s0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule c h
  rw [← (tangentConeSubmodule p ρ).smul_mem_iff s0, ← smul_mul_assoc, ← mul_smul_comm]
  refine log_mem_tangentCone c (x := y * x * y⁻¹) (((Tendsto.const_mul (ρ y) a).mul_const (ρ y⁻¹)).congr fun k => ?_)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_pow, ← map_pow, conj_pow, map_mul, map_mul]
theorem commutator_mem_tangentCone {A B} (h : A ∈ tangentConeSubmodule p ρ) (k : B ∈ tangentConeSubmodule p ρ) : A * B - B * A ∈ tangentConeSubmodule p ρ := by
  obtain ⟨s, x, s0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule c h
  have := FiniteDimensional.complete ℚ_[p] M
  have i : Tendsto (fun n : ℕ => ρ (x ^ p ^ n)⁻¹) atTop (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt (1 : Mˣ)).tendsto.comp (tendsto_pow_prime_pow_one_of_isLog a)
    rw [Units.val_one, Ring.inverse_one] at this
    exact this.congr fun n => by rw [Function.comp, ← map_pow]; exact Ring.inverse_unit (ρ.toHomUnits _)
  rw [← (tangentConeSubmodule p ρ).smul_mem_iff s0, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_one (_ - _)]
  refine (tangentConeSubmodule p ρ).closed_of_finiteDimensional.mem_of_tendsto (((Tendsto.mul_const B a).sub (Tendsto.const_mul B a)).mul i) (.of_forall fun n => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, ← map_pow]
  rw [show ∀ u v : M, ((u - 1) * B - B * (u - 1)) * v = u * B * v - B * (u * v) from fun u v => by noncomm_ring, ← map_mul, mul_inv_cancel, map_one, mul_one]
  exact (tangentConeSubmodule p ρ).smul_mem _ (sub_mem (conj_mem_tangentCone c (x ^ p ^ n) k) k)
theorem eventually_sub_one_mem_of_tangentCone_le (S : NonUnitalSubalgebra ℚ_[p] M) (h : ∀ A ∈ tangentConeSubmodule p ρ, A ∈ S) : ∀ᶠ x in 𝓝 1, ρ x - 1 ∈ S := by
  filter_upwards [((c.sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))] with x e
  obtain ⟨A, a⟩ := exists_isLog_of_norm_sub_one_le e
  exact sub_one_mem_of_log_mem S e a (h A (log_mem_tangentCone c a))
theorem mem_span_sub_one_of_mem_tangentConeSubmodule (S : NonUnitalSubalgebra ℚ_[p] M) {A} (h : A ∈ tangentConeSubmodule p ρ) (k : A ∈ S) : A ∈ Submodule.span ℚ_[p] {B | ∃ x, ρ x - 1 ∈ S ∧ B = ρ x - 1} := by
  obtain ⟨s, x, s0, e, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule c h
  refine (Submodule.smul_mem_iff _ s0).1 (log_mem_of_pow_sub_one_mem a _ fun n => Submodule.subset_span ⟨x ^ n, ?_, ?_⟩) <;> rw [map_pow]
  exact pow_sub_one_mem_nonUnitalSubalgebra S (sub_one_mem_of_log_mem S e a (S.smul_mem s k)) n
omit c in
theorem tangentMaps_statement_holds : LA := by
  intro p _ G _ _ _ d ρ _ c
  let M := SenTheoryCharts.Mx (Fin d) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
  refine ⟨tangentConeSubmodule (M := M) p ρ, fun A a B b => commutator_mem_tangentCone (M := M) c a b, fun A ⟨_, x, a⟩ => ?_, fun x A a => log_mem_tangentCone (M := M) c (x := x) ?_, eventually_sub_one_mem_of_tangentCone_le (M := M) c, fun V _ A a k => ?_⟩
  · obtain ⟨C, b⟩ := a.bound
    refine ⟨C, b.mono fun s e => ⟨x s, fun i k => (SenTheoryCharts.Mx.ent _ i k).trans (e.trans_eq (by simp [sq]))⟩⟩
  · simp only [map_pow] at a
    exact a
  · let S : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]) :=
      { carrier := {B | ∀ v ∈ V, B.mulVec v = 0}
        add_mem' := fun a b v m => by rw [Matrix.add_mulVec, a v m, b v m, add_zero]
        zero_mem' := fun v _ => Matrix.zero_mulVec v
        mul_mem' := fun _ b v m => by rw [← Matrix.mulVec_mulVec, b v m, Matrix.mulVec_zero]
        smul_mem' := fun t _ b v m => by rw [Matrix.smul_mulVec, b v m, smul_zero] }
    refine Submodule.span_mono ?_ (mem_span_sub_one_of_mem_tangentConeSubmodule (M := M) c S a k)
    rintro _ ⟨x, e, rfl⟩
    refine ⟨x, fun v m => ?_, rfl⟩
    have : (ρ x - 1).mulVec v = 0 := e v m
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
end ProPGrothendieck.MarkedExtensions₂.B

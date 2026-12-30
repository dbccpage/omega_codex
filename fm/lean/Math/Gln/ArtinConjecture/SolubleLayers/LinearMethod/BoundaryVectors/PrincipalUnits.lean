import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.CoefficientExtension₂
variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K] {G : Type} [CommGroup G] [TopologicalSpace G]

def U : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {a b} h k := (Pow.mul_sub_one_le (x := (a : K)) (y := b) (max_lt h k).le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h k)
  inv_mem' {u} h := by simpa [Pow.inv_sub_one h] using h

def incl : U K →ₜ* Kˣ := ⟨(U K).subtype, continuous_subtype_val⟩

theorem emb : IsEmbedding fun u : U K => (u.1 : K) := Units.isEmbedding_val₀.comp .subtypeVal
theorem isOpen_U : IsOpen (U K : Set Kˣ) := isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const

variable {K} in
theorem lift {x : K} (h : ‖x - 1‖ < 1) : ∃ u : U K, (u.1 : K) = x := ⟨⟨.mk0 x (by rintro rfl; simp at h), h⟩, rfl⟩

theorem eq_one [IsFiniteZpModule p G] {g : G} {m : ℕ} (hm : p.Coprime m) (h : g ^ m = 1) : g = 1 := by
  obtain ⟨n, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) (isOfFinOrder_iff_pow_eq_one.2
    ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp [hp.out.ne_one] at hm), h⟩)
  exact (pow_eq_one_iff_of_coprime (hm.pow_left n)).1 ⟨e, h⟩

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
include p

theorem isCompact_ball (a : K) : IsCompact (Metric.ball a 1) :=
  have := FiniteDimensional.proper ℚ_[p] K
  Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball _ _) Metric.isBounded_ball

theorem exists_unif : ∃ w : Kˣ, ‖(w : K)‖ < 1 ∧ ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(w : K)‖ := by
  obtain ⟨w, h, k⟩ := (isCompact_ball p K 0).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  simp only [isMaxOn_iff, mem_ball_zero_iff] at h k
  have := k p
  rw [Pow.norm_p] at this
  exact ⟨.mk0 w (norm_pos_iff.1 ((Pow.inv_p_pos p).trans_le (this (Pow.inv_p_lt p)))), h, k⟩

theorem exists_pow {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ x : K, ‖x - 1‖ < 1 → ‖x ^ p ^ k - 1‖ ≤ ε :=
  (exists_unif p K).elim fun _ h => (Pow.eventually_pow p K h.1 hε).exists.imp fun _ k x hx => k x (h.2 _ hx)

theorem exists_pow_mem {s : Set (U K)} (hs : s ∈ 𝓝 1) : ∃ k : ℕ, ∀ u : U K, u ^ p ^ k ∈ s := by
  rw [(emb K).nhds_eq_comap] at hs
  obtain ⟨ε, hε, h⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 hs
  exact (exists_pow p K hε).imp fun k hk u => h (mem_closedBall_iff_norm.2 (hk _ u.2))

theorem eventually_root {n : ℕ} (hn : n ≠ 0) : ∀ᶠ x in 𝓝 (1 : K), ∃ y : K, ‖y - 1‖ < 1 ∧ y ^ n = x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have p0 := Pow.inv_p_pos p
  filter_upwards [((HasLog.one (p := p) (A := K)).continuousAt_padicLog.div_const (n : K)).norm.eventually (gt_mem_nhds (a := (p : ℝ)⁻¹)
    (by simpa using p0)), Metric.ball_mem_nhds 1 p0] with x h k
  obtain ⟨y, a, b⟩ := HasLog.exists_padicLog_eq_of_norm_lt h
  replace h := a.trans_lt h
  have y1 := h.trans (Pow.inv_p_lt p)
  refine ⟨y, y1, HasLog.eq_of_padicLog_eq ((Pow.pow_sub_one_le y1.le le_rfl n).trans_lt h) (mem_ball_iff_norm.1 k) ?_⟩
  rw [(HasLog.of_lt p y1).padicLog_pow, b, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

theorem zpFinite : IsFiniteZpModule p (U K) := by
  have : CompactSpace (U K) := ⟨by
    rw [(emb K).isCompact_iff, Set.image_univ]
    convert isCompact_ball p K 1
    exact Set.ext fun x => ⟨fun ⟨u, e⟩ => mem_ball_iff_norm.2 (e ▸ u.2), fun h => lift (mem_ball_iff_norm.1 h)⟩⟩
  refine ⟨hp.out, inferInstance, this, (emb K).isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _),
    fun V g => (exists_pow_mem p K V.mem_nhds_one).imp fun _ h => h g, ?_⟩
  obtain ⟨s, hs⟩ := finite_cover_nhds (U := fun a : U K => {u | ∃ v, v ^ p = u / a}) fun a => by
    filter_upwards [(((emb K).continuous.comp (continuous_div_right' a)).tendsto' a 1 (by simp)).eventually
      (eventually_root p K hp.out.ne_zero)] with u ⟨y, h, e⟩
    obtain ⟨v, rfl⟩ := lift h
    exact ⟨v, (emb K).injective e⟩
  have key (k : ℕ) (u : U K) : ∃ v : U K, u / v ^ p ^ k ∈ Subgroup.closure (s : Set (U K)) := by
    induction k with
    | zero => exact ⟨u, by simp⟩
    | succ k ih =>
      obtain ⟨v, h⟩ := ih
      obtain ⟨a, ha, w, e⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ v))
      exact ⟨w, by rw [pow_succ', pow_mul, e, div_pow, ← div_mul]; exact mul_mem h (pow_mem (Subgroup.subset_closure ha) _)⟩
  refine ⟨s, fun u => mem_closure_iff_nhds.2 fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_mem p K ((continuous_div_left' u).tendsto' 1 u (div_one u) ht)
  exact (key k u).elim fun v h => ⟨_, hk v, h⟩

variable {K} in
theorem teich {u : Kˣ} (h : ‖(u : K)‖ = 1) : ∃ m, p.Coprime m ∧ ∃ v : U K, (u / v) ^ m = 1 := by
  have := zpFinite p K
  obtain ⟨n, hn, e⟩ := HasLog.of_norm p h
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  replace hm := hp.out.coprime_iff_not_dvd.2 hm
  rw [pow_mul'] at e
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) (⟨u ^ m, Pow.lt_of_pow p (e.trans (Pow.inv_p_lt p))⟩ : U K)
  obtain ⟨a, ha⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hm)).exists_right_inv
  refine ⟨m, hm, f (.ofAdd a), ?_⟩
  rw [div_pow, div_eq_one, ← Subgroup.coe_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ha, hf]

variable {K} in
theorem hom_ext [IsFiniteZpModule p G] {f g : Kˣ →ₜ* G} (e : ∀ v : U K, f v = g v) {u : Kˣ} (h : ‖(u : K)‖ = 1) : f u = g u := by
  obtain ⟨m, hm, v, k⟩ := teich p h
  have this (f : Kˣ →ₜ* G) : f u = f v := div_eq_one.1 (eq_one p hm (by rw [← map_div, ← map_pow, k, map_one]))
  rw [this, this, e]

theorem exists_retract : ∃ π : Kˣ →ₜ* U K, ∀ u : U K, π u = u := by
  have := zpFinite p K
  obtain ⟨w, w1, hw⟩ := exists_unif p K
  have w0 := norm_pos_iff.2 w.ne_zero
  let H : Subgroup Kˣ := {
    carrier := {u | ∃ m, p.Coprime m ∧ u ^ m ∈ Subgroup.zpowers w}
    one_mem' := ⟨1, by simp, by simp⟩
    inv_mem' := by simp
    mul_mem' := fun ⟨m, a, b⟩ ⟨n, c, d⟩ => ⟨m * n, a.mul_right c, by
      rw [mul_pow, pow_mul, pow_mul']; exact mul_mem (pow_mem b _) (pow_mem d _)⟩ }
  have bij : Bijective ((QuotientGroup.mk' H).comp (U K).subtype) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun u h => ?_, fun x => QuotientGroup.induction_on x fun u => ?_⟩
    · obtain ⟨m, hm, n, e : w ^ n = (u ^ m).1⟩ := (QuotientGroup.eq_one_iff u.1).1 h
      have k := Pow.norm_of_sub_one (u ^ m).2
      rw [← e, Units.val_zpow_eq_zpow_val, norm_zpow, zpow_eq_one_iff_right₀ w0.le w1.ne] at k
      exact eq_one p hm (Subtype.ext (by rw [← e, k, zpow_zero]; rfl))
    obtain ⟨n, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 u.ne_zero) ((one_lt_inv₀ w0).2 w1)
    rw [inv_zpow, ← one_div] at a b
    rw [div_lt_iff₀ (zpow_pos w0 _)] at a
    rw [le_div_iff₀ (zpow_pos w0 _)] at b
    have e : ‖((u * w ^ (n + 1) : Kˣ) : K)‖ = ‖(u : K)‖ * ‖(w : K)‖ ^ (n + 1) := by simp
    obtain ⟨m, hm, v, k⟩ := teich p ((e.trans_le b).eq_of_not_lt fun k => (hw _ k).not_gt (by
      rw [e, zpow_add_one₀ w0.ne', ← mul_assoc]; exact lt_mul_of_one_lt_left w0 a))
    rw [mul_div_right_comm, mul_pow, mul_eq_one_iff_eq_inv, div_eq_inv_mul] at k
    exact ⟨v, QuotientGroup.eq.2 ⟨m, hm, k ▸ inv_mem (pow_mem (Subgroup.zpow_mem_zpowers _ _) _)⟩⟩
  let π := (MulEquiv.ofBijective _ bij).symm.toMonoidHom.comp (QuotientGroup.mk' H)
  have e : π ∘ ((↑) : U K → Kˣ) = id := funext (MulEquiv.ofBijective _ bij).symm_apply_apply
  have c : ContinuousAt (π ∘ ((↑) : U K → Kˣ)) 1 := e ▸ continuousAt_id
  exact ⟨⟨π, continuous_of_continuousAt_one π ((isOpen_U K).isOpenEmbedding_subtypeVal.continuousAt_iff.1 c)⟩, congrFun e⟩

theorem exists_ℓ : ∃ ℓ : U K →ₜ* Multiplicative ℚ_[p], (∃ u, ℓ u ≠ 1) ∧ ∀ u, (ℓ u).toAdd = P.padicLogarithm (Algebra.norm ℚ_[p] (u.1 : K)) := by
  let b := Module.finBasis ℚ_[p] K
  have c : Continuous (Algebra.norm ℚ_[p] (S := K)) :=
    (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.matrix_det.congr fun x => (Algebra.norm_eq_matrix_det b x).symm
  have l (u : U K) := (HasLog.of_lt p u.2).map _ c
  let f (u : U K) := P.padicLogarithm (Algebra.norm ℚ_[p] (u.1 : K))
  have cf : Continuous f := continuous_iff_continuousAt.2 fun u => (l u).continuousAt_padicLog.tendsto.comp ((c.comp (emb K).continuous).tendsto u)
  have mf (u v) : f (u * v) = f u + f v := by simpa [f] using (l u).padicLog_mul (l v)
  refine ⟨⟨.mk' (fun u => .ofAdd (f u)) mf, cf⟩, ?_, fun _ => rfl⟩
  obtain ⟨y, y0, y1⟩ := NormedField.exists_norm_lt ℚ_[p] (Pow.inv_p_pos p)
  obtain ⟨x, a, rfl⟩ := HasLog.exists_padicLog_eq_of_norm_lt y1
  replace a := a.trans_lt (y1.trans (Pow.inv_p_lt p))
  obtain ⟨u, e⟩ := lift (x := algebraMap _ K x) (by rwa [← norm_algebraMap' K, map_sub, map_one] at a)
  refine ⟨u, show f u ≠ 0 from ?_⟩
  simpa [f, e, Algebra.norm_algebraMap, (HasLog.of_lt p a).padicLog_pow, Module.finrank_pos.ne'] using y0

end ArtinSoluble.L.Vec.CoefficientExtension₂

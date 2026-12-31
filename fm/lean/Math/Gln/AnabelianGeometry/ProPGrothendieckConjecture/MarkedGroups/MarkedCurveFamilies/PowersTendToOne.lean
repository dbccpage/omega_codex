import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.K ProPGrothendieck.SurfaceGroupOuterActions.K.Y Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {X : K.Fr p}
theorem tendsto_action_pow_prime_pow₃ (e : X.E) (q : X.Q) : Tendsto (fun k : ℕ => X.κ (e ^ p ^ k) q) atTop (𝓝 q) := by
  classical
  have : Tendsto (fun k : ℕ => X.κ (e ^ p ^ k) q * q⁻¹) atTop (𝓝 1) := fun V hV => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior V) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    let f : X.F := fun y => (N : Set X.Q).indicator 1 (y * q⁻¹)
    have pl : K.IsKilledByIteratedDifferences N.toSubgroup 1 f := ⟨((N.toOpenSubgroup.isClopen).continuous_indicator continuous_const).comp (by fun_prop), fun l u v => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
      funext y
      have : x * y * q⁻¹ ∈ (N : Set X.Q) ↔ y * q⁻¹ ∈ (N : Set X.Q) := by rw [mul_assoc]; exact mul_mem_cancel_left (v x (by simp))
      simp only [IteratedDifference₂, f, Set.indicator_apply, this, Pi.one_apply, sub_self, Pi.zero_apply]⟩
    obtain ⟨M, δ, h, an⟩ := ((K.unipotent_an_holds p X).2 _ 1 N.isOpen).1 f pl
    obtain ⟨_, -, _, b⟩ := (K.unipotent_an_holds p X).1 δ h
    have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2).mul ((b e M f an).2.tendsto_at q)
    simp only [zero_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).1)] at t
    rw [mem_map]
    filter_upwards [t.eventually_ne (show (0 : ℂ_[p]) ≠ -1 by simp)] with k u
    refine interior_subset (s := V) (hN (a := X.κ (e ^ p ^ k) q * q⁻¹) ?_)
    by_contra n
    exact u (by simp only [f, Set.indicator_of_notMem n, mul_inv_cancel, Set.indicator_of_mem (show (1 : X.Q) ∈ (N : Set X.Q) from one_mem N)]; simp)
  simpa using this.mul_const q
theorem tendsto_pow_prime_pow_nhds_one (M : FramedMarkedGroup X) (h : Function.Injective M.B.κ) (a : X.E) : Tendsto (fun k : ℕ => a ^ p ^ k) atTop (𝓝 1) := by
  let g : X.E → (X.Q → X.Q) × (M.B.Q → M.B.Q) := fun e => (X.κ e, M.B.κ (M.φ e))
  have c : Continuous g := (continuous_pi fun q => X.con.2.2.comp (f := fun e => (e, q)) (by fun_prop)).prodMk
    (continuous_pi fun q => M.B.con.2.2.comp (f := fun e => (M.φ e, q)) (M.con.2.2.1.prodMk continuous_const))
  have i : Function.Injective g := fun x y u => by
    have u1 : X.κ x = X.κ y := DFunLike.coe_injective (congrArg Prod.fst u)
    have u2 : M.φ x = M.φ y := h (DFunLike.coe_injective (congrArg Prod.snd u))
    have : x⁻¹ * y ∈ X.κ.ker ⊓ M.φ.ker := ⟨by simp [u1], by simp [u2]⟩
    rw [M.auxiliaryFullCondition.2.2.2.2.2, Subgroup.mem_bot] at this
    exact inv_mul_eq_one.1 this
  rw [(c.isClosedEmbedding i).isInducing.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun q => ?_) (tendsto_pi_nhds.2 fun q => ?_)
  · simpa using tendsto_action_pow_prime_pow₃ a q
  · simpa using tendsto_action_pow_prime_pow₃ (M.φ a) q
theorem frameCentraliserNearOne_of (lo : ProPGrothendieck.MarkedSurfaceGroups.FrameLogarithm) (fby : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.FramedMarkedGroupExists) (nuy : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CommutingOperatorKillsHomology₂) : ProPGrothendieck.MarkedSurfaceGroups.FrameCentraliserNearOne := by
  intro p _ B N
  obtain ⟨X, M, e⟩ := fby p B N
  cases e
  intro h O s
  obtain ⟨n, ρ, φ, tf, hm⟩ := K.unipotent_ha_holds.1 p _ O s
  obtain ⟨-, -, b, r⟩ := K.unipotent_ha_holds.2 p _ _ ρ φ O tf hm
  obtain ⟨on, -, r, -⟩ := r _ M.N.fu
  filter_upwards [(tf.1.tendsto' 1 1 (map_one _)).eventually OpenSubgroupCriterionFirstCase.eventually_eq_one_of_pow_prime_pow_eq_one] with d u c1 c2 f w q
  have := M.B.inn.1
  let π := QuotientGroup.mk' M.B.j.range
  have mem (x) : x ∈ M.B.j.range ↔ π x = 1 := (QuotientGroup.eq_one_iff x).symm
  obtain ⟨a, y, ad⟩ : ∃ a y, d = M.φ a * M.B.j y := by
    have : d ∈ ((M.φ.range ⊔ M.B.j.range : Subgroup _) : Set M.B.E) := by rw [M.auxiliaryFullCondition.2.2.2.2.1]; trivial
    rw [Subgroup.mul_normal] at this
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, v⟩ := this
    exact ⟨a, y, v.symm⟩
  have pd : π d = π (M.φ a) := by rw [ad, map_mul, (mem _).1 ⟨y, rfl⟩, mul_one]
  obtain ⟨ν, nt, cm, l⟩ := lo p X a (by
      have v : M.B.χ (M.B.j y) = 1 := M.B.geo.2.2.1 (M.B.inn.2 ⟨y, rfl⟩)
      rw [ad, map_mul, v, mul_one] at c1
      rw [← M.auxiliaryFullCondition.2.1]; exact c1) (tendsto_pow_prime_pow_nhds_one M h a) fun e m => by
    rw [M.auxiliaryFullCondition.2.2.1] at m
    have v := (mem _).1 (c2 _ m)
    rw [M.auxiliaryFullCondition.2.2.2.1, Subgroup.mem_comap, mem]
    simpa only [map_mul, map_inv, pd] using v
  obtain ⟨k, l⟩ := (l _ (ρ.comp M.φ) (tf.1.comp M.con.2.2.1) (nuy p X M ν nt cm _ ρ φ O tf hm)).exists
  obtain ⟨z, v⟩ := (mem ((M.φ a ^ p ^ k)⁻¹ * d ^ p ^ k)).2 (by simp only [map_mul, map_inv, map_pow, pd, inv_mul_cancel])
  obtain ⟨x, rfl⟩ := M.N.fu.2.1 z
  obtain ⟨m, o⟩ : ∃ m, x ^ p ^ m ∈ O := (M.B.pro O s.1 on).imp fun m t => t ▸ O.pow_index_mem x
  have r : ρ d = 1 := u (k + m) (by
    rw [MonoidHom.comp_apply, map_pow] at l
    rw [pow_add, pow_mul, ← map_pow, eq_inv_mul_iff_mul_eq.1 v |>.symm, map_mul, l, one_mul, ← map_pow, ← map_pow, ← map_pow, r _ o])
  obtain ⟨c, rfl⟩ := (b f).2 w
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (tf.2 i).2 d (M.B.κ d q)
  rw [map_inv, MulAut.inv_apply_self, r] at this
  simp [this, one_apply]
end ProPGrothendieck.MarkedSurfaceGroups

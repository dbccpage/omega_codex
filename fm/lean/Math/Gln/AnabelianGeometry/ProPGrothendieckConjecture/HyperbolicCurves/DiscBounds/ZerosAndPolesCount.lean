import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.SumOfLocalTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem exists_smul_eq_and_stabilizer_le {G Y I : Type} [Group G] [MulAction G Y] [Finite I] {H N : Subgroup G} (le : N ≤ H) (fi : N.relIndex H ≠ 0) {y Z : Y} {P W : I → Y}
    (hP : ∀ h ∈ H, ∃ i, ∃ a ∈ N, a • P i = h • y) (st : ∀ i, ∀ h ∈ H, h • P i = P i → h ∈ N) (hW : ∀ i, ∃ h ∈ H, h • W i = Z) (inj : ∀ i j, ∀ a ∈ N, a • W i = W j → i = j) :
    (∃ i, ∃ a ∈ N, a • W i = Z) ∧ ∀ h ∈ H, h • Z = Z → h ∈ N := by
  have : (N.subgroupOf H).FiniteIndex := ⟨fi⟩
  obtain ⟨r, hr⟩ : ∃ r : H ⧸ N.subgroupOf H → G, IsCosetRepresentativeSystem₂ H N r := ⟨_, isCosetRepresentativeSystem_out H N⟩
  choose σ a am ha using fun q => hP _ (inv_mem (hr.1 q))
  have i1 : Function.Injective σ := fun q q' e => (hr.2 _ (hr.1 q')).unique (by
    have := st (σ q) _ (mul_mem (inv_mem (le (am q))) (mul_mem (inv_mem (hr.1 q)) (mul_mem (hr.1 q') (le (am q'))))) (by
      rw [mul_smul, mul_smul, mul_smul, e, ha, smul_inv_smul, ← ha, inv_smul_smul, e])
    simpa [mul_assoc] using mul_mem (mul_mem (am q) this) (inv_mem (am q'))) (by simp)
  have ex : ∀ i, ∃ q, ∃ c ∈ N, c • W i = (r q)⁻¹ • Z := fun i => by
    obtain ⟨h, m, e⟩ := hW i
    obtain ⟨q, k, -⟩ := hr.2 h m
    exact ⟨q, _, k, by rw [mul_smul, e]⟩
  choose τ c cm hc using ex
  have i2 : Function.Injective τ := fun i j e => inj i j _ (mul_mem (inv_mem (cm j)) (cm i)) (by rw [mul_smul, hc, e, ← hc, inv_smul_smul])
  have su : Function.Surjective τ := Function.Surjective.of_comp (g := σ) (Finite.injective_iff_surjective.1 (i2.comp i1))
  have k : ∀ h ∈ H, h • Z = Z → ∃ i, (r (τ i))⁻¹ * h ∈ N ∧ ∃ d ∈ N, d • W i = Z := fun h m e => by
    obtain ⟨q, k, -⟩ := hr.2 h m
    obtain ⟨i, rfl⟩ := su q
    exact ⟨i, k, _, mul_mem (inv_mem k) (cm i), by rw [mul_smul, hc, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul, inv_smul_eq_iff, e]⟩
  obtain ⟨i, k1, d, dm, hd⟩ := k 1 (one_mem _) (one_smul _ _)
  refine ⟨⟨i, d, dm, hd⟩, fun h m e => ?_⟩
  obtain ⟨j, k2, d', dm', hd'⟩ := k h m e
  obtain rfl := inj i j _ (mul_mem (inv_mem dm') dm) (by rw [mul_smul, hd, ← hd', inv_smul_smul])
  simpa using mul_mem (inv_mem k1) k2
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {L : IntermediateField (Qb p) X.Ω} (fg : L.FG) {w : X.Ω} (m : w ∈ L) (tr : Transcendental (Qb p) w)
include hp fg m tr
theorem un_iff_stabilizer_mem_fx {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : V.valuation w < 1) : IsUniformiserIn X L V w ↔ ∀ s ∈ X.PointwiseFixingSubgroup (insert w X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup L := by
  obtain ⟨⟨u, hu⟩, -, h⟩ := lp_cg padicSimpson_w0 p X hp L w m tr (gm_mem_fx_of_fg fg) V v
  refine ⟨fun k s a b => (Subgroup.relIndex_eq_one.1 (((h w k).2.2 w m 1 (pow_one _).symm).2 one_ne_zero).1 ⟨a, b⟩).1, fun k => ?_⟩
  obtain ⟨u0, h1, h2⟩ := h u hu
  obtain ⟨j, hj⟩ := h1 w m fun e => tr (e ▸ isAlgebraic_zero)
  have k0 : 0 < j := by rwa [hj, zpow_lt_one_iff_right_of_lt_one₀ (by simpa [zero_lt_iff] using u0) hu.2.1] at l
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  rw [zpow_natCast] at hj
  obtain rfl : e = 1 := ((h2 w m e hj).2 (by omega)).1.symm.trans (Subgroup.relIndex_eq_one.2 fun s hs => ⟨k s hs.1 hs.2, hs.2⟩)
  rw [pow_one] at hj
  exact ⟨m, l, hj ▸ hu.2.2⟩
theorem exists_smul_eq_and_unramified_of_zeros_poles {I : Type} [Finite I] {P W : I → X.ValuationRings} (hP : ∀ Z, IsPlaceTrivialOnConstants ℚ_[p] Z → w ∉ Z → ∃ i, ∃ a ∈ X.PointwiseFixingSubgroup L, a • P i = Z) (uP : ∀ i, IsPlaceTrivialOnConstants ℚ_[p] (P i) ∧ IsUniformiserIn X L (P i) w⁻¹)
    (hW : ∀ i, W i ∈ X.PP w {0}) (inj : ∀ i j, ∀ a ∈ X.PointwiseFixingSubgroup L, a • W i = W j → i = j) {Z : X.ValuationRings} (z : Z ∈ X.PP w {0}) : (∃ i, ∃ a ∈ X.PointwiseFixingSubgroup L, a • W i = Z) ∧ IsUniformiserIn X L Z w := by
  have tr' : Transcendental (Qb p) w⁻¹ := fun a => tr (IsAlgebraic.inv_iff.1 a)
  obtain ⟨y, hy⟩ := PP_singleton_nonempty tr' 0
  have ny : w ∉ y := by simpa [show w ≠ 0 from fun e => tr (e ▸ isAlgebraic_zero)] using Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one hy.1 hy.2.1).1 hy.2.2)
  rw [un_iff_stabilizer_mem_fx hp fg m tr z.1 ((ev_eq_zero_iff_valuation_lt_one z.1 z.2.1).1 z.2.2)]
  exact exists_smul_eq_and_stabilizer_le (fx_le_fx_insert_Cs_of_mem m) (exists_fg_intermediateField_fx_eq ev_holds₂ hp tr (fx_le_fx_insert_Cs_of_mem m) (gm_mem_fx_of_fg fg)).1 (y := y)
    (fun h a => hP _ (Pl_smul_valuationSubring hy.1 h) fun k => ny (apply_mem_smul_valuationSubring_iff.1 ((mem_Fx_insert_Cs_iff.1 a).1.symm ▸ k)))
    (fun i h a => (un_iff_stabilizer_mem_fx hp fg (inv_mem m) tr' (uP i).1 (uP i).2.2.1).1 (uP i).2 h (mem_Fx_insert_Cs_iff.2 ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 a).1], (mem_Fx_insert_Cs_iff.1 a).2⟩))
    (fun i => exists_smul_eq_of_mem_PP_singleton tr (hW i) z) inj
end ProPGrothendieck.HyperbolicCurves

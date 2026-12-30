import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Main
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section A
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)

def GapLowerBound : ℤ := -((D.Γ.sup fun q => q.2 : ℕ) : ℤ) - 2

theorem basis_coeff_of_le_gapLowerBound (j : Fin (r + 1)) (n : ℤ) (hn : n ≤ GapLowerBound D) (p : PolarIndex r) :
    D.a p j n = if p = (j, (-n - 1).toNat) then 1 else 0 := by
  unfold GapLowerBound at hn
  set k : ℕ := (-n - 1).toNat
  have hk : n = -((k : ℤ) + 1) := by omega
  have h1 : (j, k) ∉ D.Γ := fun h => by
    have : k ≤ D.Γ.sup fun q => q.2 := Finset.le_sup (f := fun q : PolarIndex r => q.2) h
    omega
  by_cases hp : p ∈ D.Γ
  · rw [(D.ec p).1 hp, if_neg (fun h : p = (j, k) => h1 (h ▸ hp))]; rfl
  · have := (D.ec p).2.2.1 (j, k) h1 hp
    unfold po at this
    rw [hk, this]
    exact if_congr eq_comm rfl rfl

omit [NormedCommRing O] in
theorem tendsto_polar_coeff_cofinite (x : K) : Tendsto (fun p => po (L.co x) p) cofinite (𝓝 0) := by
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := exists_finset_norm_polar_coeff_le L x ε hε
  rw [Filter.eventually_cofinite]
  refine F.finite_toSet.subset fun p hp => ?_
  by_contra h
  exact hp (mem_closedBall_zero_iff.2 (hF p h))

include hι

theorem summable_po_mul_a (x : K) (j : Fin (r + 1)) (n : ℤ) : Summable fun p => po (L.co x) p * ι (D.a p j n) := by
  have := L.ul.1
  have := L.ul.2.1
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine squeeze_zero_norm (fun p => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_polar_coeff_cofinite L x))
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_polarBasis_coeff_le_one D ι hι p j n) (norm_nonneg _)).trans (mul_one _).le)

omit hι in
def PolarProjectionCoeff (x : K) : LaurentCoefficientFamily r S := fun j n => (if n = 0 then L.co x 0 0 else 0) + ∑' p, po (L.co x) p * ι (D.a p j n)

omit hι in
theorem polarProjectionCoeff_of_le_gapLowerBound (x : K) (j : Fin (r + 1)) (n : ℤ) (hn : n ≤ GapLowerBound D) : PolarProjectionCoeff D L ι x j n = L.co x j n := by
  have hn0 : n ≠ 0 := by unfold GapLowerBound at hn; omega
  unfold PolarProjectionCoeff
  rw [if_neg hn0, zero_add, tsum_eq_single (j, (-n - 1).toNat)]
  · rw [basis_coeff_of_le_gapLowerBound D j n hn, if_pos rfl, map_one, mul_one]
    unfold GapLowerBound at hn
    have e : -((((-n - 1).toNat : ℕ) : ℤ) + 1) = n := by omega
    unfold po; simp only [e]
  · intro p hp
    rw [basis_coeff_of_le_gapLowerBound D j n hn, if_neg hp, map_zero, mul_zero]

theorem norm_polarProjectionCoeff_le (x : K) (j : Fin (r + 1)) (n : ℤ) : ‖PolarProjectionCoeff D L ι x j n‖ ≤ ‖x‖ := by
  have := L.ul.1
  unfold PolarProjectionCoeff
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · split_ifs
    · exact norm_co_le_norm L x 0 0
    · simp
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg x) fun p => ?_
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_co_le_norm L x _ _) (norm_polarBasis_coeff_le_one D ι hι p j n) (norm_nonneg _)
      (norm_nonneg _)).trans (mul_one _).le)

theorem tendsto_polarProjectionCoeff_atBot (x : K) (j : Fin (r + 1)) : Tendsto (PolarProjectionCoeff D L ι x j) atBot (𝓝 0) := by
  refine (((L.rg (L.co x)).1 ⟨x, rfl⟩).2 j).congr' ?_
  filter_upwards [eventually_le_atBot (GapLowerBound D)] with n hn
  exact (polarProjectionCoeff_of_le_gapLowerBound D L ι x j n hn).symm

theorem polarProjectionCoeff_add (x y : K) (j : Fin (r + 1)) (n : ℤ) :
    PolarProjectionCoeff D L ι (x + y) j n = PolarProjectionCoeff D L ι x j n + PolarProjectionCoeff D L ι y j n := by
  unfold PolarProjectionCoeff
  have e : ∀ p, po (L.co (x + y)) p * ι (D.a p j n) = po (L.co x) p * ι (D.a p j n) + po (L.co y) p * ι (D.a p j n) :=
    fun p => by unfold po; rw [map_add, Pi.add_apply, Pi.add_apply, add_mul]
  simp only [e]
  rw [((summable_po_mul_a D L ι hι x j n).hasSum.add (summable_po_mul_a D L ι hι y j n).hasSum).tsum_eq, map_add, Pi.add_apply, Pi.add_apply]
  split_ifs <;> ring

def PolarProjection : K →+ K where
  toFun x := L.of (PolarProjectionCoeff D L ι x)
  map_zero' := laurent_ext_coeff L fun j n => by
    rw [co_of_eq_of_bounded_of_tendsto L ⟨_, norm_polarProjectionCoeff_le D L ι hι 0⟩ (tendsto_polarProjectionCoeff_atBot D L ι hι 0), map_zero]
    simp [PolarProjectionCoeff, po]
  map_add' x y := laurent_ext_coeff L fun j n => by
    rw [map_add, Pi.add_apply, Pi.add_apply, co_of_eq_of_bounded_of_tendsto L ⟨_, norm_polarProjectionCoeff_le D L ι hι _⟩ (tendsto_polarProjectionCoeff_atBot D L ι hι _),
      co_of_eq_of_bounded_of_tendsto L ⟨_, norm_polarProjectionCoeff_le D L ι hι _⟩ (tendsto_polarProjectionCoeff_atBot D L ι hι _),
      co_of_eq_of_bounded_of_tendsto L ⟨_, norm_polarProjectionCoeff_le D L ι hι _⟩ (tendsto_polarProjectionCoeff_atBot D L ι hι _)]
    exact polarProjectionCoeff_add D L ι hι x y j n

theorem co_polarProjection (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (PolarProjection D L ι hι x) j n = PolarProjectionCoeff D L ι x j n := by
  show L.co (L.of _) j n = _
  rw [co_of_eq_of_bounded_of_tendsto L ⟨_, norm_polarProjectionCoeff_le D L ι hι x⟩ (tendsto_polarProjectionCoeff_atBot D L ι hι x)]

theorem polarExpansion_iff_polarProjection_eq (z : K) : HasPolarBasisExpansion D L ι z ↔ PolarProjection D L ι hι z = z := by
  constructor
  · intro hz
    refine laurent_ext_coeff L fun j n => ?_
    rw [co_polarProjection]; unfold PolarProjectionCoeff; rw [(hz j n).tsum_eq]; ring
  · intro hz j n
    have h2 := congrFun (congrFun (congrArg L.co hz) j) n
    rw [co_polarProjection] at h2; unfold PolarProjectionCoeff at h2
    convert (summable_po_mul_a D L ι hι z j n).hasSum using 1
    linear_combination -h2

theorem norm_polarProjection_le (x : K) : ‖PolarProjection D L ι hι x‖ ≤ ‖x‖ :=
  (L.nr _ _ (norm_nonneg x)).2 fun j n => by rw [co_polarProjection]; exact norm_polarProjectionCoeff_le D L ι hι x j n

omit hι in
theorem LtL_L2A_key (p : PolarIndex r) (hp : p ∉ D.Γ) (q : PolarIndex r) : D.a q p.1 (-(p.2 + 1)) = if q = p then 1 else 0 := by
  by_cases hq : q ∈ D.Γ
  · rw [(D.ec q).1 hq, if_neg (fun h : q = p => hp (h ▸ hq))]; rfl
  · have := (D.ec q).2.2.1 p hp hq
    unfold po at this
    rw [this]
    exact if_congr eq_comm rfl rfl

theorem po_coeff_projection_eq_of_not_mem (x : K) (p : PolarIndex r) (hp : p ∉ D.Γ) : po (L.co (PolarProjection D L ι hι x)) p = po (L.co x) p := by
  unfold po
  rw [co_polarProjection]
  unfold PolarProjectionCoeff
  rw [if_neg (by omega), zero_add, tsum_eq_single p (fun q hq => by rw [LtL_L2A_key D p hp, if_neg hq, map_zero, mul_zero]),
    LtL_L2A_key D p hp, if_pos rfl, map_one, mul_one]
  rfl

theorem co_polarProjection_zero_zero (x : K) : L.co (PolarProjection D L ι hι x) 0 0 = L.co x 0 0 := by
  rw [co_polarProjection]; unfold PolarProjectionCoeff; simp [(D.ec _).2.1]

theorem polarProjection_idem (x : K) : PolarProjection D L ι hι (PolarProjection D L ι hι x) = PolarProjection D L ι hι x :=
  laurent_ext_coeff L fun j n => by
    rw [co_polarProjection, co_polarProjection]
    unfold PolarProjectionCoeff
    rw [co_polarProjection_zero_zero]
    congr 1
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ D.Γ
    · rw [(D.ec p).1 hp]; simp
    · rw [po_coeff_projection_eq_of_not_mem D L ι hι x p hp]
end A
end PadicSections.G.LocalCurveModels

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.PowerFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem nf_dec (x : X.Q) (k : ℕ) {z : X.Q} (hz : z ∈ (Subgroup.zpowers x).topologicalClosure) :
    ∃ j : ℕ, (x ^ j)⁻¹ * z ∈ nfC x k := by
  have : ((Subgroup.zpowers x).topologicalClosure : Set X.Q) ⊆
      ⋃ j ∈ Finset.range (p ^ k), (fun z => (x ^ j)⁻¹ * z) ⁻¹' (nfC x k : Set X.Q) := by
    rw [Subgroup.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_biUnion_finset fun j _ => (isClosed_powerFiltration x k).preimage (continuous_const.mul continuous_id))
    intro y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have P0 : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos
    have e0 := Int.emod_nonneg n P0.ne'
    have e1 := Int.emod_lt_of_pos n P0
    have e2 := Int.toNat_of_nonneg e0
    refine Set.mem_iUnion₂.2 ⟨(n % ((p ^ k : ℕ) : ℤ)).toNat, Finset.mem_range.2 (by omega), ?_⟩
    show (x ^ (n % ((p ^ k : ℕ) : ℤ)).toNat)⁻¹ * x ^ n ∈ nfC x k
    rw [← zpow_natCast, e2]
    rw [show (x ^ (n % ((p ^ k : ℕ) : ℤ)))⁻¹ * x ^ n = (x ^ p ^ k) ^ (n / ((p ^ k : ℕ) : ℤ)) by
      rw [inv_mul_eq_iff_eq_mul, ← zpow_natCast x (p ^ k), ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]]
    exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)
  obtain ⟨j, -, h⟩ := Set.mem_iUnion₂.1 (this hz)
  exact ⟨j, h⟩

theorem exists_pow_pow_mem_openNormalSubgroup (N : OpenNormalSubgroup X.Q) (y : X.Q) : ∃ r : ℕ, y ^ p ^ r ∈ N.toSubgroup := by
  obtain ⟨r, h⟩ := X.pro N.toSubgroup N.isOpen N.isNormal'
  refine ⟨r, (QuotientGroup.eq_one_iff _).1 ?_⟩
  rw [QuotientGroup.mk_pow, ← h]
  exact pow_card_eq_one'

theorem nf_sep {z : X.Q} {W : Set X.Q} (o : IsOpen W) (h : z ∈ W) :
    ∃ N : OpenNormalSubgroup X.Q, ∀ g ∈ N.toSubgroup, z * g ∈ W :=
  let ⟨N, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const.mul continuous_id))
    (show z * 1 ∈ W by rwa [mul_one])
  ⟨N, fun _ m => s m⟩

theorem nf_nat {y : X.Q} {T : Set X.Q} (c : IsClosed T) (h : ∀ t : ℕ, y ^ t ∈ T) :
    ((Subgroup.zpowers y).topologicalClosure : Set X.Q) ⊆ T := by
  rw [Subgroup.topologicalClosure_coe]
  refine closure_minimal ?_ c
  intro w hw
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
  by_contra hn
  obtain ⟨N, hN⟩ := nf_sep c.isOpen_compl hn
  obtain ⟨r, hr⟩ := exists_pow_pow_mem_openNormalSubgroup N y
  have h1 : (1 : ℤ) ≤ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : (0 : ℤ) ≤ n + ((p ^ r * n.natAbs : ℕ) : ℤ) := by
    push_cast at h1 ⊢
    nlinarith [neg_abs_le n, abs_nonneg n, mul_nonneg (sub_nonneg.2 h1) (abs_nonneg n)]
  refine hN _ (N.toSubgroup.pow_mem hr n.natAbs) ?_
  have : y ^ n * (y ^ p ^ r) ^ n.natAbs = y ^ (n + ((p ^ r * n.natAbs : ℕ) : ℤ)) := by
    rw [zpow_add, ← pow_mul, zpow_natCast]
  rw [this, ← Int.toNat_of_nonneg e, zpow_natCast]
  exact h _

end ProPGrothendieck.SurfaceGroupOuterActions

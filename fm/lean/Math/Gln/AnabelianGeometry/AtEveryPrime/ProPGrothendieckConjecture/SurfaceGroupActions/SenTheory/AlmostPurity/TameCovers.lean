import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.TameCovers
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

theorem root_mem_of_pow_eq_tau_zero_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) (c : AnnulusChart X) {t : X.Ω} {n : ℕ} (n0 : n ≠ 0) (h : t ^ n = c.τ 0) : t ∈ c.UnramifiedElements := fun V m s hs e => by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  have k : t ∈ V := bas_mem_of_pow n0 (h ▸ m.2.1)
  have g := ev_smul_apply_of_fixes_c m.1 b k
  have r := (apply_mem_smul_valuationSubring_iff (s := s)).2 k
  rw [e] at g r
  refine bas_eq_of_pow_atEveryPrime ev hp m.1 r k n0 (by rw [← map_pow, h, a]) g fun z => m.2.2.2 ?_
  rw [← h, place_ev_pow m.1 k, z, zero_pow n0]; rfl

theorem exists_apply_tau_eq_of_pow_eq_of_not_dvd_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (ku : KummerTowerGroupAtEveryPrime) (hp : 2 ≤ p) {c c' : AnnulusChart X} {e : ℕ} (he : ¬ p ∣ e) (A : ∀ m, c'.τ m ^ e = c.τ m) {x : X.Ω} (hx : x ^ e = c.τ 0) :
    ∃ s ∈ c.H, s (c'.τ 0) = x := by
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  have P : ∀ y : X.Ω, y ^ e = c.τ 0 → ∃ V ∈ X.PP y {1}, V ∈ X.PP (c.τ 0) {1} := fun y h => by
    obtain ⟨V, m⟩ := (((ev p X hp).2 y fun k => c.tr (h ▸ k.pow e)).2.1 1).1
    exact ⟨V, m, m.1, h ▸ pow_mem m.2.1 e, by rw [← h, place_ev_pow m.1 m.2.1, show X.ev V y = 1 from m.2.2, one_pow]; rfl⟩
  obtain ⟨V, v, v'⟩ := P _ (A 0)
  obtain ⟨W, w, w'⟩ := P _ hx
  obtain ⟨s, hs, rfl⟩ := (((ev p X hp).2 _ c.tr).2.1 1).2 V v' W w'
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  have sx : s (c'.τ 0) = x := bas_eq_of_pow_atEveryPrime ev hp w.1 (apply_mem_smul_valuationSubring_iff.2 v.2.1) w.2.1 e0 (by rw [← map_pow, A, a, hx])
    ((ev_smul_apply_of_fixes_c v.1 b v.2.1).trans (v.2.2.trans w.2.2.symm)) (by rw [show X.ev (s • V) x = 1 from w.2.2]; exact one_ne_zero)
  obtain ⟨f, hf⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he)) : IsUnit (e : ℤ_[p])).exists_left_inv
  obtain ⟨u, ⟨u1, u2⟩, hu⟩ := (ku p X hp c').2.2.1 (-c.κ s * f)
  refine ⟨s * u, tower_Hg_le_H c ((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).2 ⟨fun m => ?_, mul_mem (mem_Fx_Cs_iff.2 b) u2⟩), by rw [AlgEquiv.mul_apply, mem_chartGroup_iff_fixes_coord.1 u1, sx]⟩
  have k1 := ((ku p X hp c).1 s (mem_chartGroup_iff_fixes_coord.2 a)).1 m
  have k2 := congrArg (· ^ e) (((ku p X hp c').1 u u1).1 m)
  simp only [mul_pow, ← map_pow, A] at k2
  rw [AlgEquiv.mul_apply, k2, map_mul, b, k1, ← mul_assoc, ← map_pow, ← map_mul, ← pow_mul, ← pow_add, ((X.ep m).1.pow_eq_one_iff_dvd _).2, map_one, one_mul]
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← map_natCast (PadicInt.toZModPow m) e, ← map_mul, ← map_add, hu, mul_assoc, hf]
  simp

theorem tameCover_ab_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime → AbhyankarTameRootsAtEveryPrime := fun ev ku _ _ p _ X hp c S hO hS => by
  have geo : ∀ (d : AnnulusChart X) m, d.GeometricTowerGroup ≤ X.PointwiseFixingSubgroup (insert (d.τ m) X.ConstantField₃) := fun d m => Fx_le_Fx_of_subset (Set.insert_subset (.inl ⟨m, rfl⟩) Set.subset_union_right)
  by_cases z : c.ϖ = 0
  swap
  · refine ⟨1, c, (Fact.out : p.Prime).not_dvd_one, fun m => pow_one _, rfl, rfl, rfl, fun V m s hs e => mem_Fx_iff_forall_apply_eq.2 fun x k => hO k V ⟨m.1, m.2.1, m.2.2, fun o => z ?_⟩ s (geo c 0 hs) e,
      Subgroup.relIndex_self _, tau_mem_unramified_atEveryPrime ev hp⟩
    have := m.2.2.1
    rwa [show X.ev V (c.τ 0) = 0 from o, norm_zero, norm_le_zero_iff] at this
  obtain ⟨N, N0, hN⟩ := ab_fix c hS
  obtain ⟨r, e, he, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 p (Fact.out : p.Prime).ne_one
  have e0 : e ≠ 0 := right_ne_zero_of_mul N0
  obtain ⟨d, d0, dg, A, B⟩ := ab_tower c z he
  have Z : ∀ x, x ∈ d.Z ↔ x ^ e ∈ c.Z := fun x => by
    simp only [AnnulusChart.Z, Set.mem_ofPred_eq, z, d0, dg, norm_zero, norm_nonneg, true_and, expand_aeval, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg x) e0]
  have Y : d.Y = c.Y := by rw [AnnulusChart.Y, AnnulusChart.Y, ← A, places_over_eq_places_over_pow e0 Z]
  have Y0 : d.Y0 = c.Y0 := by rw [AnnulusChart.Y0, AnnulusChart.Y0, ← A]; exact places_over_eq_places_over_pow e0 fun x => by simp [Z, e0]
  have R : ∀ m, d.τ m ^ (p ^ m * e) = c.τ 0 := fun m => by rw [pow_mul, tau_pow_prime_pow_eq_tau_zero, A]
  have O : ∀ m, d.τ m ∈ c.UnramifiedElements := fun m => root_mem_of_pow_eq_tau_zero_atEveryPrime ev hp c (mul_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero) e0) (R m)
  have D : ∀ (s : X.Au) m, s (d.τ m) = d.τ m → s (c.τ m) = c.τ m := fun s m h => by rw [← A, map_pow, h]
  have G : X.PointwiseFixingSubgroup (insert (d.τ 0) X.ConstantField₃) ≤ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) := fun s h => mem_Fx_insert_Cs_iff.2 ((mem_Fx_insert_Cs_iff.1 h).imp_left (D s 0))
  refine ⟨e, d, he, A, Y, Y0, Set.ext fun f => ⟨fun h V m s hs k => h V (Y0 ▸ m) s (mem_Fx_insert_Cs_iff.2 ⟨O 0 V m s hs k, (mem_Fx_insert_Cs_iff.1 hs).2⟩) k,
    fun h V m s hs k => h V (Y0 ▸ m) s (G hs) k⟩, fun V m s hs k => ?_, ?_, O⟩
  · rw [Y] at m
    by_cases o : X.ev V (c.τ 0) = 0
    · exact hN _ (R r) V ⟨m.1, m.2.1, o⟩ s (geo d r hs) k
    · exact mem_Fx_iff_forall_apply_eq.2 fun x a => hO a V ⟨m.1, m.2.1, m.2.2, o⟩ s (G (geo d 0 hs)) k
  · have : d.H.subgroupOf c.H = MulAction.stabilizer c.H (d.τ 0) := by
      ext s
      have := (mem_H_iff_fixes_tau_and_chi_eq_one c).1 s.2
      rw [Subgroup.mem_subgroupOf, mem_H_iff_fixes_tau_and_chi_eq_one]
      exact ⟨fun h => h.1 0, fun h => ⟨B s h this.1, this.2⟩⟩
    rw [Subgroup.relIndex, this, MulAction.index_stabilizer, ← ab_card (tower_tau_ne_zero c 0) e0]
    congr 1; ext x
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨s, rfl⟩
      change s.1 (d.τ 0) ^ e = c.τ 0
      rw [← map_pow, A, ((mem_H_iff_fixes_tau_and_chi_eq_one c).1 s.2).1]
    · obtain ⟨s, a, b⟩ := exists_apply_tau_eq_of_pow_eq_of_not_dvd_atEveryPrime ev ku hp he A h
      exact ⟨⟨s, a⟩, b⟩

end ProPGrothendieck.SenTheoryCharts

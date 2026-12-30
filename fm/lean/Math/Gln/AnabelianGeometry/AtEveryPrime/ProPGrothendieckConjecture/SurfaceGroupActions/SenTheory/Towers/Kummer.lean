import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)

theorem exists_kummerCocycle_eq_and_res_eq_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) (a : ℤ_[p]) (σ : padicAbsGaloisGroup p) : ∃ s ∈ c.G, c.κ s = a ∧ X.res s = σ := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp c.tr (mem_adjoin_simple_self ℚ_[p] (c.τ 0))
  obtain ⟨g, h⟩ := exists_algEquiv_forall_of_forall_le (F := ℚ_[p]⟮c.τ 0⟯) (fun k x y => x = c.τ k ∧ y = X.c (rootOfUnityPadicPow X k a) * c.τ k ∨ ∃ b, x = X.c b ∧ y = X.c (σ b)) fun m => by
    obtain ⟨s, h1, h2⟩ := exists_aut_scaling_transcendental_lift (tau_transcendental_Qb c m) σ (rootOfUnityPadicPow_ne (X := X) m a)
    have k : ∀ k ≤ m, s (c.τ k) = X.c (rootOfUnityPadicPow X k a) * c.τ k := fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [← tau_add_pow_prime_pow_eq_tau c k j, ← rootOfUnityPadicPow_down k j, map_pow, h1, mul_pow, map_pow]
    have z : s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮c.τ 0⟯ := by
      have := (X.ep 0).1.pow_eq_one
      rw [pow_zero, pow_one] at this
      rw [Fx_adjoin_eq, mem_Fx_singleton_iff, k 0 m.zero_le, rootOfUnityPadicPow, this, one_pow, map_one, one_mul]
    refine ⟨(galEquivFixingSubgroup _).symm ⟨s, z⟩, fun i hi x y r => ?_⟩
    rw [← galEquivFixingSubgroup_apply, MulEquiv.apply_symm_apply]
    rcases r with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    exacts [k i hi, h2 b]
  refine ⟨galEquivFixingSubgroup _ g, (Fx_adjoin_eq (X := X) {c.τ 0}).le (galEquivFixingSubgroup _ g).2, kummerCocycle_unique c <| (Km_iff_apply_tau_eq_rootOfUnity_mul c).2 fun m => h m _ _ (.inl ⟨rfl, rfl⟩), AlgEquiv.ext fun b => X.c.injective ?_⟩
  rw [c_res_eq_apply_c]; exact h 0 _ _ (.inr ⟨b, rfl, rfl⟩)

theorem exists_kummerCocycle_cyclotomicChar_open_image_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) {S : Set X.Ω} (hS : S.Finite) :
    ∃ m : ℕ, ∀ a b : ℤ_[p], ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup S, c.κ s = p ^ m * a ∧ (X.χ s : ℤ_[p]) = 1 + p ^ m * b ∧ (b = 0 → s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) := by
  obtain ⟨n, n0, hn⟩ : ∃ n ≠ 0, ∀ s ∈ c.G, s ^ n ∈ c.G ⊓ X.PointwiseFixingSubgroup S := ⟨_, Nat.factorial_ne_zero _, fun s hs => ⟨pow_mem hs _,
    Subgroup.pow_mem_of_index_ne_zero_of_dvd (finiteIndex_Fx_subgroupOf_atEveryPrime ev hp c.tr (le_refl c.G) hS).index_ne_zero ⟨s, hs⟩ fun _ => Nat.dvd_factorial⟩⟩
  obtain ⟨m, ⟨d, hd⟩, hm⟩ := exists_unit_pow_eq_one_add_prime_pow_mul (p := p) n0
  refine ⟨m, fun a b => ?_⟩
  obtain ⟨t, tG, tk, tr⟩ := exists_kummerCocycle_eq_and_res_eq_atEveryPrime c ev hp (d * a) 1
  have tc := pow_mem (res_eq_one_iff_fixes_Cs.1 tr) n
  have k : c.κ (t ^ n) = p ^ m * a := by rw [kummerCocycle_pow c tG (chi_eq_one_of_mem_Fx_Cs (res_eq_one_iff_fixes_Cs.1 tr)), tk, hd, mul_assoc]
  by_cases b0 : b = 0
  · exact ⟨_, hn t tG, k, by rw [chi_eq_one_of_mem_Fx_Cs tc]; simp [b0], fun _ => tc⟩
  obtain ⟨u, hu⟩ := hm b
  obtain ⟨σ, rfl⟩ := padicCyclotomicChar_surjective X u
  obtain ⟨s, sG, sk, rfl⟩ := exists_kummerCocycle_eq_and_res_eq_atEveryPrime c ev hp 0 σ
  have z : c.κ (s ^ n) = 0 := (kummerCocycle_eq_zero_iff c (pow_mem sG n)).2 fun i => mem_Fx_singleton_iff.1 (pow_mem (mem_Fx_singleton_iff.2 ((kummerCocycle_eq_zero_iff c sG).1 sk i)) n)
  refine ⟨_, mul_mem (hn t tG) (hn s sG), by rw [kummer_kappa_mul c (pow_mem tG n) (pow_mem sG n), z, k, mul_zero, add_zero], ?_, fun h => absurd h b0⟩
  rw [map_mul, chi_eq_one_of_mem_Fx_Cs tc, one_mul, map_pow, Units.val_pow_eq_pow_val]; exact hu

end

theorem kummerTowerGroup_of_evaluation_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime := by
  intro ev p _ X hp c
  refine ⟨fun s hs => ⟨kummerCocycle_spec c hs, by rw [mem_H_iff_fixes_tau_and_chi_eq_one, kummerCocycle_eq_zero_iff c hs], fun _ => smul_mem_Y_of_mem_G hs, fun _ => kummer_kappa_mul c hs⟩, fun S hS => ⟨?_, exists_kummerCocycle_cyclotomicChar_open_image_atEveryPrime c ev hp hS⟩, fun a => ?_, exists_chart_levelShift c⟩
  · obtain ⟨T, a, b, d, e⟩ := exists_finite_superset_stable_Fx_singleton_atEveryPrime ev hp c.tr hS
    refine ⟨T, a, ⟨b, d⟩, fun h y hy => ?_⟩
    obtain ⟨s, hs, x, hx, rfl⟩ := e y hy
    exact apply_mem_Om_of_mem_G₂ c hs (h hx)
  · obtain ⟨s, h, k, r⟩ := exists_kummerCocycle_eq_and_res_eq_atEveryPrime c ev hp a 1
    exact ⟨s, ⟨h, res_eq_one_iff_fixes_Cs.1 r⟩, k⟩

theorem ku_of_ev_cy_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CyclotomicTowerNormsAtEveryPrime → KummerTowerGroupAtEveryPrime := fun ev _ => kummerTowerGroup_of_evaluation_atEveryPrime ev

end ProPGrothendieck.SenTheoryCharts

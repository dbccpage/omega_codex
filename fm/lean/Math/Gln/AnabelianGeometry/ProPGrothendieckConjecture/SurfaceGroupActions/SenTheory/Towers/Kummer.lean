import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.LevelShift

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
theorem Km_iff_apply_tau_eq_rootOfUnity_mul {s : X.Au} {a : ℤ_[p]} : X.Km c.τ s a ↔ ∀ m, s (c.τ m) = X.c (rootOfUnityPadicPow X m a) * c.τ m := by simp only [ClosedCurveField.Km, rootOfUnityPadicPow, map_pow]
theorem kummerCocycle_unique {s : X.Au} {a : ℤ_[p]} (h : X.Km c.τ s a) : c.κ s = a := rootOfUnityPadicPow_inj (X := X) fun m =>
  X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c m) (((Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (Classical.epsilon_spec ⟨a, h⟩) m).symm.trans ((Km_iff_apply_tau_eq_rootOfUnity_mul c).1 h m)))
theorem kummerCocycle_spec {s : X.Au} (hs : s ∈ c.G) : X.Km c.τ s (c.κ s) := by
  choose f _ hf using exists_apply_tau_eq_zeta_pow_mul c hs
  have pr := fun m => (X.ep m).1.map_of_injective X.c.injective
  have d : ∀ i, (p : ℤ) ^ i ∣ (f (i + 1) : ℤ) - f i := fun i => by
    have := congrArg (· ^ p) (hf (i + 1))
    simp only [← map_pow, mul_pow, c.rt, hf i] at this
    rw [pow_right_comm, (X.ep i).2, mul_left_inj' (tower_tau_ne_zero c i), map_pow, map_pow, primitiveRoot_pow_eq_pow_iff_zmod₃ (pr i) (prime_pow_ne_zero₂ i), ZMod.natCast_eq_natCast_iff] at this
    exact_mod_cast this.dvd
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], ∀ m, PadicInt.toZModPow m a = (f m : ℤ) := ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => f i) p d⟩
  refine Classical.epsilon_spec (p := X.Km c.τ s) ⟨a, fun m => ?_⟩
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  rw [ha, hf, mul_left_inj' (tower_tau_ne_zero c m), primitiveRoot_pow_eq_pow_iff_zmod₃ (pr m) (prime_pow_ne_zero₂ m)]
  simp
theorem kummer_kappa_mul {s t : X.Au} (hs : s ∈ c.G) (ht : t ∈ c.G) : c.κ (s * t) = c.κ s + X.χ s * c.κ t := kummerCocycle_unique c <| (Km_iff_apply_tau_eq_rootOfUnity_mul c).2 fun m => by
  rw [AlgEquiv.mul_apply, (Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c ht), map_mul, (Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c hs), ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
theorem kummerCocycle_eq_zero_iff {s : X.Au} (hs : s ∈ c.G) : c.κ s = 0 ↔ ∀ m, s (c.τ m) = c.τ m :=
  ⟨fun h m => by rw [(Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c hs), h, rootOfUnityPadicPow_zero, map_one, one_mul], fun h => kummerCocycle_unique c <| (Km_iff_apply_tau_eq_rootOfUnity_mul c).2 fun m => by rw [h, rootOfUnityPadicPow_zero, map_one, one_mul]⟩
theorem kummerCocycle_pow {s : X.Au} (hs : s ∈ c.G) (h : X.χ s = 1) (n : ℕ) : c.κ (s ^ n) = n * c.κ s := by
  induction n with
  | zero => simpa using (kummerCocycle_eq_zero_iff c (one_mem _)).2 fun _ => rfl
  | succ n ih => rw [pow_succ', kummer_kappa_mul c hs (pow_mem hs n), ih, h]; push_cast; ring
theorem exists_kummerCocycle_eq_and_res_eq (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (a : ℤ_[p]) (σ : padicAbsGaloisGroup p) : ∃ s ∈ c.G, c.κ s = a ∧ X.res s = σ := by
  have := isGalois_intermediateField_of_mem ev hp c.tr (mem_adjoin_simple_self ℚ_[p] (c.τ 0))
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
theorem apply_mem_Om_of_mem_G₂ {g : X.Au} (hg : g ∈ c.G) {f : X.Ω} (h : f ∈ c.UnramifiedElements) : g f ∈ c.UnramifiedElements := fun V m s hs k => by
  rw [mem_Fx_insert_iff, ← mem_chartGroup_iff_fixes_coord] at hs
  have := h _ (smul_mem_Y0_of_mem_G (inv_mem hg) m) (g⁻¹ * s * g) (mem_Fx_insert_iff.2 ⟨mem_chartGroup_iff_fixes_coord.1 (mul_mem (mul_mem (inv_mem hg) hs.1) hg), Fx_Cs_normal.conj_mem' _ hs.2 _⟩)
    (by rw [mul_smul, mul_smul, smul_inv_smul, k])
  simpa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] using this
theorem exists_kummerCocycle_cyclotomicChar_open_image (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {S : Set X.Ω} (hS : S.Finite) :
    ∃ m : ℕ, ∀ a b : ℤ_[p], ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup S, c.κ s = p ^ m * a ∧ (X.χ s : ℤ_[p]) = 1 + p ^ m * b ∧ (b = 0 → s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) := by
  obtain ⟨n, n0, hn⟩ : ∃ n ≠ 0, ∀ s ∈ c.G, s ^ n ∈ c.G ⊓ X.PointwiseFixingSubgroup S := ⟨_, Nat.factorial_ne_zero _, fun s hs => ⟨pow_mem hs _,
    Subgroup.pow_mem_of_index_ne_zero_of_dvd (finiteIndex_Fx_subgroupOf ev hp c.tr (le_refl c.G) hS).index_ne_zero ⟨s, hs⟩ fun _ => Nat.dvd_factorial⟩⟩
  obtain ⟨m, ⟨d, hd⟩, hm⟩ := exists_unit_pow_eq_one_add_prime_pow_mul (p := p) n0
  refine ⟨m, fun a b => ?_⟩
  obtain ⟨t, tG, tk, tr⟩ := exists_kummerCocycle_eq_and_res_eq c ev hp (d * a) 1
  have tc := pow_mem (res_eq_one_iff_fixes_Cs.1 tr) n
  have k : c.κ (t ^ n) = p ^ m * a := by rw [kummerCocycle_pow c tG (chi_eq_one_of_mem_Fx_Cs (res_eq_one_iff_fixes_Cs.1 tr)), tk, hd, mul_assoc]
  by_cases b0 : b = 0
  · exact ⟨_, hn t tG, k, by rw [chi_eq_one_of_mem_Fx_Cs tc]; simp [b0], fun _ => tc⟩
  obtain ⟨u, hu⟩ := hm b
  obtain ⟨σ, rfl⟩ := padicCyclotomicChar_surjective X u
  obtain ⟨s, sG, sk, rfl⟩ := exists_kummerCocycle_eq_and_res_eq c ev hp 0 σ
  have z : c.κ (s ^ n) = 0 := (kummerCocycle_eq_zero_iff c (pow_mem sG n)).2 fun i => mem_Fx_singleton_iff.1 (pow_mem (mem_Fx_singleton_iff.2 ((kummerCocycle_eq_zero_iff c sG).1 sk i)) n)
  refine ⟨_, mul_mem (hn t tG) (hn s sG), by rw [kummer_kappa_mul c (pow_mem tG n) (pow_mem sG n), z, k, mul_zero, add_zero], ?_, fun h => absurd h b0⟩
  rw [map_mul, chi_eq_one_of_mem_Fx_Cs tc, one_mul, map_pow, Units.val_pow_eq_pow_val]; exact hu
end
theorem kummerTowerGroup_of_evaluation : PlaceValuesAndConjugacy → KummerTowerGroup := by
  intro ev p _ X hp c
  refine ⟨fun s hs => ⟨kummerCocycle_spec c hs, by rw [mem_H_iff_fixes_tau_and_chi_eq_one, kummerCocycle_eq_zero_iff c hs], fun _ => smul_mem_Y_of_mem_G hs, fun _ => kummer_kappa_mul c hs⟩, fun S hS => ⟨?_, exists_kummerCocycle_cyclotomicChar_open_image c ev hp hS⟩, fun a => ?_, exists_chart_levelShift c⟩
  · obtain ⟨T, a, b, d, e⟩ := exists_finite_superset_stable_Fx_singleton ev hp c.tr hS
    refine ⟨T, a, ⟨b, d⟩, fun h y hy => ?_⟩
    obtain ⟨s, hs, x, hx, rfl⟩ := e y hy
    exact apply_mem_Om_of_mem_G₂ c hs (h hx)
  · obtain ⟨s, h, k, r⟩ := exists_kummerCocycle_eq_and_res_eq c ev hp a 1
    exact ⟨s, ⟨h, res_eq_one_iff_fixes_Cs.1 r⟩, k⟩
theorem ku_of_ev_cy : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup := fun ev _ => kummerTowerGroup_of_evaluation ev
end ProPGrothendieck.SenTheoryCharts

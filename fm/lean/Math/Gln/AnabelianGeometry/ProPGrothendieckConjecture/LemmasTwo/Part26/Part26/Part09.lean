import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
variable {K M : Type} [Field K] [Field M] [Algebra K M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v)
theorem th_dec [Finite (M ≃ₐ[K] M)] {σ : M ≃ₐ[K] M} (h : ∀ a, σ a ∈ thW hv ↔ a ∈ thW hv) : σ ∈ thD K v := by
  have L : ∀ x y, v x < v y → v (σ x) < v (σ y) := fun x y lt => by
    by_contra q
    rw [not_lt] at q
    rcases eq_or_ne x 0 with rfl | x0
    · rw [map_zero, map_zero] at q
      have : y = 0 := (map_eq_zero σ).1 (v.eq_zero.1 (le_antisymm q (v.nonneg _)))
      rw [this] at lt; exact lt_irrefl _ lt
    · have m : σ (y / x) ∈ thW hv := show v (σ (y / x)) ≤ 1 by
        rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ q (v.nonneg _)
      have m' : v (y / x) ≤ 1 := (h _).1 m
      rw [map_div₀, div_le_one (v.pos x0)] at m'
      exact m'.not_gt lt
  have n0 := orderOf_pos σ
  intro a
  have st : ∀ k : ℕ, (σ ^ (k + 1)) a = σ ((σ ^ k) a) := fun k => by rw [pow_succ']; rfl
  rcases lt_trichotomy (v (σ a)) (v a) with lt | eq | lt
  · have A : ∀ k : ℕ, v ((σ ^ (k + 1)) a) < v ((σ ^ k) a) := fun k => k.rec (by simpa using lt) fun k ih => by
      have := L _ _ ih; rwa [← st, ← st] at this
    exact absurd (strictAnti_nat_of_succ_lt (f := fun k : ℕ => v ((σ ^ k) a)) A n0) (by simp)
  · exact eq
  · have A : ∀ k : ℕ, v ((σ ^ k) a) < v ((σ ^ (k + 1)) a) := fun k => k.rec (by simpa using lt) fun k ih => by
      have := L _ _ ih; rwa [← st, ← st] at this
    exact absurd (strictMono_nat_of_lt_succ (f := fun k : ℕ => v ((σ ^ k) a)) A n0) (by simp)
theorem exists_abv_pow_prime_pow_eq_of_inertia_near_fixed (df : DecompositionFieldImmediate) [FiniteDimensional K M] [IsGalois K M] {p : ℕ} [Fact p.Prime] (vp : v (p : M) < 1) {π : M} (π0 : π ≠ 0)
    (h : ∀ η ∈ thI K hv, v (η.1 π - π) < v π) : ∃ (k : ℕ) (g : K), v π ^ p ^ k = v (algebraMap K M g) := by
  obtain ⟨a, e, ha⟩ := hilbert90_exists_abv_eq_decomposition_near_fixed hv π0 h
  obtain ⟨s, z, fz, vz⟩ := sylow_exists_fixed_value_eq_pow_prime_pow hv vp ha
  have z0 : z ≠ 0 := fun q => (pow_pos (e ▸ v.pos π0) (p ^ s)).ne' (by rw [← vz, q, map_zero])
  obtain ⟨g, hg⟩ := df K M (thW hv) z z0 fun σ hσ => fz ⟨σ, th_dec hv hσ⟩
  exact ⟨s, g, by rw [← e, ← vz]; exact (th_eq hv (by rw [v.map_sub]; exact abv_lt_of_valuation_lt hv hg)).symm⟩
include hv in
theorem th_tor (df : DecompositionFieldImmediate) [FiniteDimensional K M] [IsGalois K M] {a : M} (a0 : a ≠ 0) : ∃ n ≠ 0, ∃ g : K, v a ^ n = v (algebraMap K M g) := by
  classical
  have := Fintype.ofFinite (thD K v)
  have e : v (∏ σ : thD K v, σ.1 a) = v a ^ Fintype.card (thD K v) := by
    rw [map_prod, Finset.prod_congr rfl fun σ _ => σ.2 a, Finset.prod_const, Finset.card_univ]
  obtain ⟨g, hg⟩ := df K M (thW hv) (∏ σ : thD K v, σ.1 a) (Finset.prod_ne_zero_iff.2 fun σ _ => (map_ne_zero _).2 a0) fun σ hσ => by
    rw [map_prod]; exact Equiv.prod_comp (Equiv.mulLeft (⟨σ, th_dec hv hσ⟩ : thD K v)) fun τ => τ.1 a
  exact ⟨_, Fintype.card_ne_zero, g, by rw [← e]; exact (th_eq hv (by rw [v.map_sub]; exact abv_lt_of_valuation_lt hv hg)).symm⟩
def thetaFrobeniusValues {π : M} (π0 : π ≠ 0) : thI K hv →* thW hv ⧸ thm hv where
  toFun η := thr hv (η.1.1 π / π)
  map_one' := by
    show thr hv (π / π) = 1
    rw [div_self π0, abv_residue_one]
  map_mul' η ζ := by
    have u : ∀ τ : thD K v, v (τ.1 π / π) = 1 := fun τ => by rw [map_div₀, τ.2, div_self (v.pos π0).ne']
    have n : η.1.1 π ≠ 0 := (map_ne_zero _).2 π0
    show thr hv (η.1.1 (ζ.1.1 π) / π) = thr hv (η.1.1 π / π) * thr hv (ζ.1.1 π / π)
    rw [← (abv_residue_eq_iff_sub_lt_one hv ((η.1.2 _).trans_le (u ζ.1).le) (u ζ.1).le).2 (η.2 _ (u ζ.1).le), ← th_rmul hv (u η.1).le ((η.1.2 _).trans_le (u ζ.1).le), map_div₀]
    congr 1
    field_simp
theorem abv_apply_pow_sub_lt_iff_inertia_character_pow_eq_one {π : M} (π0 : π ≠ 0) (η : thI K hv) (j : ℕ) : v (η.1.1 (π ^ j) - π ^ j) < v (π ^ j) ↔ thetaFrobeniusValues hv π0 η ^ j = 1 := by
  have u : v (η.1.1 π / π) = 1 := by rw [map_div₀, η.1.2, div_self (v.pos π0).ne']
  have p0 := v.pos (pow_ne_zero j π0)
  show _ ↔ thr hv (η.1.1 π / π) ^ j = 1
  rw [← th_rpow hv u.le, ← abv_residue_one hv, abv_residue_eq_iff_sub_lt_one hv (by rw [map_pow, u, one_pow]) (map_one v).le, div_pow, ← map_pow, div_sub_one (pow_ne_zero j π0), map_div₀, div_lt_one p0]
include hv in
theorem exists_prime_to_p_order_faithful_on_powers (df : DecompositionFieldImmediate) [FiniteDimensional K M] [IsGalois K M] {p : ℕ} [hp : Fact p.Prime] (vp : v (p : M) < 1) {π : M} (π0 : π ≠ 0) :
    ∃ θ : M ≃ₐ[K] M, (∀ a, v (θ a) = v a) ∧ (∀ a, v a ≤ 1 → v (θ a - a) < 1) ∧ (∃ m, ¬ p ∣ m ∧ θ ^ m = 1) ∧
      ∀ j : ℕ, v (θ (π ^ j) - π ^ j) < v (π ^ j) → ∃ (k : ℕ) (g : K), v (π ^ j) ^ p ^ k = v (algebraMap K M g) := by
  have : CharP (thW hv ⧸ thm hv) p := (CharP.charP_iff_prime_eq_zero hp.1).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (thm hv)), Ideal.Quotient.eq_zero_iff_mem]
    show v ((p : thW hv) : M) < 1
    simpa using vp)
  have : ExpChar (thW hv ⧸ thm hv) p := ExpChar.prime hp.1
  have : Finite (thetaFrobeniusValues hv π0 (K := K)).toHomUnits.range := Finite.of_surjective (thetaFrobeniusValues hv π0).toHomUnits.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  obtain ⟨⟨_, θ', rfl⟩, hg⟩ := IsCyclic.exists_generator (α := (thetaFrobeniusValues hv π0 (K := K)).toHomUnits.range)
  have gen : ∀ η, ∃ i : ℤ, (thetaFrobeniusValues hv π0).toHomUnits θ' ^ i = (thetaFrobeniusValues hv π0).toHomUnits η := fun η => by
    obtain ⟨i, e⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨_, η, rfl⟩)
    exact ⟨i, congrArg Subtype.val e⟩
  obtain ⟨s, m, pm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos θ').ne' p hp.1.ne_one
  refine ⟨(θ' ^ p ^ s).1.1, (θ' ^ p ^ s).1.2, (θ' ^ p ^ s).2, ⟨m, pm, ?_⟩, fun j h => ?_⟩
  · have : (θ' ^ p ^ s) ^ m = 1 := by rw [← pow_mul, ← e, pow_orderOf_eq_one]
    simpa using congrArg (fun x : thI K hv => x.1.1) this
  · rw [abv_apply_pow_sub_lt_iff_inertia_character_pow_eq_one hv π0, map_pow, ← pow_mul, ExpChar.pow_prime_pow_mul_eq_one_iff] at h
    refine exists_abv_pow_prime_pow_eq_of_inertia_near_fixed hv df vp (pow_ne_zero j π0) fun η m => ?_
    obtain ⟨i, e⟩ := gen ⟨η, m⟩
    refine (abv_apply_pow_sub_lt_iff_inertia_character_pow_eq_one hv π0 ⟨η, m⟩ j).2 ?_
    have k : (thetaFrobeniusValues hv π0).toHomUnits ⟨η, m⟩ ^ j = 1 := by
      rw [← e, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, show (thetaFrobeniusValues hv π0).toHomUnits θ' ^ j = 1 from Units.ext ((Units.val_pow_eq_pow_val _ _).trans h), one_zpow]
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val k)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z

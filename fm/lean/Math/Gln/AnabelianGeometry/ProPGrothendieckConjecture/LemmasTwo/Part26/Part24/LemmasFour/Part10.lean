import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.ThirdLemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)

theorem tw_rel {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {π m γ β ν ω : F} {a p : ℕ} (p0 : 0 < p) (vπ : 0 < v π) (πc : v π ≤ c)
    (vm : v m = 1) (E : isNearInDegree v ((v π)⁻¹ ^ a) c p ((π * γ) ^ p) (β ^ (p - 1) * ν)) (hB : v (π ^ a * β - m) ≤ c) (hC : v (ν - ω) ≤ v π * (v π)⁻¹ ^ a) (hω : v ω ≤ (v π)⁻¹ ^ a) :
    v ((π ^ a * (π * γ) / m) ^ p - π ^ a * ω / m) ≤ c := by
  have m0 : m ≠ 0 := fun o => by simp [o] at vm
  have ia : v π ^ a * (v π)⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ vπ.ne', one_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
  simp only [Nat.add_sub_cancel] at E
  have h1 : v ((π ^ a * (π * γ)) ^ (k + 1) - (π ^ a * β) ^ k * (π ^ a * ν)) ≤ c := by
    have e : (π ^ a * (π * γ)) ^ (k + 1) - (π ^ a * β) ^ k * (π ^ a * ν) = (π ^ a) ^ (k + 1) * ((π * γ) ^ (k + 1) - β ^ k * ν) := by ring
    rw [e, map_mul, map_pow, map_pow]
    calc (v π ^ a) ^ (k + 1) * v ((π * γ) ^ (k + 1) - β ^ k * ν) ≤ (v π ^ a) ^ (k + 1) * (c * ((v π)⁻¹ ^ a) ^ (k + 1)) := mul_le_mul_of_nonneg_left E.2.2 (by positivity)
      _ = c := by rw [mul_left_comm, ← mul_pow, ia, one_pow, mul_one]
  have EB : isNearInDegree v 1 c 1 (π ^ a * β) m := m2_of' na zero_le_one c1 (by simp [vm]) (by simpa using hB)
  have EC : isNearInDegree v 1 c 1 (π ^ a * ν) (π ^ a * ω) := m2_of' na zero_le_one c1 (by
      rw [map_mul, map_pow, one_pow, ← ia]; exact mul_le_mul_of_nonneg_left hω (by positivity)) (by
      rw [← mul_sub, map_mul, map_pow, one_pow, mul_one]
      calc v π ^ a * v (ν - ω) ≤ v π ^ a * (v π * (v π)⁻¹ ^ a) := mul_le_mul_of_nonneg_left hC (by positivity)
        _ = v π := by rw [mul_left_comm, ia, mul_one]
        _ ≤ c := πc)
  have h2 := (m2_mu na zero_le_one (isNearInDegree_pow na zero_le_one c0 EB k) EC).2.2
  rw [one_pow, mul_one] at h2
  have h3 : v ((π ^ a * (π * γ)) ^ (k + 1) - m ^ k * (π ^ a * ω)) ≤ c := by simpa using abv_add_le_of_le_of_le na h1 h2
  have e : (π ^ a * (π * γ) / m) ^ (k + 1) - π ^ a * ω / m = ((π ^ a * (π * γ)) ^ (k + 1) - m ^ k * (π ^ a * ω)) / m ^ (k + 1) := by
    rw [div_pow, sub_div, pow_succ m k, mul_div_mul_left _ _ (pow_ne_zero _ m0)]
  rwa [e, map_div₀, map_pow, vm, one_pow, div_one]

variable {p : ℕ} [hp : Fact p.Prime]

theorem tw_on {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {τ : G →* Multiplicative ℤ_[p]} (cτ : Continuous τ) {d : G} (hd : ¬ (p : ℤ_[p]) ∣ (τ d).toAdd) : ∃ u, τ u = ofAdd 1 := by
  have cl : IsClosed (Set.range fun x => (τ x).toAdd) := (isCompact_range (continuous_toAdd.comp cτ)).isClosed
  have un : IsUnit (τ d).toAdd := PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).eq_or_lt.resolve_right fun l => hd (PadicInt.norm_lt_one_iff_dvd _ |>.1 l))
  have all : ∀ x : ℤ_[p], x * (τ d).toAdd ∈ Set.range fun x => (τ x).toAdd := fun x =>
    PadicInt.denseRange_natCast.induction_on x (cl.preimage (continuous_mul_const _)) fun n => ⟨d ^ n, by simp⟩
  obtain ⟨η, hη⟩ := un.exists_left_inv
  obtain ⟨u, hu⟩ := all η
  exact ⟨u, toAdd.injective (by rw [toAdd_ofAdd, ← hη]; exact hu)⟩

variable {X : Fr p} {ζ : ℕ → Qb p}
theorem logDeriv_kummerRoot_mem_fixedField {O : Subgroup X.P} {e : O →* Multiplicative ℤ_[p]} {j : ℕ} {y : X.T.KK} (h : Km X.T ζ e j y) : X.D y / y ∈ fx (Qb p) X.T.af O := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
  have c0 : algebraMap (Qb p) X.T.KK (ζ j ^ (e ⟨d, o⟩).toAdd.appr j) ≠ 0 := fun q => h.1 (by
    have := h.2 ⟨d, o⟩
    rw [Algebra.smul_def, q, zero_mul] at this
    exact (map_eq_zero _).1 this)
  rw [map_div₀, ← H.derivation_action_comm₂, show X.T.af d y = _ from h.2 ⟨d, o⟩, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ c0]

theorem fixedField_towerAction_antitone {O O' : Subgroup X.P} (h : O ≤ O') : fx (Qb p) X.T.af O' ≤ fx (Qb p) X.T.af O := fun a m => (tower_mem_fixedField_iff X.T _ _).2 fun d o => (tower_mem_fixedField_iff X.T _ _).1 m d (h o)

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise

theorem exists_toZModPow_pow_eq_of_not_isOfFinOrder {p : ℕ} [Fact p.Prime] (v : ℤ_[p]ˣ) (hv : ¬ IsOfFinOrder v) :
    ∃ M : ℕ, 0 < M ∧ ∀ (u : ℤ_[p]ˣ) (k : ℕ), ∃ i : ℕ, PadicInt.toZModPow k ((v ^ i : ℤ_[p]ˣ) : ℤ_[p]) = PadicInt.toZModPow k ((u ^ M : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  set r := Nat.card (ZMod (p ^ 2))ˣ
  have hr : 0 < r := Nat.card_pos
  have h1 : ((v ^ r : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    have := pow_card_eq_one' (x := Units.map (PadicInt.toZModPow (p := p) 2).toMonoidHom v)
    rw [← map_pow] at this
    exact congrArg Units.val this
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h1
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_eq_zero] at hy
    exact hv (isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, Units.ext hy⟩)
  obtain ⟨a, c, hc⟩ : ∃ (a : ℕ) (c : ℤ_[p]ˣ), y = c * p ^ a := ⟨_, _, PadicInt.unitCoeff_spec y0⟩
  have e : ((v ^ r : ℤ_[p]ˣ) : ℤ_[p]) = 1 + p ^ (a + 2) * c := by
    rw [hc] at hy; linear_combination hy
  refine ⟨p ^ (a + 1) * (p - 1), Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt), fun u k => ?_⟩
  let θ := Units.map (PadicInt.toZModPow (p := p) (k + (a + 2))).toMonoidHom
  have hb : ¬ (p : ℤ) ∣ ((θ c : ZMod (p ^ (k + (a + 2)))).val : ℤ) := by
    rw [Int.natCast_dvd_natCast, ← hp.coprime_iff_not_dvd]
    exact ((Nat.coprime_pow_right_iff (by omega) _ _).1 (ZMod.val_coe_unit_coprime (θ c))).symm
  have ho := ZMod.orderOf_one_add_mul_prime_pow hp (a + 2) (by omega) (by nlinarith [hp.two_le]) _ hb k
  have ho' : orderOf (θ (v ^ r)) = p ^ k := by
    rw [← ho, ← orderOf_units]
    congr 1
    change PadicInt.toZModPow _ ((v ^ r : ℤ_[p]ˣ) : ℤ_[p]) = _
    rw [e]
    simp [θ]
  have hi := (Subgroup.zpowers (θ (v ^ r))).card_mul_index
  rw [Nat.card_zpowers, ho', Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    show (p ^ (k + (a + 2))).totient = _ from Nat.totient_prime_pow_succ hp (k + (a + 1)), pow_add p k (a + 1), mul_assoc] at hi
  have hi' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hi
  have hm := (Subgroup.zpowers (θ (v ^ r))).pow_index_mem (θ u)
  rw [hi', ← mem_powers_iff_mem_zpowers] at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨r * i, ?_⟩
  have h2 : θ (v ^ (r * i)) = θ (u ^ (p ^ (a + 1) * (p - 1))) := by rw [pow_mul, map_pow, map_pow θ u]; exact hi
  have h3 : PadicInt.toZModPow (k + (a + 2)) ((v ^ (r * i) : ℤ_[p]ˣ) : ℤ_[p]) =
    PadicInt.toZModPow (k + (a + 2)) ((u ^ (p ^ (a + 1) * (p - 1)) : ℤ_[p]ˣ) : ℤ_[p]) := congrArg Units.val h2
  rw [← PadicInt.cast_toZModPow k (k + (a + 2)) (by omega), ← PadicInt.cast_toZModPow k (k + (a + 2)) (by omega), h3]

theorem exists_character_eq_pow_of_isClosed {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (χ : G →* ℤ_[p]ˣ) (hχ : Continuous χ)
    (I : Subgroup G) (hI : IsClosed (I : Set G)) (h : ∃ g ∈ I, ¬ IsOfFinOrder (χ g)) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : ℤ_[p]ˣ, ∃ g ∈ I, χ g = u ^ M := by
  obtain ⟨g, hg, hv⟩ := h
  obtain ⟨M, hM, H⟩ := exists_toZModPow_pow_eq_of_not_isOfFinOrder _ hv
  refine ⟨M, hM, fun u => ?_⟩
  have hc : IsClosed ((fun g => (χ g : ℤ_[p])) '' I) := (hI.isCompact.image (Units.continuous_val.comp hχ)).isClosed
  have : ((u ^ M : ℤ_[p]ˣ) : ℤ_[p]) ∈ (fun g => (χ g : ℤ_[p])) '' I := by
    rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨i, hi⟩ := H u k
    refine ⟨_, ⟨g ^ i, pow_mem hg i, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((toZModPow_eq_iff_norm_sub_le₃ k _ _).1 ?_) hk
    rw [← hi, ← map_pow]
  obtain ⟨g, hg, e⟩ := this
  exact ⟨g, hg, Units.ext e⟩

theorem isClosed_inertia_absoluteGalois (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (w : Ideal (𝓞 Ω)) :
    IsClosed (w.inertia (Ω ≃ₐ[K] Ω) : Set (Ω ≃ₐ[K] Ω)) := by
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  haveI := gal_cont K Ω
  have : (w.inertia (Ω ≃ₐ[K] Ω) : Set (Ω ≃ₐ[K] Ω)) = ⋂ x : 𝓞 Ω, (fun g : Ω ≃ₐ[K] Ω => g • x) ⁻¹' {y | y - x ∈ w} := by
    ext g
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => (isClosed_discrete _).preimage (continuous_id.smul continuous_const)

theorem places_lemma_three_of_lemmas : LocalGaloisLemmaAtPrime → OpenSubgroupCocycleLemma := by
  intro hCI p _ K Ω _ _ _ _ _ U
  have hp : p.Prime := Fact.out
  have hχ : Continuous (cy p K Ω) := cyclotomicCharacter.continuous p K Ω
  have pm : ∀ w : Ideal (𝓞 Ω), (p : 𝓞 K) ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ↔ (p : 𝓞 Ω) ∈ w := fun w => by
    rw [Ideal.mem_comap, map_natCast]
  have key : ∀ v : Ideal (𝓞 K), ∃ M : ℕ, 0 < M ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v →
      ∀ u : ℤ_[p]ˣ, ∃ g ∈ w.inertia (Ω ≃ₐ[K] Ω), cy p K Ω g = u ^ M := by
    intro v
    by_cases h : ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v
    · obtain ⟨w₀, h1, h2, h3⟩ := h
      obtain ⟨M, hM, H⟩ := exists_character_eq_pow_of_isClosed _ hχ _ (isClosed_inertia_absoluteGalois K Ω w₀) (hCI p K Ω w₀ h1 h2)
      refine ⟨M, hM, fun w hw _ e u => ?_⟩
      obtain ⟨t, rfl⟩ := gal_trans K Ω w₀ w (h3.trans e.symm)
      obtain ⟨g, hg, hu⟩ := H u
      refine ⟨t * g * t⁻¹, ?_, by simp [hu]⟩
      rw [gal_inertia]
      exact ⟨g, hg, rfl⟩
    · exact ⟨1, one_pos, fun w h1 h2 h3 => (h ⟨w, h1, h2, h3⟩).elim⟩
  choose M hM H using key
  classical
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd (Ideal.span {(p : 𝓞 K)}) (by simpa using hp.ne_zero)
  obtain ⟨v₀, hv₀, hpv⟩ := gal_place K p
  obtain ⟨w₀, hw₀, rfl⟩ := gal_over K Ω v₀
  obtain ⟨g₀, -, hg₀⟩ := hCI p K Ω w₀ hw₀ ((pm _).1 hpv)
  haveI : U.toSubgroup.FiniteIndex := by
    haveI := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  let N := ∏ v : {v // v ∣ Ideal.span {(p : 𝓞 K)}}, M v.1
  have hN : 0 < N := Finset.prod_pos fun v _ => hM _
  refine ⟨(cy p K Ω g₀ ^ N) ^ U.toSubgroup.index.factorial, fun h => hg₀ ((h.of_pow (Nat.factorial_ne_zero _)).of_pow hN.ne'), fun w hw hpw => ?_⟩
  obtain ⟨t, ht⟩ : M (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) ∣ N :=
    Finset.dvd_prod_of_mem (fun v : {v // v ∣ Ideal.span {(p : 𝓞 K)}} => M v.1)
      (Finset.mem_univ ⟨_, Ideal.dvd_span_singleton.2 ((pm w).2 hpw)⟩)
  obtain ⟨g, hg, e⟩ := H _ w hw hpw rfl (cy p K Ω g₀ ^ t)
  refine ⟨g ^ U.toSubgroup.index.factorial, Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero g
    fun m h1 h2 => Nat.dvd_factorial h1 h2, pow_mem hg _, ?_⟩
  rw [map_pow, e, ht, mul_comm, pow_mul]
end ProPGrothendieck.MeasureValuedCocycles

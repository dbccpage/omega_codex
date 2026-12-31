import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count.Inertia
open Filter
open scoped NNReal

theorem exists_pow_mem_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {U : Subgroup G} (hU : IsOpen (U : Set G)) (g : G) :
    ∃ n, 0 < n ∧ g ^ n ∈ U := by
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨n, hn, -, h⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite g
  exact ⟨n, hn, h⟩

variable {k C : Type} [Field k] [Field C] [Algebra k C] {ν : Valuation C ℝ≥0}
  {σ τ φ : C ≃ₐ[k] C} {p q n : ℕ} {x y : C}

theorem valuation_pow_sub_pow_lt (hy : ν y ≤ 1) (h : ν (x - y) < 1) (n : ℕ) :
    ν (x ^ n - y ^ n) < 1 := by
  have hx : ν x ≤ 1 := by simpa using ν.map_add_le h.le hy
  exact ((Valuation.integer.integers ν).le_of_dvd
    (sub_dvd_pow_sub_pow (⟨x, hx⟩ : ν.integer) ⟨y, hy⟩ n)).trans_lt h

theorem commutator_apply_of_isOfFinOrder (σ τ : C ≃ₐ[k] C) (hx : IsOfFinOrder x) :
    (σ * τ * σ⁻¹ * τ⁻¹) x = x := by
  obtain ⟨y, rfl⟩ := (τ * σ).surjective x
  obtain ⟨n, hn, hy⟩ := hx.exists_pow_eq_one
  rw [← map_pow, map_eq_one_iff _ (AlgEquiv.injective _)] at hy
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi : σ y = y ^ i⟩ := map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq y hy)
  obtain ⟨j, hj : τ y = y ^ j⟩ := map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq y hy)
  rw [← AlgEquiv.mul_apply, show σ * τ * σ⁻¹ * τ⁻¹ * (τ * σ) = σ * τ by group]
  simp only [AlgEquiv.mul_apply, hi, hj, map_pow, pow_right_comm]

structure ActsByPower (ν : Valuation C ℝ≥0) (σ : C ≃ₐ[k] C) (q : ℕ) : Prop where
  valuation_eq : ∀ x, ν (σ x) = ν x
  sub_lt_one : ∀ x, ν x ≤ 1 → ν (σ x - x ^ q) < 1

theorem ActsByPower.pow (h : ActsByPower ν σ q) (n : ℕ) : ActsByPower ν (σ ^ n) (q ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ']
    refine ⟨fun x => (ih.valuation_eq _).trans (h.valuation_eq x), fun x hx => ?_⟩
    have := ν.map_add_lt ((ih.valuation_eq _).trans_lt (h.sub_lt_one x hx))
      (ih.sub_lt_one (x ^ q) (by simpa using pow_le_one' hx q))
    rwa [map_sub, sub_add_sub_cancel, ← pow_mul] at this

theorem ActsByPower.apply_eq_pow (h : ActsByPower ν σ q) (hn : ν n = 1) (hx : x ^ n = 1) :
    σ x = x ^ q := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hν : ν x = 1 := (pow_eq_one_iff_left hn0).1 (by rw [← map_pow, hx, map_one])
  have h0 : x ^ q ≠ 0 := pow_ne_zero _ (ν.ne_zero_iff.1 (by simp [hν]))
  have hu : ν (σ x / x ^ q - 1) < 1 := by simpa [div_sub_one h0, hν] using h.sub_lt_one x hν.le
  by_contra hne
  have hs := ν.map_sum_lt (s := Finset.range n) one_ne_zero
    fun i _ => valuation_pow_sub_pow_lt ν.map_one.le hu i
  rw [Finset.sum_sub_distrib, geom_sum_eq (mt eq_of_div_eq_one hne), div_pow, ← map_pow,
    pow_right_comm] at hs
  simp [hx, hn] at hs

theorem exists_actsByPower [Fact p.Prime] [IsGalois k C] [IsAlgClosed C]
    (hν : ∀ (σ : C ≃ₐ[k] C) x, ν (σ x) = ν x) (hp : ν p < 1)
    (hk : ∀ x ∈ Set.range (algebraMap k C), ν x ≤ 1 → ν (x ^ p - x) < 1) :
    ∃ φ : C ≃ₐ[k] C, ActsByPower ν φ p := by
  have : IsInvariantSubring (C ≃ₐ[k] C) ν.integer := ⟨fun σ x hx => (hν σ x).trans_le hx⟩
  let A := FixedPoints.subring ν.integer (C ≃ₐ[k] C)
  have : Algebra.IsInvariant A ν.integer (C ≃ₐ[k] C) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let _ : TopologicalSpace ν.integer := ⊥
  have : DiscreteTopology ν.integer := ⟨rfl⟩
  have : ContinuousSMul (C ≃ₐ[k] C) ν.integer := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => Subtype.ext h) (stabilizer_isOpen_of_isIntegral (K := k) x.1)
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal ν.integer, Q.IsPrime ∧ ∀ x, x ∈ Q ↔ ν x.1 < 1 :=
    ⟨_, (IsLocalRing.maximalIdeal.isMaximal ν.valuationSubring).isPrime,
      fun _ => Valuation.Integer.not_isUnit_iff_valuation_lt_one⟩
  have : CharP (ν.integer ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (Ideal.Quotient.eq_zero_iff_mem.2 ((hQ p).2 hp))
  have hp0 : 0 < p := Nat.Prime.pos Fact.out
  have : PerfectRing (ν.integer ⧸ Q) p := .ofSurjective _ _ <|
    Ideal.Quotient.mk_surjective.forall.2 fun ⟨x, (hx : ν x ≤ 1)⟩ => by
      obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hp0
      exact ⟨Ideal.Quotient.mk Q ⟨y, (pow_le_one_iff hp0.ne').1 (ν.map_pow y p ▸ hx)⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := C ≃ₐ[k] C)
    (Q.under A) Q <| .ofRingEquiv (f := frobeniusEquiv _ p) <|
      Ideal.Quotient.mk_surjective.forall.2 fun a => Ideal.Quotient.eq.2 <| (hQ (a.1 ^ p - a.1)).2 <|
        hk _ ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => congr($(a.2 σ).1)) a.1.2
  exact ⟨φ, hν φ, fun x hx => (hQ (φ.1 • ⟨x, hx⟩ - ⟨x, hx⟩ ^ p)).1
    (Ideal.Quotient.eq.1 congr($hφ (Ideal.Quotient.mk Q ⟨x, hx⟩)))⟩

variable (p k C) in
theorem exists_valuation_actsByPower [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsAlgClosure k C] : ∃ ν : Valuation C ℝ≥0, (∀ (σ : C ≃ₐ[k] C) x, ν (σ x) = ν x) ∧
      (∀ n : ℕ, ¬ p ∣ n → ν n = 1) ∧ ∃ (φ : C ≃ₐ[k] C) (f : ℕ), 0 < f ∧ ActsByPower ν φ (p ^ f) := by
  let _ : Algebra ℚ_[p] C := ((algebraMap k C).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k C := .of_algebraMap_eq' rfl
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  have : IsAlgClosure ℚ_[p] C := ⟨this, .trans _ k _⟩
  obtain ⟨ν, hν, hQ⟩ : ∃ ν : Valuation C ℝ≥0, (∀ (σ : C ≃ₐ[ℚ_[p]] C) x, ν (σ x) = ν x) ∧
      ∀ a : ℚ_[p], ν (algebraMap _ C a) = ‖a‖₊ := by
    let _ := spectralNorm.normedField ℚ_[p] C
    have : IsUltrametricDist C := .isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]))
    exact ⟨NormedField.valuation, fun σ x => NNReal.eq (spectralNorm_eq_of_equiv σ x).symm,
      fun a => NNReal.eq (spectralNorm_extends a)⟩
  have hN (n : ℕ) : ν n = ‖(n : ℚ_[p])‖₊ := by rw [← hQ, map_natCast (algebraMap _ C)]
  obtain ⟨φ, hφ⟩ := exists_actsByPower (p := p) hν ((hN p).trans_lt Padic.norm_p_lt_one) <| by
    rintro _ ⟨a, rfl⟩ ha
    obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], (b : ℚ_[p]) = a := ⟨⟨a, (hQ a).symm.trans_le ha⟩, rfl⟩
    rw [← map_pow, ← map_sub, hQ]
    have : b ^ p - b ∈ IsLocalRing.maximalIdeal ℤ_[p] := by simp [← PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits.1 this
  let ι := IsScalarTower.toAlgHom ℚ_[p] k C
  have : FiniteDimensional ℚ_[p] ι.fieldRange := ι.toLinearMap.finiteDimensional_range
  obtain ⟨f, hf, h⟩ := exists_pow_mem_of_isOpen ι.fieldRange.fixingSubgroup_isOpen φ
  exact ⟨ν, fun σ => hν (σ.restrictScalars _), fun n hn => (hN n).trans <| NNReal.eq <|
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hn),
    .ofRingEquiv (f := (φ ^ f).toRingEquiv) fun a => h ⟨_, a, rfl⟩, f, hf,
    (hφ.pow f).valuation_eq, (hφ.pow f).sub_lt_one⟩

open Polynomial in
theorem actsByPower_one [IsGalois k C] [IsAlgClosed C] (hφ : ActsByPower ν φ q) (hq : 1 < q)
    (hν : ∀ x, ν (τ x) = ν x) (hτ : ∀ ζ, IsOfFinOrder ζ → τ ζ = ζ) : ActsByPower ν τ 1 := by
  refine ⟨hν, fun x hx => ?_⟩
  suffices ∃ ζ, τ ζ = ζ ∧ ν (x - ζ) < 1 by
    obtain ⟨ζ, e, h⟩ := this
    simpa [e] using ν.map_sub_lt ((hν _).trans_lt h) h
  obtain hx | hx := hx.lt_or_eq
  · exact ⟨0, by simpa⟩
  obtain ⟨n, hn, e : (φ ^ n) x = x⟩ := exists_pow_mem_of_isOpen (stabilizer_isOpen_of_isIntegral x) φ
  obtain ⟨m, hm, hqm⟩ := lt_iff_exists_add.1 (one_lt_pow₀ hq hn.ne')
  have h := (hφ.pow n).sub_lt_one x hx.le
  rw [e, hqm, ν.map_sub_swap,
    show x ^ (1 + m) - x = x * (X ^ m - .C 1 : C[X]).eval x by simp; ring, map_mul, hx, one_mul,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (monic_X_pow_sub_C _ hm.ne'),
    map_multiset_prod, Multiset.map_map] at h
  contrapose! h
  exact Multiset.one_le_prod_of_one_le <| Multiset.forall_mem_map_iff.2 fun ζ hζ =>
    h ζ (hτ ζ (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, (mem_nthRoots hm).1 hζ⟩))

theorem ActsByPower.sub_lt (h : ActsByPower ν σ q) (hy : y ≠ 0) (hx : ν x = ν y) :
    ν (σ x - (x / y) ^ q * σ y) < ν y := by
  rw [show σ x = σ (x / y) * σ y by rw [← map_mul, div_mul_cancel₀ _ hy], ← sub_mul, map_mul,
    h.valuation_eq]
  exact mul_lt_of_lt_one_left (ν.pos_iff.2 hy) (h.sub_lt_one _ (by simp [hx, hy]))

def IsWild (ν : Valuation C ℝ≥0) (σ : C ≃ₐ[k] C) : Prop := ∀ x ≠ 0, ν (σ x - x) < ν x

theorem ActsByPower.isWild (hφ : ActsByPower ν φ q) (hτ : ActsByPower ν τ 1) :
    IsWild ν (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) := by
  intro x hx
  obtain ⟨y, rfl⟩ := (τ ^ q * φ).surjective x
  have hy : y ≠ 0 := (map_ne_zero _).1 hx
  have hν (n : ℕ) : ν ((τ ^ n) (φ y)) = ν y := ((hτ.pow n).valuation_eq _).trans (hφ.valuation_eq y)
  have key (n : ℕ) : ν ((τ ^ n) (φ y) - (τ y / y) ^ n * φ y) < ν y := by
    induction n with
    | zero => simpa using ν.pos_iff.2 hy
    | succ n ih =>
      have : ν (τ y / y * ((τ ^ n) (φ y) - (τ y / y) ^ n * φ y)) < ν y := by
        rwa [map_mul, map_div₀, hτ.valuation_eq, div_self (ν.ne_zero_iff.2 hy), one_mul]
      rw [pow_succ', AlgEquiv.mul_apply]
      exact lt_of_eq_of_lt (congrArg ν (by ring)) (ν.map_add_lt (hτ.sub_lt hy (hν n)) this)
  rw [← AlgEquiv.mul_apply, show φ * τ * φ⁻¹ * (τ ^ q)⁻¹ * (τ ^ q * φ) = φ * τ by group]
  simpa only [sub_sub_sub_cancel_right, AlgEquiv.mul_apply, hν] using
    ν.map_sub_lt (hφ.sub_lt hy (hτ.valuation_eq y)) (key q)

theorem IsWild.pow (h : IsWild ν σ) (n : ℕ) : IsWild ν (σ ^ n) := by
  intro x hx
  induction n with
  | zero => simpa using ν.pos_iff.2 hx
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ n) x)]
    exact ν.map_add_lt ((h _ ((map_ne_zero _).2 hx)).trans_eq (ν.map_eq_of_sub_lt ih)) ih

theorem IsWild.apply_eq (h : IsWild ν σ) (hn : ν n = 1) (hx : (σ ^ n) x = x) : σ x = x := by
  by_contra hne
  have hy := sub_ne_zero.2 hne
  have hs := ν.map_sum_lt (s := Finset.range n) (ν.ne_zero_iff.2 hy) fun i _ => h.pow i _ hy
  have e (i : ℕ) : (σ ^ i) (σ x - x) = (σ ^ (i + 1)) x - (σ ^ i) x := by rw [map_sub, pow_succ]; rfl
  simp only [e] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (σ ^ i) x), hx, Finset.sum_const,
    nsmul_eq_mul] at hs
  simp [hn] at hs

theorem IsWild.eventually_apply_eq [IsGalois k C] (h : IsWild ν σ) (hp : p ≠ 1)
    (hν : ∀ n : ℕ, ¬ p ∣ n → ν n = 1) (x : C) : ∀ᶠ j : ℕ in atTop, (σ ^ p ^ j) x = x := by
  obtain ⟨n, hn, hx⟩ := exists_pow_mem_of_isOpen (stabilizer_isOpen_of_isIntegral x) σ
  obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_mul] at hx
  rw [pow_add, pow_mul]
  exact (MulAction.stabilizer (C ≃ₐ[k] C) x).pow_mem ((h.pow _).apply_eq (hν m hm) hx) _

end MainClauses.AnabelianReciprocity.PadicSection.Count.Inertia

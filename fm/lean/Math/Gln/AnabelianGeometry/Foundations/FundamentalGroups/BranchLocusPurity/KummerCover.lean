import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.DivisorialInertia
noncomputable section
open Classical Polynomial IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PurityFactorialStep
theorem split {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] (l : ℕ) (f : D) : f ≠ 0 →
    (∃ u h, IsUnit u ∧ f = u * h ^ l) ∨ ∃ π w j, Prime π ∧ ¬ π ∣ w ∧ ¬ l ∣ j ∧ f = π ^ j * w := by
  induction f using (wellFounded_dvdNotUnit (α := D)).induction with
  | _ f ih =>
  intro hf
  by_cases hu : IsUnit f
  · exact Or.inl ⟨f, 1, hu, by simp⟩
  obtain ⟨π, hπ, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
  obtain ⟨j, w, hw, rfl⟩ := WfDvdMonoid.max_power_factor hf hπ
  by_cases hj : l ∣ j
  swap
  · exact Or.inr ⟨π, w, j, hπ.prime, hw, hj, rfl⟩
  have j0 : j ≠ 0 := by rintro rfl; exact hw (by simpa using hd)
  rcases ih w ⟨right_ne_zero_of_mul hf, π ^ j, fun h => hπ.not_isUnit ((isUnit_pow_iff j0).1 h), mul_comm _ _⟩ (right_ne_zero_of_mul hf) with
    ⟨u, h, a, rfl⟩ | ⟨p, w, i, a, b, c, rfl⟩
  · obtain ⟨i, rfl⟩ := hj
    exact Or.inl ⟨u, π ^ i * h, a, by ring⟩
  · refine Or.inr ⟨p, π ^ j * w, i, a, fun h => (a.dvd_or_dvd h).elim (fun h => hw ?_) b, c, by ring⟩
    exact ((a.irreducible.dvd_symm hπ (a.dvd_of_dvd_pow h)).pow (by rintro rfl; simp at c)).mul_right _
theorem ufd (hL : LocalSystemEquidistribution.HeightOnePrimesLocallyPrincipal) (k C : Type) [Field k] [IsAlgClosed k] [CommRing C] [IsDomain C] [Algebra k C] [Algebra.Smooth k C] (m : Ideal C) [m.IsPrime] :
    UniqueFactorizationMonoid (Localization.AtPrime m) := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  refine .of_forall_isPrincipal_of_height_eq_one fun p _ hp => ?_
  obtain ⟨M, hM, hm⟩ := m.exists_le_maximal Ideal.IsPrime.ne_top'
  obtain ⟨b, hb, s, hs, h⟩ := hL k C (p.under C) M inferInstance (by rwa [IsLocalization.height_under m.primeCompl]) hM
  refine ⟨algebraMap C _ b, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hb)⟩
  rw [← IsLocalization.map_under m.primeCompl _ p, Ideal.map_le_iff_le_comap]
  intro y hy
  have := map_dvd (algebraMap C (Localization.AtPrime m)) (h y hy)
  rw [map_mul, (IsLocalization.map_units _ (⟨s, fun h => hs (hm h)⟩ : m.primeCompl)).dvd_mul_left] at this
  exact Ideal.mem_span_singleton.2 this
variable (k : Type) [Field k] [IsAlgClosed k] {C Ω : Type} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.Smooth k C] [Field Ω] [IsAlgClosed Ω] [Algebra C Ω]
  [FaithfulSMul C Ω] [Algebra.IsAlgebraic C Ω] {l : ℕ}
include k
theorem unit (hL : LocalSystemEquidistribution.HeightOnePrimesLocallyPrincipal) (hl : l.Prime) (m : Ideal C) [m.IsPrime] (y : Ω) (f : C) (σ : Ω ≃ₐ[C] Ω) (hy : y ^ l = algebraMap C Ω f) (hσ : σ y ≠ y)
    (hi : ∀ (O : ValuationSubring Ω) (h : Ω ≃ₐ[C] Ω), IsClosedEquicharRankOneValuedField Ω O → (∀ a, algebraMap C Ω a ∈ O) → (∀ a, h a ∈ O ↔ a ∈ O) → (∀ a ∈ O, O.valuation (h a - a) < 1) → h y = y) :
    ∃ (y' : Ω) (u : C), u ∉ m ∧ y' ^ l = algebraMap C Ω u ∧ ∀ h : Ω ≃ₐ[C] Ω, h y' = y' ↔ h y = y := by
  have := ufd hL k C m
  set D := Localization.AtPrime m
  have inj := FaithfulSMul.algebraMap_injective C Ω
  have hu : ∀ s : m.primeCompl, IsUnit (algebraMap C Ω s) := fun s => ((map_ne_zero_iff _ inj).2 fun (h : s.1 = 0) => s.2 (by rw [h]; exact m.zero_mem)).isUnit
  let _ : Algebra D Ω := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower C D Ω := .of_algebraMap_eq fun x => (IsLocalization.lift_eq hu x).symm
  have inj' := IsLocalization.injective D m.primeCompl_le_nonZeroDivisors
  have : FaithfulSMul D Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ((IsLocalization.lift_injective_iff hu).2 fun x y => by rw [inj.eq_iff, inj'.eq_iff])
  have : Algebra.IsAlgebraic D Ω := .extendScalars inj'
  have fx : ∀ (h : Ω ≃ₐ[C] Ω) (x : D), h (algebraMap D Ω x) = algebraMap D Ω x := fun h x => by
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj m.primeCompl x
    have e := congrArg (algebraMap D Ω) e
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at e
    have := congrArg h e
    rwa [map_mul, h.commutes, h.commutes, ← e, (hu s).mul_left_inj] at this
  have y0 : y ≠ 0 := by rintro rfl; simp at hσ
  rw [IsScalarTower.algebraMap_apply C D Ω] at hy
  have f0 : algebraMap C D f ≠ 0 := fun h => pow_ne_zero l y0 (by rw [hy, h, map_zero])
  rcases split l _ f0 with ⟨u, h, a, e⟩ | ⟨π, w, j, a, b, c, e⟩
  · obtain ⟨⟨v, s⟩, e'⟩ := IsLocalization.surj m.primeCompl u
    have hv : v ∈ m.primeCompl := (IsLocalization.AtPrime.isUnit_to_map_iff D m v).1 (e' ▸ a.mul (IsLocalization.map_units D s))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl.ne_zero
    have h0 : algebraMap D Ω h ≠ 0 := fun q => pow_ne_zero _ y0 (by rw [hy, e]; simp [q])
    refine ⟨y * (algebraMap C Ω s / algebraMap D Ω h), v * s ^ n, mul_mem hv (pow_mem s.2 n), ?_, fun g => ?_⟩
    · rw [mul_pow, hy, e, map_mul (algebraMap C Ω), IsScalarTower.algebraMap_apply C D Ω v, ← e']
      simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, div_pow]; field_simp; ring
    · rw [map_mul, map_div₀, g.commutes, fx, mul_left_inj' (div_ne_zero (hu s).ne_zero h0)]
  · obtain ⟨O, h, a1, a2, a3, a4, a5⟩ := PurityRamificationValuation.div k hl π w j a b c y (e ▸ hy) (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fx σ))
    exact (hσ (a3.symm.trans (hi O (h.restrictScalars C) a1 (fun x => by rw [IsScalarTower.algebraMap_apply C D Ω]; exact a2 _) a4 a5))).elim
omit [Algebra.Smooth k C] [IsAlgClosed Ω] [Algebra.IsAlgebraic C Ω] in
theorem step (hl : l.Prime) (hk : (l : k) ≠ 0) (y : Ω) (u : C) (σ : Ω ≃ₐ[C] Ω) (hy : y ^ l = algebraMap C Ω u) (hσ : σ y ≠ y) :
    ∃ (C' : Type) (_ : CommRing C') (_ : Algebra C C') (ψ : C' →ₐ[C] Ω), Algebra.Smooth C C' ∧ Function.Injective ψ ∧ (∃ x, ψ x = y) ∧
      ∀ x, ∃ (p : C[X]) (n : ℕ), ψ x = aeval y p * y⁻¹ ^ n := by
  have y0 : y ≠ 0 := by rintro rfl; simp at hσ
  have hm := monic_X_pow_sub_C u hl.ne_zero
  let P : StandardEtalePair C := ⟨X ^ l - Polynomial.C u, hm, X, .C (algebraMap k C (l : k)⁻¹), 0, l - 1, by
    rw [derivative_sub, derivative_C, derivative_X_pow, sub_zero, mul_zero, add_zero, mul_right_comm, ← map_mul, ← map_natCast (algebraMap k C), ← map_mul,
      mul_inv_cancel₀ hk]; simp⟩
  have hP : P.HasMap y := ⟨by simp [P, hy], by simpa [P] using y0⟩
  have hx : ∀ x : P.Ring, ∃ (p : C[X]) (n : ℕ), x * P.X ^ n = aeval P.X p ∧ P.lift y hP x * y ^ n = aeval y p := fun x => by
    obtain ⟨p, n, e⟩ := StandardEtalePresentation.exists_mul_aeval_x_g_pow_eq_aeval_x ⟨P, P.X, P.hasMap_X, by rw [P.lift_X_left]; exact Function.bijective_id⟩ x
    have e : x * P.X ^ n = aeval P.X p := by simpa [P] using e
    refine ⟨p, n, e, ?_⟩
    have := congrArg (P.lift y hP) e
    rwa [map_mul, map_pow, ← aeval_algHom_apply, P.lift_X] at this
  refine ⟨P.Ring, inferInstance, inferInstance, P.lift y hP, inferInstance, (injective_iff_map_eq_zero _).2 fun x h => ?_, ⟨_, P.lift_X _ _⟩, fun x => ?_⟩
  · obtain ⟨p, n, e, e'⟩ := hx x
    rw [h, zero_mul] at e'
    let _ := FractionRing.liftAlgebra C Ω
    have := FractionRing.isScalarTower_liftAlgebra C Ω
    set F := FractionRing C
    have hir : Irreducible (X ^ l - Polynomial.C (algebraMap C F u)) := X_pow_sub_C_irreducible_of_prime hl fun b hb => hσ (by
      let _ : Algebra k Ω := ((algebraMap C Ω).comp (algebraMap k C)).toAlgebra
      have h1 : algebraMap F Ω b ^ l = y ^ l := by rw [← map_pow, hb, hy, ← IsScalarTower.algebraMap_apply]
      have h2 : IsIntegral k (algebraMap F Ω b / y) := IsIntegral.of_pow hl.pos (by rw [div_pow, h1, div_self (pow_ne_zero _ y0)]; exact isIntegral_one)
      obtain ⟨z, hz⟩ := h2.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
      have h3 : σ (algebraMap F Ω b) = algebraMap F Ω b := by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C) b
        simp [← IsScalarTower.algebraMap_apply]
      have h4 : σ (algebraMap F Ω b / y) = algebraMap F Ω b / y := hz ▸ σ.commutes _
      have b0 : algebraMap F Ω b ≠ 0 := fun q => pow_ne_zero l y0 (by rw [← h1, q, zero_pow hl.ne_zero])
      rwa [map_div₀, h3, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' b0, inv_inj] at h4)
    have h5 : (X ^ l - Polynomial.C u) ∣ p := by
      rw [← map_dvd_map _ (IsFractionRing.injective C F) hm]
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      rw [minpoly.eq_of_irreducible_of_monic hir (x := y) (by simp [hy, ← IsScalarTower.algebraMap_apply]) (monic_X_pow_sub_C _ hl.ne_zero)]
      exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, e'])
    rw [aeval_eq_zero_of_dvd_aeval_eq_zero h5 P.hasMap_X.1] at e
    have : IsUnit P.X := by simpa [P] using P.hasMap_X.2
    exact (this.pow n).mul_left_eq_zero.1 e
  · obtain ⟨p, n, -, e⟩ := hx x
    exact ⟨p, n, by rw [← e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ y0)]⟩
end PadicSections.G.FunctionFieldLanglands.PurityFactorialStep

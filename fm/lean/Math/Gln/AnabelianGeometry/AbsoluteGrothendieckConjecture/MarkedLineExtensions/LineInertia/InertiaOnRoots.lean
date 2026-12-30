import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Places

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_gal : IsGalois (RatFunc (AA K Ω)) Ω := by
  have : CharZero (RatFunc (AA K Ω)) :=
    charZero_of_injective_algebraMap (algebraMap (AA K Ω) (RatFunc (AA K Ω))).injective
  exact isGalois_of_isAlgClosure_charZero₂ _ _

theorem pow_stabilizes_valuationSubring {O : ValuationSubring Ω} {ν : Ω ≃ₐ[RatFunc (AA K Ω)] Ω} (h : ∀ z, z ∈ O ↔ ν z ∈ O) (j : ℕ) :
    ∀ z, z ∈ O ↔ (ν ^ j) z ∈ O := by
  induction j with
  | zero => intro z; rfl
  | succ n ih => intro z; rw [pow_succ, AlgEquiv.mul_apply, ← ih, ← h]

theorem ge_root_A {M : ℕ} (hM : 0 < M) {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) :
    ∃ ζ' : AA K Ω, algebraMap (AA K Ω) Ω ζ' = ζ ∧ IsPrimitiveRoot ζ' M := by
  have hal : IsAlgebraic K ζ := by
    exact ⟨Polynomial.X ^ M - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hM 1, by simp [hζ.pow_eq_one]⟩
  obtain ⟨ζ', rfl⟩ := ge_alg_mem hal
  exact ⟨ζ', rfl, (IsPrimitiveRoot.map_iff_of_injective (algebraMap (AA K Ω) Ω).injective).1 hζ⟩

theorem exists_stabiliser_root_eq_mul_primitiveRoot {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {u : RatFunc (AA K Ω)} (hu : IsUnif (pl O hK hne) u)
    {M : ℕ} (hM : 0 < M) {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) :
    ∃ γ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω, (∀ z, z ∈ O ↔ γ z ∈ O) ∧
      ∀ r : Ω, r ^ M = algebraMap (RatFunc (AA K Ω)) Ω u → γ r = ζ * r := by
  have := ge_gal (K := K) (Ω := Ω)
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc (AA K Ω)) Ω u) hM
  have hr00 : r0 ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hr0
    exact ((_root_.map_ne_zero _).2 hu.1) hr0.symm
  obtain ⟨ν, ζ1, hν, hζ1, hνr, -⟩ := stabiliser_cyclic_mod_open_subgroup (O := O) (V := pl O hK hne) rfl hu ⊤ isOpen_univ hM hr0
  obtain ⟨ζ', rfl, hζ'⟩ := ge_root_A (K := K) hM hζ
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨j, -, hj⟩ := hζ1.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  refine ⟨ν ^ j, pow_stabilizes_valuationSubring hν j, fun r hr ↦ ?_⟩
  obtain ⟨ξ, -, rfl⟩ := exists_rootOfUnity_mul_of_pow_eq (k := AA K Ω) hM hr00 (hr.trans hr0.symm)
  rw [map_mul, pow_apply_eq_algebraMap_pow_mul hνr j, hj, algEquiv_fixes_algebraicConstants]
  ring

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia

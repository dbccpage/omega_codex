import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.ChangeOfVariables

noncomputable section
namespace ProPGrothendieck.IR
open IsLocalRing MvPowerSeries
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
theorem prime_of_irreducible_of_map_residue_eq_zero {I : Type} {g : MvPowerSeries I A} (i : Irreducible g) (h : g.map (residue A) = 0) : Prime g := by
  obtain ⟨ϖ, u⟩ := IsDiscreteValuationRing.exists_irreducible A
  have k : ∀ f : MvPowerSeries I A, C ϖ ∣ f ↔ f.map (residue A) = 0 := fun f => by
    simp only [MvPowerSeries.ext_iff, coeff_map, map_zero, residue_eq_zero_iff, u.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨by rintro ⟨q, rfl⟩ d; simp, fun a => ?_⟩
    choose q e using a
    exact ⟨q, MvPowerSeries.ext fun d => (e d).trans (coeff_C_mul d q ϖ).symm⟩
  have p : Prime (C ϖ : MvPowerSeries I A) := ⟨fun z => u.ne_zero (by simpa using congrArg constantCoeff z), fun z => u.not_isUnit (by simpa using isUnit_iff_constantCoeff.1 z),
    fun a b => by simp only [k, map_mul, mul_eq_zero, imp_self]⟩
  exact (p.irreducible.associated_of_dvd i ((k g).2 h)).prime p
theorem isAdicComplete_and_uniqueFactorization_mvPowerSeries [IsAdicComplete (maximalIdeal A) A] (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) A)) (MvPowerSeries (Fin n) A) ∧ UniqueFactorizationMonoid (MvPowerSeries (Fin n) A) := by
  induction n with
  | zero =>
    let e := (isEmptyEquiv (Fin 0) A).toRingEquiv
    exact ⟨by rwa [← IsAdicComplete.congr_ringEquiv _ e, map_ringEquiv_maximalIdeal], e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance⟩
  | succ n ih =>
    obtain ⟨_, _⟩ := ih
    have : IsDomain (MvPowerSeries (Fin n) A) := NoZeroDivisors.to_isDomain _
    have : IsDomain (MvPowerSeries (Fin (n + 1)) A) := NoZeroDivisors.to_isDomain _
    refine ⟨by rw [← IsAdicComplete.congr_ringEquiv _ (finSuccEquiv A n).toRingEquiv, map_ringEquiv_maximalIdeal]; exact isAdicComplete_maximalIdeal_powerSeries,
      { irreducible_iff_prime := fun {g} => ⟨fun i => ?_, Prime.irreducible⟩ }⟩
    by_cases h : g.map (residue A) = 0
    · exact prime_of_irreducible_of_map_residue_eq_zero i h
    · obtain ⟨e, k⟩ := exists_ringEquiv_map_residue_ne_zero g h
      exact (MulEquiv.prime_iff e).1 (prime_of_irreducible_of_map_residue_ne_zero ((MulEquiv.irreducible_iff e).2 i) k)
theorem completeDVRSeries_holds : CompleteDVRSeriesStatement := fun A I _ _ _ _ _ =>
  (renameEquiv A (Finite.equivFin I)).symm.toMulEquiv.uniqueFactorizationMonoid (isAdicComplete_and_uniqueFactorization_mvPowerSeries _).2
end ProPGrothendieck.IR

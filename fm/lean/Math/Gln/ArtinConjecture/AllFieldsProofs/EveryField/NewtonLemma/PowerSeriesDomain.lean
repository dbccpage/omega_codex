import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

open IsLocalRing in
private theorem exists_ints_residue_hom_algebraicClosure (E : PField p) [FiniteDimensional ℚ_[p] E] :
    ∃ κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p), ∀ a, κ a = 0 ↔ ¬ IsUnit a := by
  have hp : (p : ResidueField (IntegerSubring₂ E)) = 0 := by
    rw [← map_natCast (residue (IntegerSubring₂ E)), residue_eq_zero_iff, mem_maximalIdeal]
    exact DomainFamilyAlgebra.p_nonunit E
  have : CharP (ResidueField (IntegerSubring₂ E)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  let : Algebra (ZMod p) (ResidueField (IntegerSubring₂ E)) := ZMod.algebra _ p
  let i : ResidueField (IntegerSubring₂ E) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  refine ⟨i.toRingHom.comp (residue (IntegerSubring₂ E)), fun a => ?_⟩
  show i (residue (IntegerSubring₂ E) a) = 0 ↔ _
  rw [map_eq_zero_iff i i.toRingHom.injective, residue_eq_zero_iff, mem_maximalIdeal]
  rfl

private theorem isCNL_powerSeries_ints (E : PField p) [FiniteDimensional ℚ_[p] E] : CA.IsCNL (PowerSeries (IntegerSubring₂ E)) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries Unit (IntegerSubring₂ E))) (MvPowerSeries Unit (IntegerSubring₂ E)) :=
    CA.isAdicComplete_mvPowerSeries Unit
  exact CA.IsCNL.mk (R := MvPowerSeries Unit (IntegerSubring₂ E))

open IsLocalRing in
private theorem powerSeries_finite_res (E : PField p) [FiniteDimensional ℚ_[p] E] :
    Finite (ResidueField (PowerSeries (IntegerSubring₂ E))) := by
  have : IsLocalHom (PowerSeries.constantCoeff (R := IntegerSubring₂ E)) :=
    ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩
  exact Finite.of_injective _ (RingHom.injective (ResidueField.map (PowerSeries.constantCoeff (R := IntegerSubring₂ E))))

private theorem algebraMap_local (E : PField p) : IsLocalHom (algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E))) :=
  ⟨fun a h => by simpa using PowerSeries.isUnit_iff_constantCoeff.1 h⟩

private theorem powerSeries_charZero (E : PField p) : CharZero (PowerSeries (IntegerSubring₂ E)) :=
  have : CharZero (IntegerSubring₂ E) := inferInstance
  charZero_of_injective_ringHom (f := (PowerSeries.C : IntegerSubring₂ E →+* PowerSeries (IntegerSubring₂ E))) PowerSeries.C_injective

theorem exists_powDom (E : PField p) [FiniteDimensional ℚ_[p] E] :
    ∃ (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (b : B.Pt) (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p))
      (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))), (∀ a, κ a = 0 ↔ ¬ IsUnit a) ∧ IsLocalHom f ∧
      (∀ a, b.f (e a) = ((PowerSeries.constantCoeff a : IntegerSubring₂ E) : PadicAlgCl p)) ∧ ∀ a, f (e a) = PowerSeries.map κ a := by
  obtain ⟨κ, hκ⟩ := exists_ints_residue_hom_algebraicClosure E
  have hz := powerSeries_charZero E
  have hc := isCNL_powerSeries_ints E
  have hl := algebraMap_local E
  have hf := powerSeries_finite_res E
  let B : Dom E := { R := PowerSeries (IntegerSubring₂ E), fd := inferInstance }
  let b : B.Pt :=
    { f := (IntegerSubring₂ E).subtype.comp (PowerSeries.constantCoeff (R := IntegerSubring₂ E))
      lin := fun a => by
        show ((PowerSeries.constantCoeff (algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E)) a) : IntegerSubring₂ E) : PadicAlgCl p) = a
        simp
      le := fun a => (PowerSeries.constantCoeff (R := IntegerSubring₂ E) a).2.2
      lt := fun a h => IntegerSubring₂.not_isUnit.1 (mt PowerSeries.isUnit_iff_constantCoeff.2 h) }
  refine ⟨B, AlgEquiv.refl, b, κ, PowerSeries.map κ, hκ, ⟨fun a h => ?_⟩, fun a => rfl, fun a => rfl⟩
  refine PowerSeries.isUnit_iff_constantCoeff.2 (by_contra fun n => ?_)
  have h' := PowerSeries.isUnit_iff_constantCoeff.1 h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h'
  exact h'.ne_zero ((hκ _).2 n)

end ArtinAllFieldsProofs.NewtonLifting

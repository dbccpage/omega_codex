import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.ConjugatePlaceMultiplicity

theorem conjPl_cPl {k : Type} [Field k] [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (AutomorphyLiftingStatement.conjPlace k w) := by
  intro x y h
  have e : (IsCMField.ringOfIntegersComplexConj k) y = x := by
    apply RingOfIntegers.ext
    rw [IsCMField.coe_ringOfIntegersComplexConj, h, IsCMField.complexConj_apply_apply]
  show _ ↔ y ∈ Ideal.comap _ w.asIdeal
  rw [Ideal.mem_comap]
  simp [e]

theorem multiplicity_eq_of_iso {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : AdelicSymplecticBasics.Pl k} (m : ℕ) (θ : AutomorphicComparison.GLv (Fin N) w → ℂ)
    {a b : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) : ArtinGalois.UnitaryFormCount.mlt m θ a = ArtinGalois.UnitaryFormCount.mlt m θ b := by
  obtain ⟨e, he⟩ := h
  unfold ArtinGalois.UnitaryFormCount.mlt
  have hs : {y : b.Y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, b.π g y = θ g • y} =
      e '' {y : a.Y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, a.π g y = θ g • y} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, fun g hg => ?_, by simp⟩
      apply e.injective
      rw [he, e.apply_symm_apply, hy g hg, map_smul, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩ g hg
      rw [← he, hx g hg, map_smul]
  rw [hs]
  refine (LinearEquiv.finrank_map_eq e _).symm.trans ?_
  rw [Submodule.map_span]
  rfl

end ArtinGaloisProofs.ConjugatePlaceMultiplicity

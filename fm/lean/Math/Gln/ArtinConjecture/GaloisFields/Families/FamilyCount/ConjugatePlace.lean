import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

def cO : 𝓞 k ≃+* 𝓞 k :=
  NumberField.RingOfIntegers.mapRingEquiv (NumberField.IsCMField.complexConj k).toRingEquiv

theorem coe_integerConj₂ (x : 𝓞 k) : ((cO x : 𝓞 k) : k) = NumberField.IsCMField.complexConj k (x : k) := rfl

theorem integerConj_integerConj₃ (x : 𝓞 k) : cO (cO x) = x := by
  apply NumberField.RingOfIntegers.ext
  show NumberField.IsCMField.complexConj k (NumberField.IsCMField.complexConj k (x : k)) = x
  exact NumberField.IsCMField.complexConj_apply_apply (K := k) x

def conjugateFinitePlace (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Pl k where
  asIdeal := w.asIdeal.comap (cO (k := k)).symm.toRingHom
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply w.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have : cO x ∈ w.asIdeal.comap (cO (k := k)).symm.toRingHom := by
      show (cO (k := k)).symm (cO x) ∈ w.asIdeal
      rw [RingEquiv.symm_apply_apply]; exact hx
    rw [h, Ideal.mem_bot] at this
    rw [Ideal.mem_bot]
    exact (cO (k := k)).injective (this.trans (map_zero _).symm)

theorem mem_conjugateFinitePlace (w : RamanujanSelberg.Pl k) (y : 𝓞 k) : y ∈ (conjugateFinitePlace w).asIdeal ↔ (cO (k := k)).symm y ∈ w.asIdeal := Iff.rfl

theorem integerConj_symm (y : 𝓞 k) : (cO (k := k)).symm y = cO y := by
  apply (cO (k := k)).injective
  rw [RingEquiv.apply_symm_apply, integerConj_integerConj₃]

theorem isConjugatePlace_conjugateFinitePlace (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (conjugateFinitePlace w) := by
  intro x y hxy
  have hy : y = cO x := NumberField.RingOfIntegers.ext (by rw [hxy, coe_integerConj₂])
  rw [mem_conjugateFinitePlace, hy, RingEquiv.symm_apply_apply]

theorem conjPl_unique {w w' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace w w') : w' = conjugateFinitePlace w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_conjugateFinitePlace, integerConj_symm]
  have := h (cO y) y (by rw [coe_integerConj₂]; exact (NumberField.IsCMField.complexConj_apply_apply (K := k) (y : k)).symm)
  exact this.symm

theorem conjugateFinitePlace_involutive (w : RamanujanSelberg.Pl k) : conjugateFinitePlace (conjugateFinitePlace w) = w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_conjugateFinitePlace, mem_conjugateFinitePlace, integerConj_symm, integerConj_symm, integerConj_integerConj₃]

theorem residueCard_conjugateFinitePlace (w : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjugateFinitePlace w) = RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  congr 1
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  unfold Submodule.cardQuot
  show ((w.asIdeal.toAddSubgroup).comap (cO (k := k)).symm.toAddMonoidHom).index = _
  exact AddSubgroup.index_comap_of_surjective _ (cO (k := k)).symm.surjective

end ArtinGaloisProofs.FamilyCount

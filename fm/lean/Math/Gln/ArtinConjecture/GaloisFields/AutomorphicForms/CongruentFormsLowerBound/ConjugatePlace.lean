import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low

section conj
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

theorem conj_exists (w : RamanujanSelberg.Pl K) : ∃ w', UnitaryTraceFormula.IsConjugatePlace w w' := by
  let e := (IsCMField.ringOfIntegersComplexConj K).toRingEquiv
  have hne : w.asIdeal.comap e.symm.toRingHom ≠ ⊥ := by
    intro h
    apply w.ne_bot
    rw [eq_bot_iff] at h ⊢
    intro x hx
    have : e x ∈ w.asIdeal.comap e.symm.toRingHom := by
      show e.symm (e x) ∈ w.asIdeal; simpa using hx
    have h2 := h this
    rw [Ideal.mem_bot] at h2 ⊢
    exact e.injective (h2.trans (map_zero e).symm)
  refine ⟨⟨w.asIdeal.comap e.symm.toRingHom, Ideal.IsPrime.comap _, hne⟩, ?_⟩
  intro x y hxy
  have hy : y = e x := RingOfIntegers.ext (by rw [hxy]; rfl)
  show x ∈ w.asIdeal ↔ e.symm y ∈ w.asIdeal
  rw [hy]; simp

theorem conj_symm {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') : UnitaryTraceFormula.IsConjugatePlace w' w := by
  intro x y hxy
  have hx : (x : K) = IsCMField.complexConj K (y : K) := by
    rw [hxy, IsCMField.complexConj_apply_apply]
  exact (h y x hx).symm

theorem conj_unique {w a b : RamanujanSelberg.Pl K} (ha : UnitaryTraceFormula.IsConjugatePlace w a) (hb : UnitaryTraceFormula.IsConjugatePlace w b) : a = b := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext z
  let x := IsCMField.ringOfIntegersComplexConj K z
  have hz : (z : K) = IsCMField.complexConj K (x : K) := by
    simp [x, IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply]
  exact (ha x z hz).symm.trans (hb x z hz)

theorem natCast_mem_conj {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') (n : ℕ) :
    (n : 𝓞 K) ∈ w.asIdeal ↔ (n : 𝓞 K) ∈ w'.asIdeal := by
  apply h
  push_cast
  rw [map_natCast]

end conj

end ArtinGaloisProofs.B3low

import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.EllipticComponent
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.UnitaryDescentSetup

section conj
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

theorem conjPl_cPl (w : RamanujanSelberg.Pl K) : UnitaryTraceFormula.IsConjugatePlace w (AutomorphyLiftingStatement.conjPlace K w) := by
  intro x y hxy
  have hy : IsCMField.ringOfIntegersComplexConj K y = x := by
    apply RingOfIntegers.ext
    rw [IsCMField.coe_ringOfIntegersComplexConj, hxy, IsCMField.complexConj_apply_apply]
  show x ∈ w.asIdeal ↔ (IsCMField.ringOfIntegersComplexConj K).toRingEquiv.toRingHom y ∈ w.asIdeal
  simp [hy]

theorem eq_cPl {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') : w' = AutomorphyLiftingStatement.conjPlace K w :=
  ArtinGaloisProofs.B3low.conj_unique h (conjPl_cPl w)

end conj

section arith
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem over_p (d3 : I3 p d1 d2) [IsCMField d2.k] (Sf : Finset (RamanujanSelberg.Pl d2.k))
    (hoff : ∀ w ∈ Sf, (p : 𝓞 d2.k) ∉ w.asIdeal) (w : RamanujanSelberg.Pl d2.k) (hw : (p : 𝓞 d2.k) ∈ w.asIdeal) :
    AutomorphyLiftingStatement.conjPlace d2.k w ≠ w ∧ w ∉ Sf := by
  refine ⟨?_, fun h => hoff w h hw⟩
  obtain ⟨Q, hQ, hQw⟩ := ArtinGaloisProofs.B3low.exists_max_over w
  have hpQ : (p : Zb) ∈ Q := by
    have : (p : 𝓞 d2.k) ∈ Q.under (𝓞 d2.k) := hQw ▸ hw
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this; exact this
  exact ArtinGaloisProofs.B3low.not_self_conj d3 (conjPl_cPl w) hQ hpQ hQw

theorem p_mem (d3 : I3 p d1 d2) {w : RamanujanSelberg.Pl d2.k} {v : Ideal Zb} (hv : Over p v) (hw : w.asIdeal = v.under (𝓞 d2.k)) :
    (p : 𝓞 d2.k) ∈ w.asIdeal := by
  rw [hw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hv.2

theorem residueCard_eq_prime_sq (d3 : I3 p d1 d2) {w : RamanujanSelberg.Pl d2.k} {v : Ideal Zb} (hw : w.asIdeal = v.under (𝓞 d2.k))
    (hq : qN d2.k v = p ^ 2) : SymplecticTransfer.qv w = (p : ℝ) ^ 2 := by
  show ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) = _
  rw [ArtinGaloisProofs.B3low.absNorm_eq_residueCard hw, hq]; push_cast; rfl

theorem w0_ne_w1 (d3 : I3 p d1 d2) {w₀ w₁ : RamanujanSelberg.Pl d2.k} (hw₀ : w₀.asIdeal = d3.v0.under (𝓞 d2.k))
    (hw₁ : w₁.asIdeal = d3.v1.under (𝓞 d2.k)) : w₀ ≠ w₁ := by
  rintro rfl
  exact d3.ne (hw₀.symm.trans hw₁)

end arith
end ArtinGaloisProofs.UnitaryDescentSetup

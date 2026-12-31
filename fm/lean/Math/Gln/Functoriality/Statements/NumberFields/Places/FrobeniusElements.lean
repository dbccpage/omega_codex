import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
import Gln.Functoriality.Statements.NumberFields.Places.GaloisAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.ClassFunctionFamilies
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem cardEq (w : Pl L) :
    Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) = Ideal.absNorm (w.under (𝓞 F)).asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem frobIff (v : Pl F) (σ : Gal(L/F)) : FrobOver L v σ ↔ ∃ w : Pl L, w.under (𝓞 F) = v ∧
    (haveI := InducedFamilyMackeyFormula.smulComm (F := F) (K := L); IsArithFrobAt (𝓞 F) σ w.asIdeal) := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  constructor
  · rintro ⟨w, rfl, h⟩
    refine ⟨w, rfl, fun x => ?_⟩
    rw [cardEq]
    exact h x
  · rintro ⟨w, rfl, h⟩
    refine ⟨w, rfl, fun x => ?_⟩
    have := h x
    rw [cardEq] at this
    exact this

theorem frobConj (v : Pl F) (σ x : Gal(L/F)) (h : FrobOver L v σ) : FrobOver L v (x * σ * x⁻¹) := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  obtain ⟨w, rfl, hw⟩ := (frobIff _ _).1 h
  exact (frobIff _ _).2 ⟨InducedFamilyMackeyFormula.act x w, InducedFamilyMackeyFormula.under_act x w, hw.conj x⟩

theorem frobEx [IsGalois F L] (v : Pl F) : ∃ σ : Gal(L/F), FrobOver L v σ := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  have := ArtinSatoTate.ProfiniteGaloisAction.inv F L
  obtain ⟨w, rfl⟩ := (extension_family_identities F L).surj v
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(L/F) w.asIdeal
  exact ⟨σ, (frobIff _ _).2 ⟨w, rfl, hσ⟩⟩

theorem frobConj' [IsGalois F L] : ∀ᶠ v : Pl F in cofinite, ∀ σ τ : Gal(L/F),
    FrobOver L v σ → FrobOver L v τ → IsConj σ τ := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  have := ArtinSatoTate.ProfiniteGaloisAction.inv F L
  refine (extension_family_identities F L).unr.mono fun v hv σ τ hσ hτ => ?_
  obtain ⟨w, rfl, hw⟩ := (frobIff _ _).1 hσ
  obtain ⟨w', hu, hw'⟩ := (frobIff _ _).1 hτ
  obtain ⟨x, hx⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L) Gal(L/F) w.asIdeal w'.asIdeal
    (congrArg HeightOneSpectrum.asIdeal hu).symm
  have h2 := hw.conj x
  rw [← hx] at h2
  let p := (w'.under (𝓞 F)).asIdeal
  have := w'.isMaximal
  have : p.IsMaximal := (w'.under (𝓞 F)).isMaximal
  have : w'.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Field (𝓞 L ⧸ w'.asIdeal) := Ideal.Quotient.field _
  let _ : Field (𝓞 F ⧸ p) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ p) := hw'.finite_quotient
  let _ := Fintype.ofFinite (𝓞 F ⧸ p)
  have : Finite (𝓞 L ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w'.ne_bot
  have hI : w'.asIdeal.inertia Gal(L/F) = ⊥ := by
    rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn p,
      Ideal.ramificationIdxIn_eq_ramificationIdx p w'.asIdeal Gal(L/F), hv w' hu]
  have h3 := h2.mul_inv_mem_inertia hw'
  rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at h3
  exact isConj_iff.2 ⟨x, h3⟩

end TransferCuspidality.ClassFunctionFamilies

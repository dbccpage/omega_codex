import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AdmissibleLoci
set_option autoImplicit false
namespace ArtinGaloisProofs.CanonicalHypothesesJoin
open ArtinGalois.Fam

theorem canon_iff {B : Base} {D : Datum B} {c : Coef B} (𝔊 : Loci D c) :
    @Canon B canSpec D c 𝔊 ↔ ∃ (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 ∧ 𝔊 = C.loci := Iff.rfl

theorem join
    (h : ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
      D.SatisfiesStandingConditions → C.Spec2 W0 → C.FamilyComplexHypotheses ∧ C.OperatorEigenvalueHypotheses) :
    @CanHyp canSpec := by
  intro B D c 𝔊 hOK hC
  obtain ⟨W0, C, hS, rfl⟩ := (canon_iff 𝔊).1 hC
  exact ⟨_, C, rfl, h B D c W0 C hOK hS⟩

theorem exists_rank_bound_of_rkBd (hR : RkBd) {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0))
    (hOK : D.SatisfiesStandingConditions) (hS : C.Spec2 W0) : ∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i :=
  hR B D c W0 hOK.2 hOK.1 C hS

end ArtinGaloisProofs.CanonicalHypothesesJoin

import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements

noncomputable section
open Classical

namespace PadicSections.G.PeriodRingExistenceStatement
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

def Core : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ ℂ_[l]) (θ₀ : WittVector l O →+* ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R0 : Type) [CommRing R0]
    (al : k.1 →+* R0) (A : Subring R0) (pr : A →+* O) (te : O →* A) (θ : R0 →+* ℂ_[l]),
    IsTiltOf O sh θ₀ → IsUniformizerWithResiduePower k ϖ q → IsStrictRingLocalization sh ϖ q al A pr te θ →
    ∃ (R : Type) (_ : NormedCommRing R) (D : BmaxPeriodRing O sh k ϖ q R) (te' : O →* D.A) (θ' : R →+* ℂ_[l]), D.IsTeichmullerThetaPair te' θ'

end PadicSections.G.PeriodRingExistenceStatement

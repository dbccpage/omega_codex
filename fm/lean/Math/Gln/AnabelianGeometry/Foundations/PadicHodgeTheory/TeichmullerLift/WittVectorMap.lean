import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Multiplicativity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O6
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

def WittTeichmullerLift (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    WittVector l O →+* R where
  toFun := WittLiftFun D te
  map_one' := wittLiftFun_one D te θ hB
  map_mul' := wittLiftFun_mul D te θ hB
  map_zero' := wittLiftFun_zero D te θ hB
  map_add' := wittLiftFun_add D te θ hB

theorem isWittLiftOfTeichmuller_wittTeichmullerLift (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    IsWittLiftOfTeichmuller D te (WittTeichmullerLift D te θ hB) := by
  refine ⟨fun x => wittLiftFun_mem D te θ hB x, fun b => wittLiftFun_teich D te θ hB b, ?_⟩
  intro x d hd
  have e : (fun i => ((l : ℕ) : R) ^ i * ((te (d i) : D.A) : R)) = WittLiftTerm D te x := by
    funext i
    simp only [WittLiftTerm]
    rw [← hd i, integralFrobeniusInvPow_pow_self]
  rw [e]
  exact (summable_witt_terms D te x).hasSum
end P3O6

theorem wittLiftExists_holds : WittLiftExists := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  exact ⟨WittTeichmullerLift D te θ hB, isWittLiftOfTeichmuller_wittTeichmullerLift D te θ hB⟩
end PadicSections.G.LocalCurveModels

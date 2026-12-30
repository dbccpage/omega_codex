import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.ArtinSchreierPicard.ModelStatement
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ProLSectionsOverRationals PadicSections.G.HR PadicSections.G.ArtinSchreierPicard

def ArtinSchreierCurveExists : Prop := ∀ (l : ℕ) (k : Type) [Field k], l.Prime → l ≠ 2 → CharP k l → IsAlgClosed k →
  ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (Y w : F), IsArtinSchreierCurve (k := k) l Y w
def ArtinSchreierIsFunctionField₂ : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w → IsFunField k F
def ArtinSchreierUniquePole₂ : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w → ∃! V : HPlace k F, Y ∉ V.1
def ArtinSchreierLowDegreeEvaluation : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w →
  ∀ p : P2 k, p.degree < l → ev (algebraMap k F) Y w p = 0 → p = 0
def ArtinSchreierAffinePoints : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w →
  ∀ t s : k, s ^ l - s = t ^ 2 → ∃! V : HPlace k F, Val V Y t ∧ Val V w s
def ArtinSchreierAutExtension : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w →
  ∀ g : k ≃+* k, ∃ s : ConstantPreservingAut₃ k F, OnK s g ∧ s.σ Y = Y ∧ s.σ w = w

theorem glue (hEx : ArtinSchreierCurveExists) (hFf : ArtinSchreierIsFunctionField₂) (hPo : ArtinSchreierUniquePole₂) (hIn : ArtinSchreierLowDegreeEvaluation) (hPt : ArtinSchreierAffinePoints) (hGa : ArtinSchreierAutExtension) : A1 := by
  intro l k _
  exact ⟨fun h1 h2 h3 h4 => hEx l k h1 h2 h3 h4, fun F _ _ Y w h =>
    ⟨hFf l k F Y w h, hPo l k F Y w h, hIn l k F Y w h, hPt l k F Y w h, hGa l k F Y w h⟩⟩
end PadicSections.G.ArtinSchreierPicard.ModelStatement

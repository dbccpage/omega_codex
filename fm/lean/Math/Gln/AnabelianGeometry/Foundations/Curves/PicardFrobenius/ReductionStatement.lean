import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Statement

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def IsBaseChangePoint {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
    [Algebra F L] {a : κ} (u0 : PtL a F) (u : PtL (algebraMap κ K a) L) : Prop :=
  (u0 = 0 ∧ u = 0) ∨ ∃ x y, HasAffineCoordinates₂ u0 x y ∧ HasAffineCoordinates₂ u (algebraMap F L x) (algebraMap F L y)

def FrobeniusCorrespondenceMap {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (N : ℕ) (c : Polynomial ℤ) (s : ConstantPreservingAut₃ K L)
    {n : ℕ} (u w : Fin n → PtL a L) (x : Pic K L) : Pic K L :=
  N • Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K L)) c x - ∑ i, pl a (u i) (pu a (w i) x)

def CorrespondenceReduction : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → ∀ (a : κ) (f n N : ℕ) (c : Polynomial ℤ)
    (u w : Fin n → PtL (algebraMap κ K a) L) (u0 w0 : Fin n → PtL a F) (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F)
    (Qs : HPlace κ F) (Qs' : HPlace K L) (ι : F →ₐ[κ] K) (Qι : HPlace K L), IsLegendreParameter a →
  (∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z)) →
  (∀ z : K, s.σ (algebraMap K L z) = algebraMap K L (z ^ l ^ (2 * f))) →
  (∀ z : κ, s0.σ (algebraMap κ F z) = algebraMap κ F (z ^ l ^ (2 * f))) →
  (∀ i, IsBaseChangePoint (u0 i) (u i) ∧ IsBaseChangePoint (w0 i) (w i) ∧ IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0) →
  Qs'.1.comap (algebraMap F L) = Qs.1 → (∀ z, Val Qι (algebraMap F L z) (ι z)) →
  ∀ᶠ W : HPlace κ F in Filter.cofinite, ∀ V : ValuationSubring K, IsRationalValuationSubring (k := κ) V → V.comap ι.toRingHom = W.1 →
    ∀ (D : HDiv K L) (D' : HDiv κ F), (QuotientAddGroup.mk D : Pic K L) = FrobeniusCorrespondenceMap _ N c s u w (df Qι Qs') →
      IsDivisorReduction₂ V D D' → (QuotientAddGroup.mk D' : Pic κ F) = FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs)

end PadicSections.G.LocalCurveModels

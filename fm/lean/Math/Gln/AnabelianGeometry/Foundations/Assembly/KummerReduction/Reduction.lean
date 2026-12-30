import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def LinearFactorProduct₃ (y : K) (Fs : Finset k) : K := y * ∏ a ∈ Fs, (y - algebraMap k K a)

def IsMonogenicModelData (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) (th : K) :
    Prop :=
  Transcendental k y ∧ (0 : k) ∉ Fs ∧ IntermediateField.adjoin k {y, th} = ⊤ ∧
  ∃ Fb : Polynomial (Polynomial k), Fb.Monic ∧
    Fb.natDegree = Module.finrank (IntermediateField.adjoin k {y}) K ∧
    (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧
    ∃ u ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th},
      u * (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th = 1

def NonUnitPlacesOfTranslates (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) :
    Set (ValuationSubring K) :=
  {v | v ∈ PlacesOverSubfield (K := K) k ∧ (v.valuation y ≠ 1 ∨ ∃ a ∈ Fs, v.valuation (y - algebraMap k K a) ≠ 1)}

def Rat (X : Src K) : Prop :=
  (∃ (y₀ : K) (F₀ : Finset X.k) (th₀ : K), IsMonogenicModelData X.k y₀ F₀ th₀ ∧ X.S = NonUnitPlacesOfTranslates X.k y₀ F₀) ∧
  ∀ j : Fin X.J, ∃ (ist : Idx X.J X.t), ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0)) ∧
    ∃ (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (ringChar X.k ^ b) ∧ IsMonogenicModelData X.k y Fs th ∧
    X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs ∧
    ∃ Kt : IntermediateField K (AlgebraicClosure K), FiniteDimensional K Kt ∧
      IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt ∧ B.IsFunField X.k Kt ∧
      (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) ∧
      ∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X

def GaloisSideBaseChange : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')) (X : Src K''), SrcAx p X → Far X → Ind X → Free X →
      KummerClassPullback th j K'' X → ∃ (K''' : IntermediateField K' (Cl K')) (X' : Src K'''),
        SrcAx p X' ∧ Far X' ∧ Ind X' ∧ KummerClassPullback th j K''' X' ∧ Rat X'

def AdditiveTeichmullerMapExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p],
    ∃ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om

def ModelsWithoutBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Rat X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∃ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel ∧ TraceFormulaOnWittModel X om X.S Md ∧
      ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
        WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → ∀ j, LetterConditionOnModels Md Mv (Slj X j) j

theorem top' (hZ : KummerSourceDichotomy) (hB : GaloisSideBaseChange) (hY : ReductionHypothesisOfKummer) (hO : AdditiveTeichmullerMapExists) (hM : ModelsWithoutBaseChange) (hT : TgtEx)
    (hC : CoreM) : FiniteFieldElementStatement := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th hth hj hU hS
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  have hI : KummerReductionHypotheses p c th j := ⟨hth, hj1, hj2, hj3, hU, hS⟩
  rcases hZ p hp F c hc ka K' hK th j hI with h | ⟨K'', X, hX, hF, hN, hR, hk⟩
  · exact h
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨K₃, X', hX', hF', hN', hk', hRat⟩ := hB p hp F c hc ka K' hK th j hI K'' X hX hF hN hR hk
    have : Finite X'.k := hX'.1
    have : CharP X'.k p := hX'.2.1
    obtain ⟨om, ha⟩ := hO p X'.k
    obtain ⟨Md, h1, h3, hKJ⟩ := hM p K₃ X' hX' hRat om ha
    obtain ⟨W0, Mv, hW, h2, h4, h5⟩ := hT p K₃ X' hX' om ha
    exact (hC p K₃ X' hX' hF' hN' om ha (hY p F c hc ka K' hK th j hI K₃ X' hX' hk' om) Md h1 h3
      W0 Mv hW h2 h4 h5 (hKJ W0 Mv hW h2 h4 h5)).elim

end KummerReductionSourceData
end G
end PadicSections

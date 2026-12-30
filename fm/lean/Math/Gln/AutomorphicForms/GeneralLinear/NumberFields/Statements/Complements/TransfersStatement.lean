import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter RamanujanSelberg
open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal ringEquivComplexOfIsComplex)
open GeneralLinearForms.SatakeSystemBackground (Par WeakInduction WeakBaseChange)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Fields2
variable {K : Type} [Field K] [NumberField K]

def Automorphic (a : Pl K → Multiset ℂ) : Prop := ∃ Y : RealIsobaricSum K, Y.Unitary ∧ ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)
def Itself {F : Type} [Field F] [TopologicalSpace F] {n : ℕ} (j : GL (Fin n) F →* G K n) : Prop :=
  (∀ φ, IsCuspForm φ → IsEigen φ → (IsTemperedAtPlace j φ ↔ HasAlmostSquareIntegrableCoefficient j φ)) ∧ ((∀ φ, IsCuspForm φ → IsEigen φ → IsTemperedAtPlace j φ) → ∀ φ, IsCuspForm φ → HasAlmostSquareIntegrableCoefficient j φ)

structure Free : Prop where
  itself (K : Type) [Field K] [NumberField K] (n : ℕ) : 0 < n → (∀ v : Pl K, Itself (finitePlaceEmbedding (n := n) v)) ∧
    (∀ (w : InfinitePlace K) hw, Itself (infinitePlaceEmbedding (n := n) w (ringEquivRealOfIsReal hw))) ∧ ∀ (w : InfinitePlace K) hw, Itself (infinitePlaceEmbedding (n := n) w (ringEquivComplexOfIsComplex hw))
  cyclic (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E] : (Module.finrank K E).Prime → WeakInduction K E ∧ WeakBaseChange K E
  artin (K : Type) [Field K] [NumberField K] (r : GaloisRep K ℂ 2) : (Set.range r).Finite → ∃ a, Automorphic a ∧ ∀ᶠ v in cofinite, HasPolynomial r v (monic (a v))
  up (K : Type) [Field K] [NumberField K] (f : Form ℚ) (S a) : f.n = 2 → Par f S a → Automorphic fun w : Pl K => (a (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ))
  down (K : Type) [Field K] [NumberField K] (f : Form K) (S a) : f.n = 2 → Par f S a →
    Automorphic fun v : Pl ℚ => ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 ℚ) = v}, (a w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))

end GeneralLinearForms.MainStatements₂.Fields2

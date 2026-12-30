import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.DeformedThetaIntegrals
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def absA {K : Type} [Field K] [NumberField K] (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : ℝ :=
  ∏ᶠ w : FinitePlaceType K, (nrm K w : ℝ) ^ (Multiplicative.toAdd (WithZero.unzero
    ((Valuation.ne_zero_iff (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ)))).mpr
      (Matrix.GeneralLinearGroup.det (ArtinGalois.Z.cpt w a)).ne_zero)) : ℤ)

def HeadTateGlobal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∀ (Uw : ∀ w : FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)), IsOpenIn U →
      (∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) → (∀ w, w ∉ S → Uw w = RamanujanSelberg.KO w 1) →
    ∀ A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1), (∀ a ∈ A, ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) →
      Set.BijOn (fun a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 => (QuotientGroup.mk a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ U))) A Set.univ →
    ∀ (n : ℕ) (u : Fin n → Kˣ), Subgroup.closure (Set.range u) = U.comap ((ArtinGalois.Z.iK K 1).comp gl1) →
    ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ), Cont (G := Gal K S) χ → IsCrit ι E ιE χ k →
      ∀ᶠ s in far, ∑ a ∈ A, (absA a : ℂ) ^ (-s) *
          ∑' c : Kˣ ⧸ Subgroup.closure (Set.range u),
            ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k) (ArtinGalois.Z.iK K 1 (gl1 c.out)).val *
              (∏ σ, σ (c.out : K) ^ (-k σ)) * (((|Algebra.norm ℚ (c.out : K)| : ℚ) : ℂ) ^ (-s)) =
        bracket ι E ιE S χ k s

end ArtinAllFieldsProofs.Z.X

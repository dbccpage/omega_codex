import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs

def HeadPeriod : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    (∃ Ω' : ({ιE} : Finset (E →+* ℂ)) → ℂ_[p], ArtinSoluble.Z.K.IsPeriod ι ({ιE} : Finset (E →+* ℂ)) Ω') ∧
    (∀ Ω' Ω'' : ({ιE} : Finset (E →+* ℂ)) → ℂ_[p], ArtinSoluble.Z.K.IsPeriod ι ({ιE} : Finset (E →+* ℂ)) Ω' →
      ArtinSoluble.Z.K.IsPeriod ι ({ιE} : Finset (E →+* ℂ)) Ω'' → Ω' = Ω'') ∧
    Ω ι E ιE ≠ 0

def HeadAlgValues : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k → ∀ y, sm ι χ k y ∈ Set.range ι

def HeadIdeles : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (x : w.adicCompletion K), x ≠ 0 →
    ∃ y : (FiniteAdeles₆ K)ˣ, y.val w = x ∧ ∀ w', w' ≠ w → y.val w' = 1

def HeadMeanExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (h : w.adicCompletion K → ℂ), IsLocalSchwartz w h →
    ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
      (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * mean w h = ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out

def HeadPsi : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (IsLocallyConstant (ArtinSoluble.Z.K.psi K) ∧ ∀ x : K, ArtinSoluble.Z.K.psi K (algebraMap K (FiniteAdeles₆ K) x) =
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ K x : ℚ)))) ∧
    ∀ (w : FinitePlaceType K) (x : w.adicCompletion K), Tendsto (fun y : K => ArtinSoluble.Z.K.psi K (ArtinSoluble.Z.K.idem {w} * algebraMap K (FiniteAdeles₆ K) y))
      ((𝓝 x).comap (algebraMap K (w.adicCompletion K))) (𝓝 (localAdditiveCharacter w x))

def HeadPadicEmb : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]), (∃ j : ℂ ≃+* PadicAlgCl p, ι = (algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom) →
    ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (x : FiniteAdeles₆ K),
      Tendsto (fun y : K => ι (σ y)) ((𝓝 x).comap (algebraMap K (FiniteAdeles₆ K))) (𝓝 (ArtinSoluble.Z.K.padicEmb ι σ x))

def HeadLocNorm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] (Q : FinitePlaceType K₁) (w : FinitePlaceType K),
    Over K K₁ Q w → ∀ x : Q.adicCompletion K₁,
      Tendsto (fun y => algebraMap K (w.adicCompletion K) (Algebra.norm K y))
        ((Filter.comap (algebraMap K₁ (Q.adicCompletion K₁)) (nhds x)) ⊓
          ⨅ (Q' : FinitePlaceType K₁) (_ : Q' ≠ Q) (_ : Over K K₁ Q' w), Filter.comap (algebraMap K₁ (Q'.adicCompletion K₁)) (nhds 1))
        (𝓝 (locNorm K K₁ Q w x))

end ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs

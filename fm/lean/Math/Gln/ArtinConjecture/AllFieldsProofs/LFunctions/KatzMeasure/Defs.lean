import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Real Classical
namespace ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

def inv (z : ℂ_[p]) : ℂ := Classical.epsilon fun x : ℂ => ι x = z

abbrev far : Filter ℂ := atTop.comap Complex.re

abbrev nearNeg : Filter ℂ := atBot.comap Complex.re

section field
variable (K : Type) [Field K] [NumberField K]

abbrev FinitePlaceType : Type := HeightOneSpectrum (𝓞 K)
abbrev FiniteAdeles₆ : Type := FiniteAdeleRing (𝓞 K) K

def unitsOut (S : Set (FinitePlaceType K)) : Subgroup (FiniteAdeles₆ K)ˣ :=
  Subgroup.closure {y | ∀ w, (w ∈ S → y.val w = 1) ∧ (w ∉ S → Valued.v (y.val w) = 1)}

def clKer (S : Set (FinitePlaceType K)) : Subgroup (FiniteAdeles₆ K)ˣ :=
  ((Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom).range ⊔ unitsOut K S).topologicalClosure

abbrev Gal (S : Set (FinitePlaceType K)) : Type := (FiniteAdeles₆ K)ˣ ⧸ clKer K S

def cls (S : Set (FinitePlaceType K)) (y : (FiniteAdeles₆ K)ˣ) : Gal K S := QuotientGroup.mk y

def IsUnif (w : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) : Prop :=
  Valued.v (y.val w) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ∧
    ∀ w', w' ≠ w → y.val w' = 1

def nrm (w : FinitePlaceType K) : ℕ := Ideal.absNorm w.asIdeal

end field

section values
variable {G : Type} [CommGroup G] [TopologicalSpace G]

def HasVal (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (χ : G →* ℂ_[p]ˣ) (v : ℂ_[p]) : Prop :=
  ∀ (n : ℕ) (U : OpenSubgroup G), (∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ ^ n) →
    ‖(ArtinSoluble.Iwasawa.proj U θ).coeff.sum (fun g a => (a : ℂ_[p]) * (χ g.out : ℂ_[p])) - v‖ ≤ (p : ℝ)⁻¹ ^ n

def val (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (χ : G →* ℂ_[p]ˣ) : ℂ_[p] := Classical.epsilon (HasVal θ χ)

def Cont (χ : G →* ℂ_[p]ˣ) : Prop := Continuous fun g => (χ g : ℂ_[p])

end values

section type
variable (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
variable (K : Type) [Field K] [NumberField K] [Algebra E K]

def Φ : Finset (K →+* ℂ) := Finset.univ.filter fun σ => σ.comp (algebraMap E K) = ιE

def P : Set (FinitePlaceType K) := {w | ∃ σ ∈ Φ E ιE K, ArtinSoluble.Z.K.Induces ι σ w}

def ConjugateTypePlaces : Set (FinitePlaceType K) := {w | ∃ σ, σ ∉ Φ E ιE K ∧ ArtinSoluble.Z.K.Induces ι σ w}

structure IsLevel (S : Set (FinitePlaceType K)) : Prop where
  finite : S.Finite
  P_sub : P ι E ιE K ⊆ S
  ConjugatePlaces_subset : ConjugateTypePlaces ι E ιE K ⊆ S

def Ω : ℂ_[p] := ArtinSoluble.Z.K.period ι ({ιE} : Finset (E →+* ℂ)) ⟨ιE, Finset.mem_singleton_self _⟩

end type

section weights
variable (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
variable {K : Type} [Field K] [NumberField K] [Algebra E K] {S : Set (FinitePlaceType K)}

def Near (n : ℕ) (y : (FiniteAdeles₆ K)ˣ) : Prop :=
  ∀ w : FinitePlaceType K, ((p : 𝓞 K) ∈ w.asIdeal → Valued.v (y.val w - 1) ≤ Valued.v ((p : w.adicCompletion K) ^ n)) ∧
    ((p : 𝓞 K) ∉ w.asIdeal → y.val w = 1)

def IsAlg (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) : Prop :=
  ∃ n : ℕ, ∀ y, Near (p := p) n y → (χ (cls K S y) : ℂ_[p]) = ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ

def IsCrit (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) : Prop :=
  IsAlg ι χ k ∧ ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)

def sm (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (y : (FiniteAdeles₆ K)ˣ) : ℂ_[p] :=
  (χ (cls K S y) : ℂ_[p]) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ (-k σ)

def Per (k : (K →+* ℂ) → ℤ) : ℂ_[p] :=
  ∏ σ ∈ Φ E ιE K, ((k σ - 1).toNat.factorial : ℂ_[p]) * Ω ι E ιE ^ (-k σ) *
    (ι (2 * π * Complex.I) / Ω ι E ιE) ^ (-k (ComplexEmbedding.conjugate σ))

end weights

section loc
variable {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K)

def mean (h : w.adicCompletion K → ℂ) : ℂ := Classical.epsilon fun c : ℂ =>
  ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
    Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
    (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c = ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out

def IsLocalSchwartz (φ : w.adicCompletion K → ℂ) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ

def localAdditiveCharacter (x : w.adicCompletion K) : ℂ :=
  limUnder ((𝓝 x).comap (algebraMap K (w.adicCompletion K)))
    fun y : K => ArtinSoluble.Z.K.psi K (ArtinSoluble.Z.K.idem {w} * algebraMap K (FiniteAdeles₆ K) y)

def fourier (φ : w.adicCompletion K → ℂ) (u : w.adicCompletion K) : ℂ :=
  (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ) * mean w fun x => φ x * localAdditiveCharacter w (u * x)

def shell (n : ℤ) : Set (w.adicCompletion K) :=
  {x | Valued.v x = ((Multiplicative.ofAdd (-n) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}

def zeta (φ : w.adicCompletion K → ℂ) (c : w.adicCompletion K → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, (nrm K w : ℂ) ^ (-(n : ℂ) * (s - 1)) * mean w ((shell w n).indicator fun x => φ x * c x)

def IsGamma (c : w.adicCompletion K → ℂ) (R : RatFunc ℂ) : Prop :=
  ∀ φ, IsLocalSchwartz w φ → ∃ A B : RatFunc ℂ,
    (∀ᶠ s in far, zeta w φ c s = A.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s))) ∧
    (∀ᶠ s in nearNeg, zeta w (fourier w φ) (fun x => (c x)⁻¹) (1 - s) = B.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s))) ∧
    B = R * A

def gamma (c : w.adicCompletion K → ℂ) (s : ℂ) : ℂ :=
  (Classical.epsilon (IsGamma w c)).eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s))

end loc

section Val
variable (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
variable {K : Type} [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K))

def frob (χ : Gal K S →* ℂ_[p]ˣ) (w : FinitePlaceType K) : ℂ_[p] :=
  Classical.epsilon fun a => ∀ y, IsUnif K w y → (χ (cls K S y) : ℂ_[p]) = a

def smoothCharacterAt (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (w : FinitePlaceType K) (x : w.adicCompletion K) : ℂ :=
  Classical.epsilon fun a => ∀ y : (FiniteAdeles₆ K)ˣ, y.val w = x → (∀ w', w' ≠ w → y.val w' = 1) → inv ι (sm ι χ k y) = a

def PartialLFunction₂ (χ : Gal K S →* ℂ_[p]ˣ) (s : ℂ) : ℂ :=
  ∏' w : {w : FinitePlaceType K // w ∉ S}, (1 - inv ι (frob S χ w.1) * (nrm K w.1 : ℂ) ^ (-s))⁻¹

def bracket (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (s : ℂ) : ℂ :=
  PartialLFunction₂ ι S χ s * ∏ᶠ (w : FinitePlaceType K) (_ : w ∈ P ι E ιE K), (gamma w (smoothCharacterAt ι S χ k w) s)⁻¹

def IsKatz (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S)) : Prop :=
  ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ), Cont χ → IsCrit ι E ιE χ k →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ᶠ s in far, F s = bracket ι E ιE S χ k s) ∧
      val Θ χ = Per ι E ιE k * ι (F 0)

end Val

end ArtinAllFieldsProofs.Z

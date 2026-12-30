import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)

structure Std : Prop where
  alg : ∃ j : ℂ ≃+* PadicAlgCl p, ι = (algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom
  odd : p ≠ 2
  quad : Module.finrank ℚ E = 2
  imag : IsTotallyComplex E
  split : ∃ x : 𝓞 E, ‖ι (ιE x)‖ < 1 ∧ 1 ≤ ‖ι (ComplexEmbedding.conjugate ιE x)‖

section ext
variable (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]

def above (S : Set (FinitePlaceType K)) : Set (FinitePlaceType K₁) :=
  {Q | ∃ w ∈ S, Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal}

def Unram (S : Set (FinitePlaceType K)) : Prop :=
  ∀ Q : FinitePlaceType K₁, Q ∉ above K K₁ S → Q.asIdeal.ramificationIdx (𝓞 K) = 1

def Over (Q : FinitePlaceType K₁) (w : FinitePlaceType K) : Prop := Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal

def locNorm (Q : FinitePlaceType K₁) (w : FinitePlaceType K) (x : Q.adicCompletion K₁) : w.adicCompletion K :=
  limUnder ((Filter.comap (algebraMap K₁ (Q.adicCompletion K₁)) (nhds x)) ⊓
      ⨅ (Q' : FinitePlaceType K₁) (_ : Q' ≠ Q) (_ : Over K K₁ Q' w), Filter.comap (algebraMap K₁ (Q'.adicCompletion K₁)) (nhds 1))
    fun y => algebraMap K (w.adicCompletion K) (Algebra.norm K y)

def IsNorm (S : Set (FinitePlaceType K)) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S) : Prop :=
  ∀ (w : FinitePlaceType K) (b : K₁ˣ) (y₁ : (FiniteAdeles₆ K₁)ˣ) (y : (FiniteAdeles₆ K)ˣ),
    (∀ Q, Over K K₁ Q w → y₁.val Q = algebraMap K₁ (Q.adicCompletion K₁) b) → (∀ Q, ¬ Over K K₁ Q w → y₁.val Q = 1) →
    y.val w = algebraMap K (w.adicCompletion K) (Algebra.norm K (b : K₁)) → (∀ w', w' ≠ w → y.val w' = 1) →
    N (cls K₁ _ y₁) = cls K S y

end ext

def KatzMeasureExistsUnique : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra E K],
    (∀ S, IsLevel ι E ιE K S → ∃! Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S), IsKatz ι E ιE S Θ) ∧
    (∀ S, IsLevel ι E ιE K S → ∀ w, w ∉ S → ∀ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S))
      (Θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K (insert w S))), IsKatz ι E ιE S Θ → IsKatz ι E ιE (insert w S) Θ' →
      ∀ π : Gal K (insert w S) →ₜ* Gal K S, (∀ y, π (cls K _ y) = cls K S y) → ∀ y, IsUnif K w y →
        ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) π Θ' = (1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) (cls K S y)) * Θ) ∧
    (∀ (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      IsAbelianGalois K K₁ → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
      ∀ S, IsLevel ι E ιE K S → Unram K K₁ S → ∀ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S))
        (Θ₁ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K₁ (above K K₁ S))), IsKatz ι E ιE S Θ → IsKatz ι E ιE _ Θ₁ →
        ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N → ∀ χ : Gal K S →* ℂ_[p]ˣ, Cont χ →
          val Θ₁ (χ.comp N.toMonoidHom) =
            u * ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, val Θ (χ * α.1))

def Target : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ),
  Std ι E ιE → KatzMeasureExistsUnique ι E ιE

end ArtinAllFieldsProofs.Z

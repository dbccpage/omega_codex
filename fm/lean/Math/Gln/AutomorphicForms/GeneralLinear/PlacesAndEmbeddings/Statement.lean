import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.PlacesAndEmbeddings
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.WhittakerExponentBound

def Frb (k : Type) {L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] (P : Pl L) (σ : Gal(L/k)) : Prop :=
  (∀ τ : Gal(L/k), Hk.gal τ P = P ↔ τ ∈ Subgroup.zpowers σ) ∧ orderOf σ = P.asIdeal.inertiaDeg (𝓞 k)
def FrobeniusUnramifiedDecompositionGroupCyclic : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L] (N : ℕ) (T : Finset (Pl L)), OvN N T → ∀ P ∉ T, ∃ σ, Frb k P σ
def PlacesAlongEmbeddingTower : Prop := (∀ (k E E' : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra k E] [Algebra k E'] (g : E →ₐ[k] E'),
  (∀ w : Pl E', (gU g w).under (𝓞 k) = w.under (𝓞 k) ∧ w.asIdeal.inertiaDeg (𝓞 k) = (gU g w).asIdeal.inertiaDeg (𝓞 k) * gF g w ∧ 0 < gF g w ∧ ∀ N : ℕ, (N : 𝓞 E) ∈ (gU g w).asIdeal ↔ (N : 𝓞 E') ∈ w.asIdeal) ∧
  (∀ u : Pl E, ∃ w, gU g w = u) ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] (g' : E' →ₐ[k] L) (P : Pl L), gU (g'.comp g) P = gU g (gU g' P))
def PlacesFromEmbeddingsSurjective : Prop := ∀ (k E L : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L] [Algebra k E] [Algebra k L] [IsGalois k L] (P : Pl L), (∀ (g : E →ₐ[k] L) (τ : Gal(L/k)), gU ((τ : L →ₐ[k] L).comp g) (Hk.gal τ P) = gU g P) ∧
  ∀ (_ : E →ₐ[k] L) (w : Pl E), w.under (𝓞 k) = P.under (𝓞 k) → ∃ g : E →ₐ[k] L, gU g P = w
def St_fix : Prop := ∀ (k E L : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L] [Algebra k E] [Algebra k L] [IsGalois k L] (N : ℕ) (T : Finset (Pl L)), OvN N T → ∀ P ∉ T, ∀ σ, Frb k P σ →
  ∀ (g : E →ₐ[k] L) (j : ℕ), (∀ x, (σ ^ j) (g x) = g x) ↔ (gU g P).asIdeal.inertiaDeg (𝓞 k) ∣ j
def St_fib : Prop := ∀ (k E L : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L] [Algebra k E] [Algebra k L] [IsGalois k L] (_ : E →ₐ[k] L) (N : ℕ) (T : Finset (Pl L)), OvN N T → ∀ P ∉ T, ∀ w : Pl E, w.under (𝓞 k) = P.under (𝓞 k) →
  Nat.card {g : E →ₐ[k] L // gU g P = w} = w.asIdeal.inertiaDeg (𝓞 k)

end GeneralLinearForms.PlacesAndEmbeddings

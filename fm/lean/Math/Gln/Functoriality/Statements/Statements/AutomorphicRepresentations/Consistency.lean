import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
open NumberField IsDedekindDomain Matrix Filter
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
def SubCusp : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n), 0 < n → (∀ φ ∈ π.V, HasVanishingConstantTerms φ) →
  ∃ π' : Rep F n, π'.Cuspidal ∧ π'.IsoTo π.W π.V
def SatLink : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (φ : Fam F n),
  π.RecFin rec φ → ∀ v, ((φ.fin v).Unr ↔ ∃ b, π.HasSatakeParameters v b) ∧
    ∀ b, π.HasSatakeParameters v b → ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((φ.fin v).ρ Φ).charpoly.roots = b
def Rep.InfAt {F : Type} [Field F] [NumberField F] {n : ℕ} (π : Rep F n) {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n)
    (l : Multiset ℂ) : Prop := ∀ u, ∀ φ ∈ π.V, capelli j u φ - (l.map (u + ·)).prod • φ ∈ π.W
def InfLink : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (τ : F →+* ℂ) a b l s, π.RecAt τ a →
  ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s → (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ,
    π.InfAt (infinitePlaceEmbedding _ e) (Finset.univ.val.map fun i => s i + l i / 2)) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) →
    π.InfAt (infinitePlaceEmbedding _ e) (Finset.univ.val.map fun i => s i + l i / 2)
def TemperedIffBoundedParameter : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (φ : Fam F n),
  π.Cuspidal → π.Unitary → π.Rec rec φ → (π.Tempered ↔ φ.Tempered) ∧ (∀ v, π.IsTemperedAlong (finitePlaceEmbedding v) ↔ (φ.fin v).IsTemperedParameter) ∧
    (π.RepTemperedAlmostEverywhere ↔ ∀ᶠ v in cofinite, (φ.fin v).IsTemperedParameter)
def JacquetShalikaIsobaricUniqueness : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (m : Fin r → ℕ) (m' : Fin r' → ℕ)
  (σ : ∀ i, Rep F (m i)) (σ' : ∀ j, Rep F (m' j)), (∀ i, (σ i).Cuspidal) → (∀ j, (σ' j).Cuspidal) →
  (∀ᶠ v in cofinite, ∃ (a : Fin r → Multiset ℂ) (a' : Fin r' → Multiset ℂ), (∀ i, (σ i).HasSatakeParameters v (a i)) ∧
    (∀ j, (σ' j).HasSatakeParameters v (a' j)) ∧ ∑ i, a i = ∑ j, a' j) →
  ∃ p : Fin r ≃ Fin r', ∀ i, ∃ h : m' (p i) = m i, (σ i).V = (h ▸ σ' (p i) : Rep F (m i)).V
def RecUnique : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (φ φ' : Fam F n),
  π.Rec rec φ → π.Rec rec φ' → (∀ v, (φ.fin v).Iso (φ'.fin v)) ∧ ∀ τ, Nonempty ((φ.inf τ).Equiv (φ'.inf τ))
def ParameterConsistency : Prop := SubCusp ∧ RecUnique ∧ SatLink ∧ InfLink ∧ TemperedIffBoundedParameter ∧ JacquetShalikaIsobaricUniqueness
end AutomorphicRepresentation

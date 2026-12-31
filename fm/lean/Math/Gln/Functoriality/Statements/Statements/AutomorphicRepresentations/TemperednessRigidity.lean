import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
open NumberField IsDedekindDomain Matrix Filter
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
def TemperednessAtInfinitePlace : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (τ : F →+* ℂ) a, π.Cuspidal → π.Unitary →
  π.RecAt τ a → (HasExponentRealPart a 0 ↔ (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, π.IsTemperedAlong (infinitePlaceEmbedding _ e)) ∧
    ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → π.IsTemperedAlong (infinitePlaceEmbedding _ e))
def GalUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] n (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) (φ φ' : Fam F n),
  φ.Gal ρ → φ'.Gal ρ → φ.Iso φ'
def QuotRigid : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ)
  (σ : ∀ i, Rep F (m i)) (x : Fin r → ℝ) (ψ : Fam F (∑ i, m i)) (P : Rep F (∑ i, m i)),
  ψ.IsIsobaricSum rec σ x → Antitone x → P.Quotient σ → P.Rec rec ψ
def TemperednessAndRigidity : Prop := TemperednessAtInfinitePlace ∧ GalUnique ∧ QuotRigid
end AutomorphicRepresentation

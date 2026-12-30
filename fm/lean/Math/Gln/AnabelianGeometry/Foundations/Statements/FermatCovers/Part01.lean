import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Systems
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantExtension
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SlopeVector

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR RamifiedWittVectors AffineCurveCorrespondences Loc FunctionFieldLFunctionRoots

noncomputable section

def FermatCoversDef6 : Prop := HOd fun p _ N => ∀ (w : ValuationSubring (Ω0 p)) (f : ℕ) (T : Finset (Ω0 p)) (e₀ : ℕ), w.valuation (yy p - 1) < 1 → f = orderOf (p : ZMod N) → (∀ u ∈ T, IsFullyMarkedLevel p N w u) →
  ∃ e ≥ e₀, (∀ u ∈ T, ∀ g ∈ DecompositionOverFiniteField p w (f * 2 ^ e), g u = u) ∧ Dns p N w (f * 2 ^ e)
def PfI : Prop := HPr fun p _ N => ∃ A : FermatSystemFamily p, A.IsAdmissibleSystem N
def PaB : Prop := HFb fun p _ N A C w => ∃ x F₀ t₀, Bas N A C w x F₀ t₀
def PaK : Prop := ForallLocalFieldPair fun p _ N A C w x a F L L' => (∃ (R : Type) (_ : CommRing R) (o : R →+* WittFractionField p L.P) (o' : R →+* WittFractionField p L'.P), Oja L L' o o') ∧
  ∀ σ ν, IsUnramifiedPlaceFixingMap p N w a σ → (∃ β, WordClassOnLine N A w a L σ ν β) ∧ ∃ β', Cx1 A C x F L' σ ν β'
def PaR : Prop := ForallLocalFieldPair fun p _ N A C w x a F L L' => ∀ (R I : Type) [CommRing R] (o : R →+* WittFractionField p L.P) (o' : R →+* WittFractionField p L'.P) (σ : I → RingAut (Ω0 p)) (ν : I → Fin A.r) β β' (n : ℤ) (k : I →₀ R), Oja L L' o o' →
  (∀ i, WordClassOnLine N A w a L (σ i) (ν i) (β i) ∧ Cx1 A C x F L' (σ i) (ν i) (β' i)) →
  (CongruentModFrobeniusCoboundary p 128 n (WittLinearCombination p o β k) 0 → CongruentModFrobeniusCoboundary p 128 n (WittLinearCombination p o' β' k) 0) ∧ (CongrModFrobeniusSubOneRegular p L.ι n (WittLinearCombination p o β k) 0 → CongrModFrobeniusSubOneRegular p L'.ι n (WittLinearCombination p o' β' k) 0)
def PyC : Prop := HFb fun p _ N A C w => ∀ (e : ℕ) (L : HahnSeriesLocalField p) β, Lya w (256 * 2 ^ e) L → WordClassOnLine N A w (256 * 2 ^ e) L 1 A.ν₀ β → Loc.SlopeVectorHypotheses p L.ι 128 L.z β ∧
  (∃ c : ℕ, ∀ k ∈ WittDigitsVanishBelow p 0, (fb p)^[128] k = k → ∃ y ∈ GG p L.ι 1 0 0 ∩ RadiusValuationAtLeast p L.ι 0 (-c), ∀ n, CongruentModFrobeniusCoboundary p 1 n (k * β) y) ∧ ∃ k ∈ WittDigitsVanishBelow p 0, (fb p)^[128] k = k ∧ ∃ n, ¬ CongrModFrobeniusSubOneRegular p L.ι n (k * β) 0
def PaF : Prop := ForallLocalFieldPair fun p _ N A C w x a F L L' => ∀ (R I : Type) [CommRing R] (o : R →+* WittFractionField p L.P) (o' : R →+* WittFractionField p L'.P) (σ : I → RingAut (Ω0 p)) β₀ β β', Oja L L' o o' → WordClassOnLine N A w a L 1 A.ν₀ β₀ →
  (∀ i, WordClassOnLine N A w a L (σ i) A.ν₀ (β i) ∧ Cx1 A C x F L' (σ i) A.ν₀ (β' i)) → ∃ C' : ℕ, ∀ b : ℕ, N / 128 * a ≤ 2 ^ b → Loc.WordFamilyCondition p L.ι L'.ι b 0 (C' * 8 ^ b) o o' L.z L'.z β₀ β β'
def PaM : Prop := HFb fun p _ N A C w => ∀ x F₀ t₀ (e : ℕ), Bas N A C w x F₀ t₀ → Dns p N w (256 * 2 ^ e) →
  ∃ F t, ∃ (L L' : HahnSeriesLocalField p), ∃ e' g W, Lya w (256 * 2 ^ e) L ∧ Lxa x F₀ t₀ (256 * 2 ^ e) F t L' ∧ IsFormalMap₂ N A C w x (256 * 2 ^ e) F L L' e' g W
def PaA : Prop := ForallLocalFieldPair fun p _ N A C w x a F L L' => ∀ e' g W, IsFormalMap₂ N A C w x a F L L' e' g W → algebraMap L'.P (Pka L'.P) (g L.z) ∈ L'.j.range
def PaL : Prop := HFb fun p _ N A C w => ∀ T : Finset (Ω0 p), (∀ u ∈ T, IsFullyMarkedLevel p N w u) → ∃ π : Ω0 p →+* Ω0 p, ∀ u ∈ T, IsPartner₂ p N A.𝒪 A.jp C A.Y A.ρ A.h A.T u (π u)
def PaC : Prop := HFb fun p _ N A C w => ∃ P : MvPolynomial (Fin 2) (k0 p), P ≠ 0 ∧ ∀ u S S', IsPartner₂ p N A.𝒪 A.jp C A.Y A.ρ A.h A.T u S → IsPartner₂ p N A.𝒪 A.jp C A.Y A.ρ A.h A.T u S' → SameInseparabilityDegree p S S' →
  MvPolynomial.aeval ![S, S'] P = 0 ∧ ∀ e : k0 p, S' * (S - 1) = (e : Ω0 p) * (S * (S' - 1)) → S' = S

end

end FermatCoverSystems
end G
end PadicSections

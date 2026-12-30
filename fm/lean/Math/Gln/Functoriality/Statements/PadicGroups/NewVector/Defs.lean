import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
open NumberField IsDedekindDomain Matrix Filter Polynomial
noncomputable section
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf tρ tΛ emb f0 QuotientZetaIntegral Xs lR)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (cN)
open BaseChangeAndInduction.S1 (UnramifiedPrincipalSeries₂ IsFixedVectorAtLevel)
open AutomorphicComparison (Rp)
section defs
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GG (m + 1) v) V) (Λ : V →ₗ[ℂ] ℂ)
def IsIntegralGLFixed (y : V) : Prop := ∀ κ ∈ IntegralGLSubgroup v (Fin m), π (emb m.le_succ κ) y = y
def torusWhittakerCoeff (y : V) (μ : Fin m → ℤ) : ℂ := (δnh v μ : ℂ)⁻¹ * Wf π Λ y (emb m.le_succ (tμ m v μ))
def zetaSeriesCoeff (y : V) (N : ℤ) (t : Fin m → ℂ) : ℂ :=
  Xs v (-(1 / 2)) ^ N * ∑ᶠ μ ∈ {μ : Fin m → ℤ | Antitone μ ∧ ∑ i, μ i = N}, torusWhittakerCoeff π Λ y μ * schur μ t
def scaledProduct (P : ℂ[X]) (t : Fin m → ℂ) : ℂ[X] := ∏ j, P.comp (C (t j) * X)
def normalizedZetaCoeff (P : ℂ[X]) (y : V) (N : ℤ) (t : Fin m → ℂ) : ℂ :=
  ∑ i ∈ Finset.range (m * P.natDegree + 1), (scaledProduct P t).coeff i * zetaSeriesCoeff π Λ y (N - i) t
def normalizedZetaTotal (P : ℂ[X]) (y : V) (t : Fin m → ℂ) : ℂ := ∑ᶠ N, normalizedZetaCoeff π Λ P y N t
def Tor (t : Fin m → ℂ) : Prop := ∀ i, t i ≠ 0
def Uni (t : Fin m → ℂ) : Prop := ∀ i, ‖t i‖ = 1
def SymL (G : (Fin m → ℂ) → ℂ) : Prop := (∃ (p : MvPolynomial (Fin m) ℂ) (N : ℕ), ∀ t, Tor t → G t * (∏ i, t i) ^ N = MvPolynomial.eval t p) ∧
  ∀ (s : Equiv.Perm (Fin m)) t, Tor t → G (t ∘ s) = G t
def esym (i : ℕ) (t : Fin m → ℂ) : ℂ := (Finset.univ.val.map t).esymm i
structure SphericalVectorData (ψ : AddChar (Fv F v) Circle) (z : Fin m → ℂ) (Λ' : (UnramifiedPrincipalSeries₂ v z).Y →ₗ[ℂ] ℂ) (y' : (UnramifiedPrincipalSeries₂ v z).Y) : Prop where
  ws : LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional (UnramifiedPrincipalSeries₂ v z).π ψ Λ'
  sg : centralCharacterNegOne (UnramifiedPrincipalSeries₂ v z) = 1
  cs : IsCasselmanShalika ψ (fun i => Xs v (z i)) (Wf (UnramifiedPrincipalSeries₂ v z).π Λ' y')
  fx : ∀ κ ∈ IntegralGLSubgroup v (Fin m), (UnramifiedPrincipalSeries₂ v z).π κ y' = y'
  gen : Submodule.span ℂ (Set.range fun g => (UnramifiedPrincipalSeries₂ v z).π g y') = ⊤
def KOne (v : Pl F) (n l : ℕ) : Set (GG n v) := {k | k ∈ IntegralGLSubgroup v (Fin n) ∧
  ∀ a b : Fin n, a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) (Fv F v)) a b‖ ≤ qv v ^ (-(l : ℤ))}
end defs
structure Dat (x : WeilDeligneTheory.Pt) (m : ℕ) (ρ : Rp (GG (m + 1) x.v)) (ψ : AddChar x.K Circle) (Λ : ρ.Y →ₗ[ℂ] ℂ) (P Pd : ℂ[X]) (c : ℂ)
    (f : ℤ) : Prop where
  pos : 0 < m
  ws : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ
  unr : Unram x.v ψ
  le : HasPairLAndEpsilonFactors ρ (LocalCoefficients.chr x 1) ψ P Pd fun s => c * Xs x.v s ^ f
  ne : c ≠ 0
def ForallNewVectorData (Q : ∀ (x : WeilDeligneTheory.Pt) (m : ℕ) (ρ : Rp (GG (m + 1) x.v)), AddChar x.K Circle → (ρ.Y →ₗ[ℂ] ℂ) → ℂ[X] → ℂ[X] → ℂ → ℤ → Prop) : Prop :=
  ∀ x m ρ ψ Λ P Pd c f, Dat x m ρ ψ Λ P Pd c f → Q x m ρ ψ Λ P Pd c f
def SphericalVectorExists : Prop := ∀ (x : WeilDeligneTheory.Pt) m (ψ : AddChar x.K Circle) (z : Fin m → ℂ), Continuous ψ → Unram x.v ψ →
  Antitone (fun i => (z i).re) → ∃ Λ' y', SphericalVectorData ψ z Λ' y'
def LFactorLanglandsOrder : Prop := ForallNewVectorData fun x m ρ ψ _ P _ _ _ => ∀ (z : Fin m → ℂ) Q Qd η, Antitone (fun i => (z i).re) →
  LEpsilonFactorsOfLt ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η → Q = scaledProduct P fun i => Xs x.v (z i)
def LEpsilonUnitaryPrincipalSeries : Prop := SupercuspidalCorrespondenceExists → ForallNewVectorData fun x m ρ ψ _ _ Pd c f => ∀ (z : Fin m → ℂ) Q Qd η, (∀ i, (z i).re = 0) →
  LEpsilonFactorsOfLt ρ (UnramifiedPrincipalSeries₂ x.v z) ψ Q Qd η → Qd = scaledProduct Pd (fun i => (Xs x.v (z i))⁻¹) ∧
    ∀ s, η s = c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ (m * f)
def Ser : Prop := ∀ (x : WeilDeligneTheory.Pt) m (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GG (m + 1) x.v) V) ψ Λ y,
  LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ → Unram x.v ψ → IsIntegralGLFixed π y → (∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ) ∧
  (∃ L : ℕ, ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) ∧ (∀ N, SymL (zetaSeriesCoeff π Λ y N)) ∧
  (∀ N t (u : ℂ), Tor t → u ≠ 0 → zetaSeriesCoeff π Λ y N (u • t) = u ^ N * zetaSeriesCoeff π Λ y N t) ∧
  ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (GG m x.v) V') Λ' y' t, LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional π' ψ⁻¹ Λ' →
    IsCasselmanShalika ψ⁻¹ t (Wf π' Λ' y') → ∀ᶠ s in lR, HasSum (fun N : ℤ => zetaSeriesCoeff π Λ y N t * Xs x.v s ^ N)
      (QuotientZetaIntegral (1 / 2) (f0 π Λ π' Λ' m.le_succ (y, y')) s)
def SphericalWhittakerDual₂ : Prop := ∀ (x : WeilDeligneTheory.Pt) m (V' : Type) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (GG m x.v) V') ψ Λ' y' t,
  Unram x.v ψ → Tor t → IsCasselmanShalika ψ t (Wf π' Λ' y') → IsCasselmanShalika ψ⁻¹ (fun i => (t i)⁻¹) (Wf (tρ π') (tΛ π' Λ') y')
def LaurentMultipleCoefficients : Prop := ∀ (x : WeilDeligneTheory.Pt) (b : ℤ → ℂ) (L : ℤ) (D : ℂ[X]) (M : ℕ) (Ψ e : ℂ → ℂ), (∀ N < L, b N = 0) → D.natDegree < M →
  (∀ᶠ s in lR, HasSum (fun N : ℤ => b N * Xs x.v s ^ N) (Ψ s)) → Quot x.v D Ψ e →
  (Function.support fun N : ℤ => ∑ i ∈ Finset.range M, D.coeff i * b (N - i)).Finite ∧
    ∀ s, e s = ∑ᶠ N : ℤ, (∑ i ∈ Finset.range M, D.coeff i * b (N - i)) * Xs x.v s ^ N
def FeC : Prop := ForallNewVectorData fun x m ρ _ Λ P Pd c f => ∀ y t N, IsIntegralGLFixed ρ.π y → Uni t →
  normalizedZetaCoeff (tρ ρ.π) (tΛ ρ.π Λ) Pd y (-(N + m * f)) (fun i => (t i)⁻¹) * Xs x.v (-1) ^ (N + m * f) = c ^ m * (∏ i, t i) ^ f * normalizedZetaCoeff ρ.π Λ P y N t
def Vanish : Prop := ∀ m (G : (Fin m → ℂ) → ℂ), (∃ (p : MvPolynomial (Fin m) ℂ) (N : ℕ), ∀ t, Tor t →
  G t * (∏ i, t i) ^ N = MvPolynomial.eval t p) → (∀ t, Uni t → G t = 0) → ∀ t, Tor t → G t = 0
def NormalizedZetaSymmetricFinite : Prop := ForallNewVectorData fun _ _ ρ _ Λ P _ _ _ => ∀ y, IsIntegralGLFixed ρ.π y → (∀ N, SymL (normalizedZetaCoeff ρ.π Λ P y N)) ∧
  (∃ A B : ℤ, ∀ N t, Tor t → normalizedZetaCoeff ρ.π Λ P y N t ≠ 0 → A ≤ N ∧ N ≤ B) ∧ SymL (normalizedZetaTotal ρ.π Λ P y) ∧
  ((∀ t, Tor t → normalizedZetaTotal ρ.π Λ P y t = 1) → ∀ N t, Tor t → normalizedZetaCoeff ρ.π Λ P y N t = if N = 0 then 1 else 0)
def Hecke : Prop := ForallNewVectorData fun _ m ρ _ Λ _ _ _ _ => ∀ y, IsIntegralGLFixed ρ.π y →
  (∀ i ≤ m, ∃ y₁, IsIntegralGLFixed ρ.π y₁ ∧ ∀ N t, Tor t → zetaSeriesCoeff ρ.π Λ y₁ N t = esym i t * zetaSeriesCoeff ρ.π Λ y (N - i) t) ∧
  ∃ y₁, IsIntegralGLFixed ρ.π y₁ ∧ ∀ N t, Tor t → zetaSeriesCoeff ρ.π Λ y₁ N t * ∏ i, t i = zetaSeriesCoeff ρ.π Λ y (N + m) t
def NoZero : Prop := ForallNewVectorData fun _ _ ρ _ Λ P _ _ _ => ∀ t, Tor t → ∃ y, IsIntegralGLFixed ρ.π y ∧ normalizedZetaTotal ρ.π Λ P y t ≠ 0
def Null : Prop := ∀ m (I : Submodule ℂ ((Fin m → ℂ) → ℂ)), (∀ G ∈ I, SymL G) →
  (∀ G ∈ I, ∀ i ≤ m, ∃ G' ∈ I, ∀ t, Tor t → G' t = esym i t * G t) → (∀ G ∈ I, ∃ G' ∈ I, ∀ t, Tor t → G' t * ∏ i, t i = G t) →
  (∀ t, Tor t → ∃ G ∈ I, G t ≠ 0) → ∃ G ∈ I, ∀ t, Tor t → G t = 1
def Essential : Prop := ForallNewVectorData fun _ _ ρ _ Λ P _ _ _ => ∃ y, IsIntegralGLFixed ρ.π y ∧ ∀ N t, Tor t → normalizedZetaCoeff ρ.π Λ P y N t = if N = 0 then 1 else 0
def Supp : Prop := ∀ (x : WeilDeligneTheory.Pt) k (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GG (k + 1 + 1) x.v) V) ψ Λ y
  (P : ℂ[X]) (C : ℂ) (l : ℤ), LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ → Unram x.v ψ → IsIntegralGLFixed π y → P.eval 0 = 1 →
  (∀ N t, Uni t → normalizedZetaCoeff π Λ P y N t = if N = (k + 1 : ℕ) * l then C * (∏ i, t i) ^ l else 0) →
  (∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → l ≤ μ (Fin.last k)) ∧ (C = 0 → y = 0)
def Grp : Prop := ∀ (x : WeilDeligneTheory.Pt) k (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GG (k + 1 + 1) x.v) V) ψ Λ y (l : ℕ),
  LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ → Unram x.v ψ → ((∀ g ∈ KOne x.v (k + 1 + 1) l, π g y = y) ↔ IsIntegralGLFixed π y ∧
    (∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → 0 ≤ μ (Fin.last k)) ∧ ∀ μ, torusWhittakerCoeff (tρ π) (tΛ π Λ) y μ ≠ 0 → -(l : ℤ) ≤ μ (Fin.last k))
def NewVectorTheorem : Prop := ForallNewVectorData fun x m ρ _ Λ _ _ _ f => ∀ a : ℕ, f = a → (∃ y, Λ y ≠ 0 ∧ ∀ g ∈ KOne x.v (m + 1) a, ρ.π g y = y) ∧
  ∀ (l : ℕ) y, (∀ g ∈ KOne x.v (m + 1) l, ρ.π g y = y) → (l < a → y = 0) ∧ (l = a → Λ y = 0 → y = 0)
end WeilDeligneDictionary.GenericNewVector

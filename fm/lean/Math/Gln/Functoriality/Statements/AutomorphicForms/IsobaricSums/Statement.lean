import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
open RamanujanSelberg AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def InfAlong (π : AutomorphicRepresentation.Rep F n) {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n) (l : Multiset ℂ) : Prop :=
  l.card = n ∧ ∀ u, ∀ φ ∈ π.V, capelli j u φ - (l.map (u + ·)).prod • φ ∈ π.W
def HasInfinitesimalCharacterAt (π : AutomorphicRepresentation.Rep F n) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, InfAlong π (infinitePlaceEmbedding _ e) l) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    InfAlong π (infinitePlaceEmbedding _ e) l
def InfConst : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, AutomorphicRepresentation.Rep F (m i))
  (P : AutomorphicRepresentation.Rep F (∑ i, m i)), (∀ i, (σ i).Cuspidal) → P.Constituent σ →
  ∀ τ (l : Fin r → Multiset ℂ), (∀ i, HasInfinitesimalCharacterAt (σ i) τ (l i)) → HasInfinitesimalCharacterAt P τ (∑ i, l i)
def Realises (S : RealIsobaricSum F) (P : AutomorphicRepresentation.Rep F S.rank) : Prop :=
  (∃ σ : ∀ i, AutomorphicRepresentation.Rep F (S.f i).n, P.Constituent σ ∧ ∀ i, (σ i).Cuspidal ∧ (σ i).HasCentralExponent₃ (S.x i) ∧
    (∀ v a, Sat v (S.f i).φ a → (σ i).HasSatakeParameters v (a.map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ))) ∧
    ∀ τ l, HasInfinitesimalCharacter τ (S.f i).φ l → HasInfinitesimalCharacterAt (σ i) τ (l.map fun z : ℂ => z + S.x i)) ∧
  (∀ v a, S.HasIsobaricSatakeParameters v a → P.HasSatakeParameters v a) ∧ ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → HasInfinitesimalCharacterAt P τ l
def IsobaricSumAutomorphic : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : RealIsobaricSum F), ∃ P, Realises S P
section clauses
variable (F) (K : Type) [Field K] [NumberField K] [Algebra F K]
def IsobaricAutomorphicInduction : Prop := ∀ f : Form K, ∃ (S : RealIsobaricSum F) (P : AutomorphicRepresentation.Rep F S.rank),
  S.rank = f.n * Module.finrank F K ∧ S.Unitary ∧ Realises S P ∧
  (∀ (v : Pl F) (b : Pl K → Multiset ℂ),
    (∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ Sat w f.φ (b w)) →
    P.HasSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))) ∧
  ∀ (τ : F →+* ℂ) (l : (K →+* ℂ) → Multiset ℂ), (∀ τ', τ'.comp (algebraMap F K) = τ → HasInfinitesimalCharacter τ' f.φ (l τ')) →
    HasInfinitesimalCharacterAt P τ (∑ τ' with τ'.comp (algebraMap F K) = τ, l τ')
def IsobaricBaseChangeRealised : Prop := ∀ f : Form F, ∃ (S : RealIsobaricSum K) (P : AutomorphicRepresentation.Rep K S.rank), S.rank = f.n ∧ S.Unitary ∧ Realises S P ∧
  (∀ (w : Pl K) a, Sat (w.under (𝓞 F)) f.φ a → P.HasSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
  ∀ (τ : K →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F K)) f.φ l → HasInfinitesimalCharacterAt P τ l
def IsobaricTensorProduct₂ : Prop := ∀ f f' : Form F, ∃ (S : RealIsobaricSum F) (P : AutomorphicRepresentation.Rep F S.rank), S.rank = f.n * f'.n ∧ Realises S P ∧
  (∀ v a a', Sat v f.φ a → Sat v f'.φ a' → P.HasSatakeParameters v (a.bind fun z => a'.map (z * ·))) ∧
  (f.IsTemperedAtAlmostAllPlaces ∨ f'.IsTemperedAtAlmostAllPlaces → S.Unitary ∧
    ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → HasInfinitesimalCharacterAt P τ (l.bind fun z => l'.map (z + ·)))
def IsobaricSymmetricPower : Prop := ∀ f : Form F, f.n = 2 → ∀ k : ℕ, ∃ (S : RealIsobaricSum F) (P : AutomorphicRepresentation.Rep F S.rank),
  S.rank = k + 1 ∧ S.Unitary ∧ Realises S P ∧
  (∀ v α β, Sat v f.φ {α, β} → P.HasSatakeParameters v ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)) ∧
  ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → HasInfinitesimalCharacterAt P τ ((Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t)
end clauses
def TransfersAut : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], IsobaricTensorProduct₂ F ∧ IsobaricSymmetricPower F ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → IsobaricAutomorphicInduction F K ∧ IsobaricBaseChangeRealised F K
end IsobaricSumTheory
end

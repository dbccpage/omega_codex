import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymmetricPowerDeduction.Loc WeilDeligneTheory
open Lc (Emb)
structure IsSch (x : Pt) (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* Mat n ℂ)) : Prop where
  irr : ∀ n ρ, SC ρ → Smooth (s n ρ) ∧ Irred (s n ρ)
  inj : ∀ n ρ ρ', SC ρ → SC ρ' → (IsIsomorphicRep ρ ρ' ↔ ch (s n ρ) = ch (s n ρ'))
  surj : ∀ n (τ : x.W →* Mat n ℂ), Smooth τ → Irred τ → ∃ ρ, SC ρ ∧ ch (s n ρ) = ch τ
  tw : ∀ n ρ (χ : x.Kˣ →* ℂˣ), SC ρ → Continuous χ →
    ch (s n (twC ρ (χ.comp GeneralLinearGroup.det))) = ch (s n ρ) * chQ x χ
  cc : ∀ n ρ ω, SC ρ → IsLocalCentralCharacter ρ ω → ∀ w, (s n ρ w).det = ω (weilReciprocityMap x w)
  dual : ∀ n ρ ρ', SC ρ → SC ρ' → IsDual ρ ρ' → ∀ g, ch (s n ρ') g = ch (s n ρ) g⁻¹
  pairL : ∀ n m ρ ρ' ψ P, SC ρ → SC ρ' → GoodPsi x ψ → LF ρ ρ' ψ P →
    ∀ z, evq x.v P z = ParameterLFactorInv (parameterOfCharacter x (ch (s n ρ) * ch (s m ρ'))) z
  pairE : ∀ n m ρ ρ' ψ P Pd ε, SC ρ → SC ρ' → GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε →
    ∀ z, ε z = epsPsi x ψ (parameterOfCharacter x (ch (s n ρ) * ch (s m ρ'))) z
def SupercuspidalCorrespondenceExists : Prop := ∀ x : Pt, ∃ s, IsSch x s
section
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def InD (ρ : Rp (GLv ι v)) (e : ℝ) : Prop := ∃ δ : SymplecticTransfer.SqInt v ι, IsIsomorphicRep ρ ((AutomorphicComparison.squareIntegrableRep δ).tw e)
def IsStandardOrder (β : SymplecticTransfer.Blocks n) (d : ∀ i, Rp (GLv (β.B i) v)) : Prop :=
  ∃ e : Fin β.r → ℝ, Antitone e ∧ ∀ i, InD (d i) (e i)
def IsBlockPermutation {β β' : SymplecticTransfer.Blocks n} (d : ∀ i, Rp (GLv (β.B i) v)) (d' : ∀ i, Rp (GLv (β'.B i) v))
    (s : Fin β.r ≃ Fin β'.r) : Prop := ∀ i, ∃ f : β'.B (s i) ≃ β.B i, IsIsomorphicRep (reidx f (d i)) (d' (s i))
end
structure PadicLanglandsClassification : Prop where
  sub : ∀ (x : Pt) (n : ℕ) (β β' : SymplecticTransfer.Blocks n) (d : ∀ i, Rp (GLv (β.B i) x.v)) d' (s : Fin β.r ≃ Fin β'.r) ρ ρ',
    0 < n → IsStandardOrder β d → IsBlockPermutation d d' s → (∀ i, (s i : ℕ) + i + 1 = β.r) → Rp.Good ρ → Rp.Good ρ' →
    Quo (ParabolicInducedSpace β d 0) ρ → Emb (ParabolicInducedSpace β' d' 0) ρ' → IsIsomorphicRep ρ ρ'
  inj : ∀ (x : Pt) (n : ℕ) (β β' : SymplecticTransfer.Blocks n) (d : ∀ i, Rp (GLv (β.B i) x.v)) d' ρ ρ',
    0 < n → IsStandardOrder β d → IsStandardOrder β' d' → Rp.Good ρ → Rp.Good ρ' → Quo (ParabolicInducedSpace β d 0) ρ → Quo (ParabolicInducedSpace β' d' 0) ρ' →
    (IsIsomorphicRep ρ ρ' ↔ ∃ s, IsBlockPermutation d d' s)
  surj : ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good →
    ∃ β d, IsStandardOrder β d ∧ Quo (ParabolicInducedSpace β d 0) ρ
def ZelevinskySegmentUniqueQuotient : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ Δ' : Rp (GLv (Fin n) x.v)), IsSeg σ k Δ →
  (IsSeg σ k Δ' → IsIsomorphicRep Δ Δ') ∧ ∀ (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)), β.r = k + 1 →
    (∀ i, ∃ e, π i = reidx e σ) → Δ'.Good → Emb (ParabolicInducedSpace β π fun i => rhoB β.r i) Δ' → IsIsomorphicRep Δ Δ'
def QuasiSquareIntegrableIffSegment : Prop := ∀ (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)), Nonempty ι → ρ.Good →
  ((∃ e, InD ρ e) ↔ ∃ Δ : Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ))
def UnlinkedSegmentsIrreducible : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) Δ, IsSegmentQuotientFamily β π Δ →
  (∀ i j, ¬ (Δ i).Linked (Δ j)) → IrrFn (ParabolicInducedSpace β π 0)
end AutomorphicRepresentationsGL

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Classical

section ts
variable {p : ℕ} [Fact p.Prime]

def IsPlaceInducedBy (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p) (v : RamanujanSelberg.Pl k) : Prop :=
  ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ ‖C.B.j (toAbsoluteGalois p g ((x : k) : Qb))‖ < 1

def EmbeddingLiesOver (ι : PadicAlgCl p ≃+* ℂ) {k : DworkFamily.St.Fld} [NumberField k] (v : RamanujanSelberg.Pl k) (τ : k →+* ℂ) : Prop :=
  ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ ‖ι.symm (τ x)‖ < 1

def triv (b : ℕ) {k : DworkFamily.St.Fld} [NumberField k] (v : RamanujanSelberg.Pl k) : Multiset ℂ :=
  (Multiset.range (2 * b + 1)).map fun j => (RamanujanSelberg.q v : ℂ) ^ ((b : ℤ) - j)

def localEmbeddingWeights (C : Const p) (w : ℕ) (γ : PadicAbsoluteGaloisGroup₂ p) : Multiset ℤ := Finset.univ.val.map fun i => -hodge C w γ i

structure IsWeightedTowerOfRank (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) : Prop where
  rank : Tw.N = C.N
  gap : C.κ ≤ Tw.Gap + 1
  v1 : g₁ ∈ C.B.LimitFieldOfE ∧ C.Moves g₁
  sf : Tw.Sf = ∅
  sd : ∀ v, v ∈ Tw.Sd ↔ IsPlaceInducedBy C k g₁ v ∨ ∃ v', IsPlaceInducedBy C k g₁ v' ∧ UnitaryTraceFormula.IsConjugatePlace v' v
  wtOff : ∀ τ, (∀ v ∈ Tw.Sd, ¬ EmbeddingLiesOver ι v τ) → Tw.l τ = ArtinGalois.Data.stepWeights C.b C.κ
  wt1 : ∀ τ v (γ : PadicAbsoluteGaloisGroup₂ p), IsPlaceInducedBy C k g₁ v → EmbeddingLiesOver ι v τ → (∀ x : k, ι.symm (τ x) = γ (C.B.j (toAbsoluteGalois p g₁ (x : Qb)))) →
    Tw.l τ = localEmbeddingWeights C w γ

structure Cong (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (f : RamanujanSelberg.Form k) : Prop where
  split : ∀ v : RamanujanSelberg.Pl k, v ∉ Tw.S → ArtinGalois.FieldTowers.IsSplitPlace k v → (p : 𝓞 k) ∉ v.asIdeal → ∀ a, RamanujanSelberg.Sat v f.φ a →
    ∀ i, ‖ι.symm (a.esymm i - (triv C.b v).esymm i)‖ < 1
  ord : ∀ v : RamanujanSelberg.Pl k, v ∉ Tw.S → (∃ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 ∧ IsPlaceInducedBy C k g v) → ∀ a, RamanujanSelberg.Sat v f.φ a →
    ∀ f' : ℕ, RamanujanSelberg.q v = (p : ℝ) ^ f' → ∀ i, 0 < i → i < C.N →
      ‖(p : PadicAlgCl p) ^ (f' * (C.κ * i * (C.N - i) / 2)) * ι.symm ((a.map (·⁻¹)).esymm i)‖ = 1

structure Good (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) : Prop where
  tw : IsWeightedTowerOfRank C k w ι Tw g₁
  mem : Tw.Member e t f
  sc : ∀ v ∈ Tw.Sd, ArtinGalois.Aut.IsSupercuspidalAt v f.φ
  cong : Cong C k ι Tw f

def CountGoodP (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∃ (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p), IsWeightedTowerOfRank C k w ι Tw g₁ ∧ ∃ δ > (0 : ℝ), ∀ᶠ e in Filter.atTop,
    (Tw.Floor e).Finite ∧ δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤
      {t ∈ Tw.Floor e | ∃ f, Good C k w ι Tw g₁ e t f}.ncard

def LinkedOfGoodP (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∀ (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k), Good C k w ι Tw g₁ e t f →
    ∃ r : DworkFamily.St.Rep p C.N, Linked C k w ι f r
end ts
end ArtinAllFieldsProofs.EligibleFormCount.Count

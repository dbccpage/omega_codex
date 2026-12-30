import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

structure Nice (N T : Set (Place p)) (X : Set (Z.Twist K)) (y : Z.Twist K → 𝕌 p) : Prop where
  hol : ∀ χ ∈ X, ∀ (σ : Type) [Fintype σ] (γ : Z.Coords K σ), Z.UnrOut T γ →
    P.HolOn {ξ : P.Chars p σ | χ * ξ.comp γ ∈ X} fun ξ => y (χ * ξ.comp γ)
  bdd : ∀ χ ∈ X, ∀ (σ : Type) [Fintype σ] (γ : Z.Coords K σ), Z.UnrOut (T \ N) γ →
    ∃ a, P.Bdd a ∧ ∀ ξ : P.Chars p σ, y (χ * ξ.comp γ) = P.ev a ξ

variable (B T) in
def IsAlgPt (χ : Z.Twist K) (k : GQ → ℤ) : Prop := ∃ S χ', IsAlgSeq B T χ k S χ'

variable (F τ) in
def both : Set GQ := F.embeddingsOver₂ τ ∪ F.embeddingsOver₂ (Qb.conj * τ)

variable (F τ) in
def Dominant (n : ℤ) (k : GQ → ℤ) : Prop := ∀ g ∉ both F τ, (g ∈ B.E → n ≤ k g) ∧ (g ∉ B.E → k g ≤ -n)

structure IsNum {ν ι : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] (V : MatRep K.toSubgroup ν (Qp p))
    (C : Set (K.toSubgroup → ν → Qp p)) (Q : ι → Marked p) (ℓ : ι → ν → Qp p) (D : Finset ι → 𝕌 p) : Prop where
  zero : ∀ J, D J ≠ 0 ↔ ∀ h ∈ C, (∀ i, sf K Q ℓ h (Charts.sel J i) = 0) → h ∈ LinearMap.range (cobd V.lin)
  ratio : ∀ h : ι → K.toSubgroup → ν → Qp p, (∀ j, h j ∈ C) → ∀ J J',
    emb (Matrix.of fun i j => sf K Q ℓ (h j) (Charts.sel J' i)).det * D J = emb (Matrix.of fun i j => sf K Q ℓ (h j) (Charts.sel J i)).det * D J'

variable (fr : Frame t K) (S T) (χ : Z.Twist K)

def rankOneFlipCocycles : Set (K.toSubgroup → Unit → Qp p) := {h | h ∈ (MatRep.ofChar χ.toMonoidHom).selmerCocyclesTrivialOn ℤ_[p] T (etale t S) ∧
  ∀ i, (fun s => h (inK _ (decAt B (fr.base i) s)) ()) ∈ fr.sub (B.P false) χ i}

structure Reg : Prop where
  strict : ∀ w ∈ etale t S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ χ g ≠ 1
  relaxed : ∀ w ∈ above p (B.P false), ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ (χ g : Qp p) ≠ algebraMap ℤ_[p] _ (ArtinSoluble.eps p g)
  atP : ∀ i, fr.place i ∈ above p (B.P false) → ¬ P.HasBePeriod (fr.H i) (P.ofChar (epsL / fr.loc χ i))
  atPbar : ∀ i, fr.place i ∉ above p (B.P false) → ¬ P.HasBePeriod (fr.H i) (P.ofChar (fr.loc χ i))

end ArtinSoluble.C.Mix.HolomorphicIdentity

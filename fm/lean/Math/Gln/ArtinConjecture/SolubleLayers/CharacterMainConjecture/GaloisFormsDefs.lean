import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
noncomputable section
namespace ArtinSoluble.C.Gal
open Matrix Lines

section
variable {A R I G ι σ : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

abbrev val (c : G →₀ R) (y : G → R) : R := Finsupp.linearCombination R y c

def app (Δ : (ι → G) → R) (c : ι → G →₀ R) : R := ∑ g ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (g i)) * Δ g

def IsDet (F : Families A R I Unit) (e : G → I) (Δ : (ι → G) → R) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (D : Matrix n (n ⊕ ι) R) (u : _), Presents F D u ∧
    ∀ g, Δ g = (fromRows D (.of fun i => u (e (g i)) ())).det

variable (A) [Group G] [TopologicalSpace G]

abbrev IsLocDet (r : MatRep G Unit R) (d : (Option ι → G) → R) : Prop := IsDet (r.cocycleFam A ∅) id d

def IsDagger (χ : G → R) (d : (Option (σ ⊕ ι) → G) → R) (h : σ → G → R) (c : ι → G →₀ R) : Prop :=
  (∀ i, val (c i) (χ - 1) = 0) ∧ ∀ g : Option σ → G,
    app d (Option.elim' (.single (g none) 1) (Sum.elim (fun j => .single (g (some j)) 1) c)) =
      (Matrix.of fun i j => Option.elim' (χ - 1) h j (g i)).det
end

variable {p : ℕ} (A : Type) {R ι σ : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] {K : LimitField p}

structure Defect (K : LimitField p) (S Z : Set (Place p)) (z : Place p) (r : ℕ) : Prop where
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  stable : IsStable K Z
  subset : Z ⊆ S
  mem : z ∈ Z
  count : ∃ (n : ℕ) (v : Fin n → Place p), IsReps K (Z ∩ pPlaces p) v ∧ ∑ i, (v i).locDeg K + r = K.toSubgroup.index / 2

abbrev IsGal (ρ : MatRep K.toSubgroup Unit R) (T Z : Set (Place p)) (z : Place p) (Δ : (ι → 𝔾 p) → R) : Prop :=
  IsDet (ρ.H1 A T Z) (fun g => (z, inK K.toSubgroup g • z)) Δ

abbrev evalChainOnCocycle {H : Subgroup (𝔾 p)} (c : 𝔾 p →₀ R) (h : H → Unit → R) : R := val c fun g => h (inK H g) ()

structure IsCycle (ρ : MatRep K.toSubgroup Unit R) (D : Subgroup (𝔾 p)) (c : 𝔾 p →₀ R) : Prop where
  mem : ∀ g ∈ c.support, g ∈ D ⊓ K.toSubgroup
  zero : evalChainOnCocycle c (cobd ρ.lin 1) = 0

def line (q : Marked p) (x y : R) : 𝔾 p →₀ R := .single q.φ x + .single q.τ y

def num (Δ : (ι ⊕ σ → 𝔾 p) → R) (c : ι → 𝔾 p →₀ R) (Q : σ → Marked p) (J : Finset σ) : R :=
  app Δ (Sum.elim c fun w => .single (if w ∈ J then (Q w).φ else (Q w).τ) 1)

def Indep (ρ : MatRep K.toSubgroup Unit R) (X : Set (Place p)) (c : ι → 𝔾 p →₀ R) : Prop :=
  ∃ v : ι → Place p, (∀ i, v i ∈ X) ∧ (∀ i j, v j ∈ (v i).prime K → v j = v i) ∧ (∀ i, IsCycle ρ (v i).D (c i)) ∧
    ∀ i, ∃ h ∈ ρ.localOneCocycles A (v i), ∀ j, v j = v i → (evalChainOnCocycle (c j) h = 0 ↔ j ≠ i)

structure Point [Fact p.Prime] (ρ : MatRep K.toSubgroup Unit R) (S Z : Set (Place p)) (z : Place p) (c : ι → 𝔾 p →₀ R)
    (Q : σ → Marked p) : Prop extends Defect K S Z z (Fintype.card ι) where
  rep : ρ.IsRep A S
  indep : Indep A ρ (S \ Z) c
  reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥
  reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥
  new : IsNew K S Q
  line : ∀ w, ρ (inK K (Q w).φ) = 1

end ArtinSoluble.C.Gal

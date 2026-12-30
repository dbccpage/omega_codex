import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts

variable {ι κ β P R K : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [CommRing R] [Field K]

abbrev Pair (ι R : Type) : Type := Bool → (ι → ι ⊕ ι) → R

def flag (w : Pair ι R) : Bool → Submodule R (ι ⊕ ι → R)
  | true => space (w true) ⊔ space (w false)
  | false => space (w true) ⊓ space (w false)

structure IsPair (r : ℕ) (A : Bool → Finset ι → K) (w : Pair ι K) : Prop where
  pluck : ∀ t, IsPluckerVector (w t)
  form : ∀ t J, w t (sel J) = A t J
  rank : Module.finrank K (flag w true) ≤ Fintype.card ι + r

def both (w : Pair ι R) (a : ι ⊕ ι → ι ⊕ ι) : R := w true (a ∘ .inl) * w false (a ∘ .inr)

open Classical in
def tensor (w : Pair ι R) (X : ι ⊕ ι → Bool) (a : ι ⊕ ι → ι ⊕ ι) : R :=
  ∑ σ : Equiv.Perm.ModSumCongr ι ι, (if ∀ i, X (σ.out (.inl i)) then (σ.out.sign : ℤ) else 0) • both w (a ∘ σ.out)

def Fits (r : ℕ) (X : ι ⊕ ι → Bool) : Prop := Fintype.card {j // X j} = Fintype.card ι + r

@[simps] def mono (π : κ → κ) (ε : κ → R) : (κ → R) →ₗ[R] κ → R where
  toFun v k := ε k * v (π k)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def monomialTensorAction (π : κ → κ) (ε : κ → R) (v : (β → κ) → R) (a : β → κ) : R := (∏ i, ε (a i)) * v (π ∘ a)

def flipPerm (c : ι → ι) (e : ℤˣ) : ι ⊕ ι → ι ⊕ ι := if e = 1 then id else Sum.map c c
def flipCoef (d : ι → R) (e : ℤˣ) : ι ⊕ ι → R := Sum.elim d fun z => (e : ℤ) * d z

abbrev move (c : ι → ι) (d : ι → R) (e : ℤˣ) : (ι ⊕ ι → R) →ₗ[R] ι ⊕ ι → R := mono (flipPerm c e) (flipCoef d e)

abbrev Sym (P : Type) : Type := ℤˣ × ℤˣ × (P → ℤˣ)

def Sym.act (c : ι → ι) (lab : ι → P) (s : Sym P) (v : (β → ι ⊕ ι) → R) (a : β → ι ⊕ ι) : R :=
  (s.1 : ℤ) * monomialTensorAction (flipPerm c s.2.1) (flipCoef (fun z => ((s.2.2 (lab z) : ℤ) : R)) s.2.1) v a

open Classical in
def orbitSum₂ [Fintype P] (c : ι → ι) (lab : ι → P) (m : List (β → ι ⊕ ι)) (v : (β → ι ⊕ ι) → R) : R :=
  ∑ s : Sym P, (m.map (Sym.act c lab s v)).prod

structure Rigid {Q H : Type} [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] (c : H → H) (r : ℕ)
    (w : Pair (Q × H) K) : Prop where
  ne_zero : ∀ t, w t ≠ 0
  rank : Module.finrank K (flag w true) = Fintype.card (Q × H) + r
  unique : ∀ w', IsPair r (fun t J => w t (sel J)) w' →
    ∃ d e, (∀ z, d z ≠ 0) ∧ ∀ t, space (w' t) = (space (w t)).map (move (Prod.map id c) d e)
  once : ∀ d e, (∀ z, d z ≠ 0) → (∀ v : Q ⊕ Q → K, v ∘ Sum.map Prod.fst Prod.fst ∈ flag w true →
    move (Prod.map id c) d e (v ∘ Sum.map Prod.fst Prod.fst) ∈ flag w true) → ∀ z z', d z = d z'

structure Hol (ℋ : Subring K) (r : ℕ) (A : Bool → Finset ι → K) (w : Pair ι K) : Prop extends IsPair r A w where
  conj : ∀ σ : K ≃+* K, (∀ x ∈ ℋ, σ x = x) → ∃ w', IsPair r A w' ∧ ∀ X, Fits r X → tensor w' X = σ ∘ tensor w X
  null : ∀ V : ValuationSubring K, ℋ ≤ V.toSubring → ∃ d : ι → K, (∀ z, d z ≠ 0) ∧
    ∀ X, Fits r X → ∀ a, monomialTensorAction id (Sum.elim d d) (tensor w X) a / (∏ z, d z) ^ 2 ∈ V

end ArtinSoluble.L.LagrangianBundles

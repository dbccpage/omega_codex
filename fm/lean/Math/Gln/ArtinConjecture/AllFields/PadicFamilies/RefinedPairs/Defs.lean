import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.ParameterSpace
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements

open PadicHodge Polynomial
open scoped TensorProduct Matrix Classical
noncomputable section
namespace ArtinAllFields.SL.Loc
variable {p N : ℕ} [Fact p.Prime]

namespace Base
variable (F : Base p)

def d : ℕ := F.H.index

def q : Qp p := (p : Qp p) ^ F.f

def dim (N : ℕ) : ℕ := N ^ 2 + F.d * (N * (N + 1) / 2)

def extend {M : Type} [One M] (ρ : F.H → M) (g : Γ p) : M := if h : g ∈ F.H then ρ ⟨g, h⟩ else 1

def charRep (χ : F.H →ₜ* (Qp p)ˣ) : LRep p 1 := dgL fun _ => F.extend χ

def weight (χ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) : Qp p := Classical.epsilon fun k => PhiModuleTheory.T.IsSen (F.charRep χ) γ (X - C k)

structure IsCrysChar (χ : F.H →ₜ* (Qp p)ˣ) (w : Γ p → ℤ) (α : Qp p) : Prop where
  root : EichlerShimuraIwahori.HasFrobeniusMatrix F.H (F.charRep χ) F.f (Matrix.scalar _ α)
  weight : ∀ γ, F.weight χ γ = w γ

def IsVector (w : Γ p → ℤ) : Prop := ∃ χ α, F.IsCrysChar χ w α ∧ ∀ g, ‖(χ g).val - 1‖ < ‖(p : Qp p)‖

structure Generic (α : Fin N → Qp p) : Prop where
  prod : ∀ s t : Finset (Fin N), s.card = t.card → ∏ i ∈ s, α i = ∏ i ∈ t, α i → s = t
  ratio : ∀ i j, α i ≠ F.q * α j

end Base

variable {F : Base p}

variable (p) in
def plus : Submodule (Qp p) (EichlerShimuraIwahori.BQ p) :=
  Submodule.span _ (Set.range fun a : Acris p => (1 : Qp p) ⊗ₜ[ℤ_[p]] algebraMap _ (Bcris p) a)

namespace Pt
variable (z : Pt F N)

def rep : LRep p N := F.extend z.ρ

structure IsPeriod (i : Fin N) (x : PeriodModule.Sub N (i + 1) → EichlerShimuraIwahori.BQ p) : Prop where
  mem : ∀ s, x s ∈ plus p
  gal : ∀ g : F.H, (PeriodModule.cmp (i + 1) (z.ρ g).val).map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g.val) (x s)) =
    (∏ l ≤ i, (z.χ l g).val) • x
  phi : ∀ s, (algClosureTensorMap (φB (p := p)))^[F.f] (x s) = (∏ l ≤ i, (z.u l).val) • x s

def slope (i : Fin N) : ℝ := F.d / F.f * -Real.logb p ‖∏ l ≤ i, (z.u l).val‖

def IsAlg (h : Γ p → Fin N → ℤ) (α : Fin N → Qp p) : Prop := ∀ i, F.IsCrysChar (z.χ i) (h · i) (α i / z.u i)

structure IsCrys (h : Γ p → Fin N → ℤ) (α : Fin N → Qp p) : Prop where
  alg : z.IsAlg h α
  mono : ∀ γ, Monotone (h γ)
  weights : ∀ γ, HasHT F.H z.rep γ (Finset.univ.val.map (h γ))
  roots : ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix F.H z.rep F.f A ∧ A.charpoly = ∏ i, (X - C (α i))

structure IsSum (h : Γ p → Fin N → ℤ) (w : Γ p → Equiv.Perm (Fin N)) (α : Fin N → Qp p) : Prop where
  alg : z.IsAlg h α
  mono : ∀ γ, Monotone (h γ)
  diag : ∃ ψ : Fin N → F.H →ₜ* (Qp p)ˣ, (∀ g, (z.ρ g).val = Matrix.diagonal fun i => (ψ i g).val) ∧
    ∀ i, F.IsCrysChar (ψ i) (fun γ => h γ (w γ i)) (α i)

def IsStart (ν : ℕ) : Prop := ∃ (h : Γ p → Fin N → ℤ) (w : Γ p → Equiv.Perm (Fin N)) (α : Fin N → Qp p) (τ : Fin N → Γ p ⧸ F.H),
  z.IsSum h w α ∧ F.Generic α ∧ (∀ γ, StrictMono (h γ)) ∧ (∀ γ i, (ν : ℤ) ∣ h γ i) ∧
  (∀ (γ : Γ p) (i j : Fin N), j.val = i + 1 → τ i = γ → w γ = Equiv.swap i j) ∧
  ∀ γ : Γ p, (∀ i : Fin N, i.val + 1 < N → τ i ≠ γ) → w γ = 1

end Pt

def Mild (w : Γ p → Equiv.Perm (Fin N)) : Prop := ∀ γ, w γ = 1 ∨ ∃ i j : Fin N, j.val = i + 1 ∧ w γ = Equiv.swap i j

def refined (F : Base p) (N : ℕ) : Set (Pt F N) :=
  {z | (∀ i, ∃ x, x ≠ 0 ∧ z.IsPeriod i x) ∧ ∀ γ, PhiModuleTheory.T.IsSen z.rep γ (∏ i, (X - C (F.weight (z.χ i) γ)))}

variable (p N) in
structure Gap where
  emb : Γ p
  pos : Fin N
  lt : pos.val + 1 < N
  size : ℕ
  size_pos : 0 < size

def Gap.next (t : Gap p N) : Fin N := ⟨t.pos + 1, t.lt⟩

variable (F) in
def withGaps (s : Set (Gap p N)) : Set (Pt F N) :=
  {z | ∀ t ∈ s, F.weight (z.χ t.next) t.emb - F.weight (z.χ t.pos) t.emb = t.size}

def allGaps (h : Γ p → Fin N → ℤ) : Set (Gap p N) := {t | h t.emb t.next - h t.emb t.pos = t.size}

structure System (F : Base p) (N : ℕ) where
  supp : Set (Gap p N) → Set (Pt F N)
  closed : ∀ s, Closed (supp s)
  stable : ∀ s, Stable (supp s)
  control : ∀ s s', s ⊆ s' → ∀ z ∈ withGaps F s', (∀ t ∈ s' \ s, z.slope t.pos < t.size) → (z ∈ supp s ↔ z ∈ supp s')
  swap : ∀ (z z' : Pt F N) h α (i j : Fin N), j.val = i + 1 → (∀ γ, StrictMono (h γ)) → z'.ρ = z.ρ → z.IsAlg h α →
    z'.IsAlg h (α ∘ Equiv.swap i j) → α i ≠ F.q * α j → α j ≠ F.q * α i → z ∈ supp (allGaps h) → z' ∈ supp (allGaps h)

def System.Entered (S : System F N) (ν : ℕ) : Prop :=
  ∃ z : Pt F N, z.IsStart ν ∧ DimGe (F.dim N) (refined F N ∩ S.supp ∅) z

variable (p) in
def large : Filter (Subgroup (Γ p)) := ⨅ (U : OpenSubgroup (Γ p)) (B : ℕ), Filter.principal
  {H | IsOpen (H : Set (Γ p)) ∧ H.Normal ∧ H ≤ U ∧ B * Nat.card {ζ : Qp p // IsOfFinOrder ζ ∧ ∀ g ∈ H, g ζ = ζ} ≤ H.index}

def Reached (V : LRep p N) (h : Γ p → Fin N → ℤ) : Prop :=
  ∀ᶠ H in large p, ∃ ν > 0, ∀ F : Base p, F.H = H → ∀ S : System F N, S.Entered ν →
    ∃ z ∈ S.supp (allGaps h), (∀ g : F.H, z.ρ g = V g) ∧ ∃ α, z.IsAlg h α

end ArtinAllFields.SL.Loc

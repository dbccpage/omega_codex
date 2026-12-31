import Gln.GaussianModel.FiniteCovers.Probes.CellwiseFlags
import Gln.GaussianModel.FiniteCovers.Square.Lattice
import Gln.GaussianModel.FiniteCovers.Square.GenericPoints
import Gln.GaussianModel.FiniteCovers.Cells.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver)

variable {L : Lin} [World L] {Z : Flow}

def NearBoundedHeightSubbundle (R ε : ℝ) (X : L.Sub Unit) : Prop := ∃ X', Bdl X' ∧ ht X' ≤ R ∧ dist X X' ≤ ε

def NearBoundedHeightFlag {K : L.Sub Unit} (R ε : ℝ) (y : GaussianFoundations.Flag (Jets K)) : Prop := ∃ y', dist y y' ≤ ε ∧ ∀ t, Bdl (y' t).1 ∧ ht (y' t).1 ≤ R

variable [Sheaves L] [Places L]

def redJets (v : L.Place) (a : ℝ) (K : L.Sub Unit) : Flag.Map (Jets K) (Jets (redAt v a K)) := Jets.map (isSpec_redMap v a) K

theorem isSpec_redJets (v : L.Place) (a : ℝ) (K : L.Sub Unit) : (redJets v a K).IsSpec := Jets.isSpec_map ..

@[simp] theorem val_redJets (v : L.Place) (a : ℝ) {K : L.Sub Unit} (X : Jets K) : (redJets v a K X).1 = redAt v a X.1 := rfl

namespace Probes

abbrev strip (h ξ ℓ : ℝ) : Z → ℝ := constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ))

structure ThinStripHypotheses (w : ℕ) (h h' ξ ℓ η Q : ℝ) : Prop where
  width : (w : ℝ) ∈ Icc (2 * h * ℓ) Q
  η_le : η ≤ 1 / 4
  length : ℓ ∈ Icc Q⁻¹ η
  thin : h' ∈ Icc Q⁻¹ (η ^ 2 * h)
  thick : h ≤ Q
  pos : exp |ξ| ≤ Q

end Probes

namespace Plane
variable (P : Plane L Z) (w : ℕ)

abbrev IsSubspaceOfW (X : L.Sub Unit) : Prop := On P.sitesᶜ X

def ConstW (X : L.Sub Unit) : Prop := P.Const X ∧ P.IsSubspaceOfW X

def Mostly (S : ℝ) (H : Nat.Primes → L.Place → Prop) : Prop :=
  ∀ s : Finset Nat.Primes, ↑s ⊆ P.good → ∑ p ∈ s, log p * (placesOver P.D p).real {v | ¬H p v} ≤ S

structure IsTestProfile (β : Z → ℝ) (ξ η : ℝ) : Prop where
  profile : IsOpenProfile β
  pos : 0 < mass β
  η_le : η ≤ 1 / 2
  le : β ≤ Probes.strip η ξ η
  energy : P.energy β ≤ .ofReal (η * comass β)

def TruncatedHeightBoundPrice (β : Z → ℝ) (b ε : ℝ) (τ : GaussianFoundations.Flag (Jets (P.K w β))) : Prop :=
  ∃ τ', dist τ τ' ≤ ε ∧ τ'.LawSupportedIn (Icc (-b) b) ∧ ∀ t, Bdl (τ' t).1 ∧ ht (τ' t).1 ≤ comass β * (1 - rk (τ' t) + ε / b)

end Plane

structure Marking (P : Plane L Z) where
  ψ : Z → ℝ
  N : Z → L.Sub Unit
  profile : IsOpenProfile ψ
  stepwise : Stepwise N
  rat (z) : P.Rat (N z)
  inW (z) : P.IsSubspaceOfW (N z)

namespace Marking
variable {P : Plane L Z} (M : Marking P) (w : ℕ)

def Marked (z : Z) : Prop := M.ψ z ≠ 0 ∧ M.N z ≠ ⊤

def poly : L.Sub Unit := cellwise (P.K w) M.ψ M.N

def multiples (s : Nat.Primes →₀ ℝ) : L.Sub Unit := M.poly w ⊓ P.van w (s.sum fun p a => a • P.c.ord p)

def span (x : ℝ) : L.Sub Unit := lub fun s : {s : Nat.Primes →₀ ℝ // 0 ≤ s ∧ w - x ≤ s.sum fun _ a => a} => M.multiples w s

theorem monotone_span : Monotone (M.span w) := fun _ x l => lub_le fun s =>
  le_lub (fun s : {s : Nat.Primes →₀ ℝ // 0 ≤ s ∧ w - x ≤ s.sum fun _ a => a} => M.multiples w s) ⟨s, s.2.1, by linarith [s.2.2]⟩

theorem tame_span : Tame fun t => if t ≤ -mass M.ψ then ⊤ else if 0 < t then ⊥ else M.span w (-t) := by
  have := mass_nonneg M.profile.profile
  refine .of_bounded (a := -mass M.ψ) (b := 1) (fun s t l => ?_) (by simp) (by simp; linarith)
  split_ifs <;> first | (exfalso; linarith) | exact M.monotone_span w (neg_le_neg l) | simp

def V : L.SubspaceFlag := reg _ (M.tame_span w)

abbrev on (β : Z → ℝ) : GaussianFoundations.Flag (Jets (P.K w β)) := (M.V w).map (jet (P.K w β))

def values : Finset (L.Sub Unit) := M.stepwise.finite.toFinset

open Classical in
def cell (X : L.Sub Unit) : Z → ℝ := (if X = ⊤ then ∅ else cellOf M.N X).indicator M.ψ

theorem profile_cell (X) : IsOpenProfile (M.cell X) := M.profile.onOpen (by split_ifs; exacts [isOpen_empty, isOpen_cellOf ..])

theorem of_cell {X z} (h : M.cell X z ≠ 0) : M.Marked z ∧ M.N z = X := by
  obtain ⟨a, b⟩ := indicator_apply_ne_zero.1 h
  split_ifs at a with n
  · exact a.elim
  · exact ⟨⟨b, eq_of_mem_cellOf a ▸ n⟩, eq_of_mem_cellOf a⟩

def lat {y} (g : P.Generic y) : P.Lat M.values where
  J X := y.graph (M.cell X)
  N X := y X.1
  regular _ := g.regular (M.profile_cell _).profile
  coprime _ _ n := P.coprime_graph y fun _ => by by_contra! h; exact n (Subtype.ext ((M.of_cell h.1).2.symm.trans (M.of_cell h.2).2))
  rat _ := P.rat_of_const (y.const _)
  bdl _ := y.isBundle_point_apply _
  off X := let ⟨z, e⟩ := M.stepwise.finite.mem_toFinset.1 X.2; y.on (e ▸ M.inW z)

open Classical in
def avg (y : P.c.Point) : L.SubspaceFlag := if g : P.Generic y then (M.lat g).flag else 0

def law : Measure ℝ := Classical.epsilon fun μ => ∀ᶠ y in P.c.generic, (M.avg y).law = μ

def mean : ℝ := ∫ z, M.ψ z * (rk (M.N z) - 1)

def var : ℝ := ∫ x, (x - M.mean) ^ 2 ∂M.law

structure Free (β : Z → ℝ) : Prop where
  profile : IsOpenProfile β
  eq_zero {z} : M.Marked z → β z = 0
  width : mass M.ψ + mass β < w

def seen (θ z : Z) : L.Sub Unit := if M.ψ (z * θ⁻¹) = 0 then ⊤ else M.N (z * θ⁻¹)

structure Probed (β : Z → ℝ) (ξ η Q R : ℝ) : Prop where
  free : M.Free w β
  probe : P.IsTestProfile β ξ η
  width : (w : ℝ) ∈ Icc (mass M.ψ + 2) Q
  le_mass : Q⁻¹ ≤ mass β
  one_le : 1 ≤ R
  cost : NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) (M.poly w)

structure SeparatedStripHypotheses (β : Z → ℝ) (ξ η Q H : ℝ) : Prop where
  strips : ∃ (ι : Type) (s : Finset ι) (x h : ι → ℝ) (ℓ h' : ℝ), s.card ≤ Q ∧ ℓ ∈ Icc Q⁻¹ (1 / 2) ∧ (∀ i ∈ s, h i ∈ Ioc 0 H ∧ exp |x i| ≤ Q) ∧
    (s : Set ι).Pairwise (fun i j => 2 * ℓ ≤ |x i - x j|) ∧ (∀ i ∈ s, ∀ z, Z.pos z ∈ Ioo (x i) (x i + ℓ) → M.ψ z = h i) ∧
    (∀ z, M.Marked z → ∃ i ∈ s, Z.pos z ∈ Ioo (x i) (x i + ℓ)) ∧ β ≤ Probes.strip h' ξ ℓ ∧ h' * (s.card * ℓ) ≤ η
  thick : H ∈ Icc 0 Q
  variation (u) : variation β u ≤ Q * dist u 1

def Passes (φ β : Z → ℝ) (u : Z) (m m' : Z → L.SubspaceFlag) (e : ℝ) : Prop := ∀ (τ : Z → L.SubspaceFlag) (δ : ℝ), CellIn P.ConstW τ → 0 ≤ δ →
  (∀ᵐ z, φ z ≠ 0 → d2 (m z + τ (z * u)) (m' z) ≤ δ) →
    pair (M.on w φ) (cellFlag (P.K w) φ m) + pair (M.on w β) (cellFlag (P.K w) β τ) ≤ pair (M.on w φ) (cellFlag (P.K w) φ m') + w * δ + e

end Marking
end FiniteCoverTheory

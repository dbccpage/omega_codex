import Mathlib
noncomputable section
open Filter Topology
open scoped ZeroAtInfty
namespace ArtinSoluble.C.Rec

def PInvertedNaturals (p : ℕ) : Subsemiring ℚ where
  carrier := {a | ∃ n m : ℕ, a * p ^ n = m}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ => ⟨n + n', m * m', by push_cast; rw [← h, ← h']; ring⟩
  add_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ =>
    ⟨n + n', m * p ^ n' + m' * p ^ n, by push_cast; rw [← h, ← h']; ring⟩

@[ext] structure Pole (p : ℕ) (ι : Type) where
  e : ι → PInvertedNaturals p
  pos : ∀ i, 0 < e i

variable {p : ℕ} {ι κ X Y : Type}

instance : TopologicalSpace (Pole p ι) := ⊥
instance : DiscreteTopology (Pole p ι) := ⟨rfl⟩

def deg [Fintype ι] (a : ι → PInvertedNaturals p) : ℝ := ∑ i, ((a i : ℚ) : ℝ)

variable [hp : Fact p.Prime]

theorem PInvertedNaturals.nonneg (a : PInvertedNaturals p) : 0 ≤ a := by
  obtain ⟨n, m, h⟩ := a.2
  have : (0 : ℚ) < p ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
  exact nonneg_of_mul_nonneg_left (a := (a : ℚ)) (h ▸ m.cast_nonneg) this

variable (p) in
def ppow (l : ℤ) : PInvertedNaturals p := ⟨(p : ℚ) ^ l, (-l).toNat, p ^ l.toNat, by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ this]
  congr 1; omega⟩

def Pole.add (a : Pole p ι) (b : ι → PInvertedNaturals p) : Pole p ι :=
  ⟨a.e + b, fun i => add_pos_of_pos_of_nonneg (a.pos i) (PInvertedNaturals.nonneg (b i))⟩

variable (p) in
def padicComplexIntegers₄ : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
  mul_mem' h k := (norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) k)

@[simp] theorem mem_integers_iff_norm_le_one₅ {x : ℂ_[p]} : x ∈ padicComplexIntegers₄ p ↔ ‖x‖ ≤ 1 := Iff.rfl

class IsRingOfIntegersOfClosed (R : Subring ℂ_[p]) : Prop where
  closed : IsClosed (R : Set ℂ_[p])
  le : R ≤ padicComplexIntegers₄ p
  div : ∀ a ∈ R, ∀ b ∈ R, ‖a‖ ≤ ‖b‖ → a / b ∈ R

instance : IsRingOfIntegersOfClosed (padicComplexIntegers₄ p) := ⟨isClosed_le continuous_norm continuous_const, le_rfl, fun a _ b _ h => by
  rw [mem_integers_iff_norm_le_one₅, norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩

variable (p ι) in
abbrev M : Type := C₀(Pole p ι, ℂ_[p])

namespace M
open Classical in
def ofFun (c : Pole p ι → ℂ_[p]) : M p ι :=
  if h : Tendsto c cofinite (𝓝 0) then ⟨⟨c, continuous_of_discreteTopology⟩, by rwa [cocompact_eq_cofinite]⟩ else 0

open Classical in
def single (a : Pole p ι) : M p ι := ofFun fun b => if b = a then 1 else 0

def tmul (α : M p ι) (β : M p κ) : M p (ι ⊕ κ) :=
  ofFun fun a => α ⟨a.e ∘ .inl, fun _ => a.pos _⟩ * β ⟨a.e ∘ .inr, fun _ => a.pos _⟩

def pair (μ : Pole p ι → ℂ_[p]) (α : M p ι) : ℂ_[p] := ∑' a, μ a * α a

def IsOver (R : Subring ℂ_[p]) (L : M p ι →L[ℂ_[p]] M p κ) : Prop := ∀ a b, L (single a) b ∈ R
end M

variable (p ι X) in
structure Disc where
  T : X → ι → AddChar (PInvertedNaturals p) ℂ_[p]
  inj : Function.Injective T
  lt : ∀ x i, ‖T x i 1‖ < 1
  surj : ∀ t : ι → AddChar (PInvertedNaturals p) ℂ_[p], (∀ i, ‖t i 1‖ < 1) → ∃ x, T x = t

namespace Disc
variable (D : Disc p ι X) (E : Disc p κ Y)

def prod : Disc p (ι ⊕ κ) (X × Y) where
  T x := Sum.elim (D.T x.1) (E.T x.2)
  inj _ _ h := Prod.ext (D.inj (congrArg (· ∘ Sum.inl) h)) (E.inj (congrArg (· ∘ Sum.inr) h))
  lt x := Sum.rec (D.lt x.1) (E.lt x.2)
  surj t h := by
    obtain ⟨x, hx⟩ := D.surj (t ∘ .inl) fun _ => h _
    obtain ⟨y, hy⟩ := E.surj (t ∘ .inr) fun _ => h _
    exact ⟨(x, y), by simp [hx, hy]⟩

def pows (a : ι → PInvertedNaturals p) (i : ι) (x : X) : ℂ_[p] := D.T x i (a i)

variable [Fintype ι] [Fintype κ]

def rad (x : X) : ℝ := ‖fun i => D.T x i 1‖

def mon (a : ι → PInvertedNaturals p) (x : X) : ℂ_[p] := ∏ i, D.T x i (a i)

def poly (R : Subring ℂ_[p]) : Subring (X → ℂ_[p]) := .closure (Function.const X '' R ∪ Set.range D.mon)

def Approx (S : Set (X → ℂ_[p])) (f : X → ℂ_[p]) : Prop :=
  ∀ ρ < 1, ∀ ε > 0, ∃ g ∈ S, ∀ x, D.rad x ≤ ρ → ‖f x - g x‖ ≤ ε

def holIn (R : Subring ℂ_[p]) : Subring (X → ℂ_[p]) := .closure {f | D.Approx (D.poly R) f}

abbrev hol : Subring (X → ℂ_[p]) := D.holIn ⊤

abbrev int : Subring (X → ℂ_[p]) := D.holIn (padicComplexIntegers₄ p)

def ideal {σ : Type} (f : σ → X → ℂ_[p]) : Submodule D.hol (X → ℂ_[p]) := .span D.hol (Set.range f)

structure IsSeries (c : (ι → PInvertedNaturals p) → ℂ_[p]) (f : X → ℂ_[p]) : Prop where
  conv : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun a => ‖c a‖ * ρ ^ deg a) cofinite (𝓝 0)
  sum : ∀ x, HasSum (fun a => c a * D.mon a x) (f x)

def coeff (f : X → ℂ_[p]) : (ι → PInvertedNaturals p) → ℂ_[p] := Classical.epsilon (D.IsSeries · f)

def IsMor (R : Subring ℂ_[p]) (φ : X → Y) : Prop := ∀ i a, (fun x => E.T (φ x) i a) ∈ D.holIn R

def mul (g : X → ℂ_[p]) (α : M p ι) : M p ι := .ofFun fun a => ∑' b, D.coeff g b * α (a.add b)

def Near (P : ι → X → ℂ_[p]) (ε : ℝ) (a : Pole p ι) (A : Matrix ι ι (X → ℂ_[p])) : Prop :=
  0 ≤ ε ∧ (∀ i j, A i j ∈ D.int) ∧ ∀ i x, ‖D.pows a.e i x - A.mulVec P i x‖ ≤ ε

def IsSys (P : ι → X → ℂ_[p]) : Prop := (∀ i, P i ∈ D.int) ∧ ∃ ε < 1, ∃ a A, D.Near P ε a A

def IsFin (α : M p ι) : Prop := ∃ P, D.IsSys P ∧ ∀ i, D.mul (P i) α = 0

def IsAdic (E : Disc p ι Y) (φ : X → Y) : Prop := D.IsMor E ⊤ φ ∧ D.IsSys fun i => E.pows 1 i ∘ φ

variable [DecidableEq ι]

def inv (P : ι → X → ℂ_[p]) : M p ι :=
  Classical.epsilon fun α => ∀ ε a A, D.Near P ε a A → ‖α - D.mul A.det (.single a)‖ ≤ ε

def pull (E : Disc p ι Y) (φ : X → Y) : M p ι →L[ℂ_[p]] M p ι :=
  Classical.epsilon fun L => ∀ a, L (.single a) = D.inv fun i => E.pows a.e i ∘ φ

def IsRes (f : ι → X → ℂ_[p]) (g : X → ℂ_[p]) (α : M p ι) : Prop :=
  (∀ i, f i ∈ D.hol) ∧ g ∈ D.hol ∧ ∃ (P : ι → X → ℂ_[p]) (h : X → ℂ_[p]) (A : Matrix ι ι (X → ℂ_[p])),
    D.IsSys P ∧ (∀ i j, A i j ∈ D.hol) ∧ h - 1 ∈ D.ideal P ∧ (∀ i, h * P i = A.mulVec f i) ∧
    (∀ i, g * P i ∈ D.ideal f) ∧ α = D.mul (g * A.det) (D.inv P)

structure IsStep (f : ι → X → ℂ_[p]) (e : X → ℂ_[p]) : Prop where
  mem : e ∈ D.hol
  sep : ∃ s : Finset ℂ_[p], (fun x => ∏ c ∈ s, (e x - c)) ∈ D.ideal f
  fin : ∃ P, D.IsSys P ∧ ∀ i, e * P i ∈ D.ideal f

variable {V : Type}

structure IsZeros [TopologicalSpace V] (f : ι → X → ℂ_[p]) (v : V → X) : Prop where
  mem : ∀ i, f i ∈ D.hol
  zero : ∀ i a, f i (v a) = 0
  inj : Function.Injective v
  cont : ∀ i b, Continuous fun a => D.T (v a) i b
  proper : ∀ ρ < 1, IsCompact {a | D.rad (v a) ≤ ρ}
  near : ∀ ρ < 1, ∀ U : Ultrafilter X, (∀ᶠ x in U, D.rad x ≤ ρ) → (∀ i, Tendsto (f i) U (𝓝 0)) →
    ∃ a, ∀ i b, Tendsto (fun x => D.T x i b) U (𝓝 (D.T (v a) i b))

def IsFrac (f : ι → X → ℂ_[p]) (v : V → X) (Ψ : V → ℂ_[p]) (u w : X → ℂ_[p]) (α : M p ι) : Prop :=
  ∃ e, ∃ g ∈ D.hol, D.IsStep f e ∧ e ∘ v = Ψ ∧ e * (g * w - u) ∈ D.ideal f ∧ D.IsRes f (e * g) α

def frac (f : ι → X → ℂ_[p]) (v : V → X) (Ψ : V → ℂ_[p]) (u w : X → ℂ_[p]) : M p ι :=
  Classical.epsilon (D.IsFrac f v Ψ u w)

structure FractionHypotheses [TopologicalSpace V] (f : ι → X → ℂ_[p]) (v : V → X) (Ψ : V → ℂ_[p]) (u w : X → ℂ_[p]) : Prop where
  zeros : D.IsZeros f v
  smooth : IsLocallyConstant Ψ
  compact : HasCompactSupport Ψ
  num : u ∈ D.hol
  den : w ∈ D.hol
  ne : ∀ a, Ψ a ≠ 0 → w (v a) ≠ 0

end Disc
end ArtinSoluble.C.Rec

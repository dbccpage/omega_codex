import Gln.ForMathlib.Analysis.Integral.LayerCake
import Gln.ForMathlib.Compatibility02.Zeta
later_mathlib

open Set NNReal

noncomputable section

namespace ModP

def DigitProfile : Type :=
  ({ carrier := {a | Antitone a}
     zero_mem' := antitone_const
     add_mem' ha hb _ _ h μ := add_le_add (ha h μ) (hb h μ)
     smul_mem' t _ ha _ _ h μ := mul_le_mul_right (ha h μ) t } : Submodule ℝ≥0 (ℕ → Profile))
deriving AddCommMonoid, Module ℝ≥0

namespace DigitProfile

instance : FunLike DigitProfile ℕ Profile := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] theorem ext {a b : DigitProfile} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : ℕ → Profile) (hf) : DFunLike.coe (F := DigitProfile) ⟨f, hf⟩ = f := rfl

theorem antitone (a : DigitProfile) : Antitone a := a.2

def onAllDigits (γ : Profile) : DigitProfile := ⟨fun _ => γ, antitone_const⟩

instance instOne : One DigitProfile := ⟨onAllDigits 1⟩

instance : Min DigitProfile :=
  ⟨fun a b => ⟨fun i => a i ⊓ b i, fun _ _ h μ => min_le_min (a.antitone h μ) (b.antitone h μ)⟩⟩

instance : PartialOrder DigitProfile :=
  .lift (fun a => (a : ℕ → Profile)) DFunLike.coe_injective

variable (a b : DigitProfile) (γ : Profile) (i : ℕ)

@[simp] theorem coe_onAllDigits : ⇑(onAllDigits γ) = fun _ => γ := rfl

@[simp] theorem coe_zero : ⇑(0 : DigitProfile) = 0 := rfl

@[simp] theorem coe_one : ⇑(1 : DigitProfile) = 1 := rfl

@[simp] theorem coe_add : ⇑(a + b) = ⇑a + ⇑b := rfl

@[simp] theorem coe_smul (t : ℝ≥0) : ⇑(t • a) = t • ⇑a := rfl

@[simp] theorem inf_apply : (a ⊓ b) i = a i ⊓ b i := rfl

theorem le_def {a b : DigitProfile} : a ≤ b ↔ ∀ i μ, a i μ ≤ b i μ := Iff.rfl

instance : IsOrderedCancelAddMonoid DigitProfile where
  add_le_add_left _ _ h _ i μ := add_le_add_left (le_def.1 h i μ) _
  le_of_add_le_add_left _ _ _ h := le_def.2 fun i μ => le_of_add_le_add_left (le_def.1 h i μ)

instance : IsOrderedModule ℝ≥0 DigitProfile where
  smul_le_smul_of_nonneg_left t _ _ _ h i μ := mul_le_mul_right (le_def.1 h i μ) t
  smul_le_smul_of_nonneg_right a _ _ _ h i μ := mul_le_mul_left h (a i μ)

instance : IsBotZeroClass DigitProfile := ⟨fun _ => le_def.2 fun _ _ => zero_le⟩

theorem sum_apply {ι : Type*} (s : Finset ι) (c : ι → DigitProfile) (i : ℕ) (μ : ℝ) :
    (∑ k ∈ s, c k) i μ = ∑ k ∈ s, c k i μ :=
  map_sum (⟨⟨fun a => a i μ, rfl⟩, fun _ _ => rfl⟩ : DigitProfile →+ ℝ≥0) c s

theorem _root_.ModP.exists_le_smul_one {κ : Type*} [Finite κ] (a : κ → DigitProfile) :
    ∃ s : ℝ≥0, a ≤ s • 1 := by
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite fun k => a k 0
  exact ⟨s, fun k i μ => by simpa using ((a k).antitone i.zero_le μ).trans (le k μ)⟩

def excessOver : DigitProfile :=
  ⟨fun i => a i - γ, fun _ _ h μ => tsub_le_tsub_right (a.antitone h μ) _⟩

@[simp] theorem excessOver_apply : a.excessOver γ i = a i - γ := rfl

def onLowDigits (j : ℕ) (γ : Profile) : DigitProfile where
  val i := if i < j then γ else 0
  property i i' hii' μ := by
    by_cases hi' : i' < j
    · simp [hi', hii'.trans_lt hi']
    · simp [hi']

@[simp] theorem onLowDigits_apply (j : ℕ) : onLowDigits j γ i = if i < j then γ else 0 := rfl

theorem onLowDigits_le_onLowDigits {j j' : ℕ} (h : j' ≤ j) (γ : Profile) :
    onLowDigits j' γ ≤ onLowDigits j γ :=
  le_def.2 fun i μ => by
    by_cases hi : i < j'
    · simp [hi, hi.trans_le h]
    · simp [hi]

def drop (k : ℕ) : DigitProfile :=
  ⟨fun i => a (i + k), fun _ _ h => a.antitone (Nat.add_le_add_right h k)⟩

@[simp] theorem drop_apply (k : ℕ) : a.drop k i = a (i + k) := rfl

def indicator (S : Set ℝ) (hS : MeasurableSet S) : DigitProfile :=
  ⟨fun i => (a i).indicator S hS, fun _ _ h μ => indicator_le_indicator (a.antitone h μ)⟩

@[simp] theorem indicator_apply (S : Set ℝ) (hS : MeasurableSet S) :
    a.indicator S hS i = (a i).indicator S hS := rfl

structure Interlaced (A C : DigitProfile) : Prop where
  le : C ≤ A
  drop_le : A.drop 1 ≤ C

theorem Interlaced.smul {a c : DigitProfile} (h : Interlaced a c) (t : ℝ≥0) :
    Interlaced (t • a) (t • c) where
  le i μ := mul_le_mul_right (h.le i μ) t
  drop_le i μ := mul_le_mul_right (h.drop_le i μ) t

theorem interlaced_onLowDigits (γ : Profile) (j : ℕ) :
    Interlaced (onLowDigits (j + 1) γ) (onLowDigits j γ) where
  le := onLowDigits_le_onLowDigits j.le_succ γ
  drop_le := le_def.2 fun i μ => by simp

end DigitProfile

end ModP

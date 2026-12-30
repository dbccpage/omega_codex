import Gln.ForMathlib.Growth.Scale
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace GrowthScale

def exponential (σ : GrowthScale) : GrowthScale where
  dim := σ.dim
  size s := 2 ^ σ s
  two_le_dim := σ.two_le_dim
  dim_le_size s := le_two_pow_of_le (σ.dim_le_size s)
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := pow_le_two_pow le_rfl (σ.dim_le_size s)

variable (σ : GrowthScale) (s : ℕ)

@[simp] theorem dim_exponential : σ.exponential.dim s = σ.dim s := rfl

@[simp] theorem size_exponential : σ.exponential s = 2 ^ σ s := rfl

def pow (X : ℕ) : GrowthScale where
  dim := σ.size
  size s := (X + 2) ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self (by omega)).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (σ.mul_self_le s))

theorem le_dim_pow (X : ℕ) : σ s ≤ (σ.pow X).dim s := le_rfl

theorem add_two_le_pow (X : ℕ) : X + 2 ≤ σ.pow X s :=
  Nat.le_self_pow (Nat.ne_zero_of_lt (σ.two_le s)) _

theorem Absorbs.dimAbsorbs_pow {σ : GrowthScale} {f : ℕ → ℕ} (hσ : σ.Absorbs f) (X : ℕ) :
    (σ.pow X).DimAbsorbs f :=
  fun s x hx => (hσ s x hx).trans (σ.dim_le_size _)

def comp {f : ℕ → ℕ} (hf : StrictMono f) : GrowthScale where
  dim := σ.dim ∘ f
  size := σ.size ∘ f
  two_le_dim _ := σ.two_le_dim _
  dim_le_size _ := σ.dim_le_size _
  two_mul_dim_le s := (σ.two_mul_dim_le _).trans (σ.dim_mono (hf s.lt_succ_self))
  size_pow_dim_le s := (σ.size_pow_dim_le _).trans (σ.mono (hf s.lt_succ_self))

def exp : GrowthScale := σ.pow 0

@[simp] theorem dim_exp : σ.exp.dim s = σ s := rfl

@[simp] theorem size_exp : σ.exp s = 2 ^ σ s := rfl

end GrowthScale

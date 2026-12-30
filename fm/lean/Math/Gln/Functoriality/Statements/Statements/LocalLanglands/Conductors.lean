import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
variable {x : LF} {n : ℕ}
abbrev closureAbs (x : LF) (z : x.Kb) : ℝ := spectralNorm x.K x.Kb z
def ramGroup (L : IntermediateField x.K x.Kb) (i : ℕ) : Set (L ≃ₐ[x.K] L) := {σ | ∀ z ϖ : L, closureAbs x z ≤ 1 → closureAbs x ϖ < 1 →
  (∀ y : L, closureAbs x y < 1 → closureAbs x y ≤ closureAbs x ϖ) → closureAbs x (σ z - z : L) ≤ closureAbs x ϖ ^ (i + 1)}
def ramFix (V : WD x n) (L : IntermediateField x.K x.Kb) (i : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, ⨅ _ : deg w = 0 ∧ ∃ σ ∈ ramGroup L i, ∀ z : L, (σ z : x.Kb) = w.1.1 z, LinearMap.ker (V.ρ w - 1).mulVecLin
def Through (V : WD x n) (L : IntermediateField x.K x.Kb) : Prop := FiniteDimensional x.K L ∧ IsGalois x.K L ∧
  ∀ w, deg w = 0 → (∀ z ∈ L, w.1.1 z = z) → V.ρ w = 1
def artinCond (V : WD x n) (L : IntermediateField x.K x.Kb) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramGroup L i) : ℚ) / Nat.card (ramGroup L 0) * (n - Module.finrank ℂ (ramFix V L i)) +
    (Module.finrank ℂ V.inv - Module.finrank ℂ V.inertiaInvariantsKerMonodromy)
def IsCond (V : WD x n) (f : ℕ) : Prop := (∃ L, Through V L) ∧ ∀ L, Through V L → artinCond V L = f
def Conductor (ε : EpsilonFactorFunction) : Prop := ∀ x (D : Ms x) n (V : WD x n) Φ (d : ℤ), deg Φ = -1 →
  IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} d →
  ∃ (f : ℕ) (c : ℂ), IsCond V f ∧ c ≠ 0 ∧ ∀ s, V.eps ε Φ D.ψ s = c * (x.q : ℂ) ^ (-((f + n * d) * s))
def MirabolicCongruenceSubgroup (x : LF) (n l : ℕ) : Set (x.G n) := {k | k ∈ RamanujanSelberg.KO x.v n ∧
  ∀ a b : Fin n, a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))}
def fixed (σ : Irr x n) (l : ℕ) : Submodule ℂ σ.V := ⨅ k ∈ MirabolicCongruenceSubgroup x n l, LinearMap.ker (σ.π k - 1)
def NewVector (r : Rec) : Prop := ∀ x n (σ : Irr x n) f, 0 < n → σ.Generic → IsCond (r x n σ) f →
  Module.finrank ℂ (fixed σ f) = 1 ∧ ∀ l < f, fixed σ l = ⊥
def CondZero : Prop := ∀ x n (V : WD x n), IsCond V 0 ↔ V.Unr
def LevelEx : Prop := ∀ x (D : Ms x), ∃ d, IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} d
def Conductors : Prop := CondZero ∧ LevelEx ∧ ∀ a ε r, IsLocalLanglandsData a ε r → Conductor ε ∧ NewVector r
def cond (V : WD x n) : ℕ := sInf {f | IsCond V f}
def level (ψ : AddChar x.K Circle) : ℤ := sSup {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → ψ a = 1}
end WeilDeligneDictionary

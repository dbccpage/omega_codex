import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Matrix

variable {n : ℕ}

variable (n) in
structure Exponent where
  val : Test (Fin n) ℝ
  apply_zero : val 0 = 0
  integral_eq : ∫ x, val x = 0

namespace Exponent

attribute [coe] val
attribute [simp] apply_zero integral_eq

instance : CoeOut (Exponent n) (Test (Fin n) ℝ) := ⟨val⟩
instance : CoeFun (Exponent n) fun _ => (Fin n → 𝔸) → ℝ := ⟨fun φ => φ.val⟩

theorem val_injective : Function.Injective (val (n := n)) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr
@[ext] theorem ext {φ ψ : Exponent n} (h : φ.val = ψ.val) : φ = ψ := val_injective h

instance instZero : Zero (Exponent n) := ⟨⟨0, rfl, by simp⟩⟩
instance instAdd : Add (Exponent n) := ⟨fun φ ψ => ⟨φ.1 + ψ.1, by simp, by simp [integral_add φ.1.integrable ψ.1.integrable]⟩⟩
instance instNeg : Neg (Exponent n) := ⟨fun φ => ⟨-φ.1, by simp, by simp [integral_neg]⟩⟩
instance instSub : Sub (Exponent n) := ⟨fun φ ψ => ⟨φ.1 - ψ.1, by simp, by simp [integral_sub φ.1.integrable ψ.1.integrable]⟩⟩
instance : SMul ℝ (Exponent n) := ⟨fun c φ => ⟨c • φ.1, by simp, by simp [integral_const_mul]⟩⟩
instance instSMulNat : SMul ℕ (Exponent n) := ⟨fun c φ => ⟨c • φ.1, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ((c : ℝ) • φ).2, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ((c : ℝ) • φ).3⟩⟩
instance instSMulInt : SMul ℤ (Exponent n) := ⟨fun c φ => ⟨c • φ.1, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact ((c : ℝ) • φ).2, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact ((c : ℝ) • φ).3⟩⟩

instance instAddCommGroup : AddCommGroup (Exponent n) := val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
instance : Module ℝ (Exponent n) := val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

def incl : Exponent n →ₗ[ℝ] Test (Fin n) ℝ := ⟨⟨val, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem incl_apply (φ : Exponent n) : incl φ = φ.val := rfl
@[simp] theorem val_zero : (0 : Exponent n).val = 0 := rfl
@[simp] theorem val_add (φ ψ : Exponent n) : (φ + ψ).val = φ.val + ψ.val := rfl
@[simp] theorem val_neg (φ : Exponent n) : (-φ).val = -φ.val := rfl
@[simp] theorem val_sub (φ ψ : Exponent n) : (φ - ψ).val = φ.val - ψ.val := rfl
@[simp] theorem val_smul (c : ℝ) (φ : Exponent n) : (c • φ).val = c • φ.val := rfl
@[simp] theorem val_sum {α : Type*} (s : Finset α) (φ : α → Exponent n) : (∑ a ∈ s, φ a).val = ∑ a ∈ s, (φ a).val := map_sum incl φ s

instance : SMul (GL (Fin n) 𝔸) (Exponent n) :=
  ⟨fun g φ => ⟨g • φ.1, by simp, by simp only [Test.act_apply, integral_mulVec, integral_eq, smul_zero]⟩⟩

@[simp] theorem val_act (g : GL (Fin n) 𝔸) (φ : Exponent n) : (g • φ).val = g • φ.val := rfl

instance : DistribMulAction (GL (Fin n) 𝔸) (Exponent n) := val_injective.distribMulAction ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ val_act
instance : SMulCommClass (GL (Fin n) 𝔸) ℝ (Exponent n) := ⟨fun _ _ _ => rfl⟩

def mirror : Exponent n →ₗ[ℝ] Exponent n := ⟨⟨fun φ => ⟨Test.mirror φ.1, by simp, by simp⟩, fun _ _ => ext (map_add ..)⟩, fun _ _ => ext (map_smul ..)⟩

@[simp] theorem val_mirror (φ : Exponent n) : (mirror φ).val = Test.mirror φ.val := rfl

abbrev level (φ : Exponent n) : ℕ := φ.val.level
protected abbrev gauge (φ : Exponent n) (k : ℕ) : ℝ := φ.val.gauge k

variable (n) in
structure Basis where
  fn : ℕ → Exponent n
  coeff : ℕ → Exponent n →ₗ[ℝ] ℝ
  weight : ℕ → ℝ
  one_le (i) : 1 ≤ weight i
  summable : Summable fun i => (weight i)⁻¹
  gauge_le (k) : ∃ a : ℕ, ∃ C > 0, ∀ i, (fn i).gauge k ≤ C * weight i ^ a
  coeff_le (a : ℕ) : ∃ k, ∃ C > 0, ∀ φ i, weight i ^ a * |coeff i φ| ≤ C * φ.gauge k
  level_dvd {φ i} : coeff i φ ≠ 0 → (fn i).level ∣ φ.level
  tendsto (φ k) : Tendsto (fun s : Finset ℕ => (φ - ∑ i ∈ s, coeff i φ • fn i).gauge k) atTop (𝓝 0)

class HasBasis : Prop where
  out (n : ℕ) : Nonempty (Basis n)

end Exponent

end Grand

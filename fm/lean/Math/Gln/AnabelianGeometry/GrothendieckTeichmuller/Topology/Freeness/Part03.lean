import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.Freeness.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.T

private theorem norm_exp_two_pi_I_mul₂ (s : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private theorem exp_div_two_notMem_range (s : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) / 2 ∉ Set.range a01.1 := by
  rintro ⟨i, hi⟩
  have h := norm_exp_two_pi_I_mul₂ s
  fin_cases i
  · simp [a01] at hi
    exact Complex.exp_ne_zero _ (by linear_combination -2 * hi)
  · simp [a01] at hi
    have : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) = 2 := by linear_combination -2 * hi
    rw [this] at h; norm_num at h

private theorem one_sub_exp_div_two_notMem_range (s : ℝ) : 1 - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) / 2 ∉ Set.range a01.1 := by
  rintro ⟨i, hi⟩
  have h := norm_exp_two_pi_I_mul₂ s
  fin_cases i
  · simp [a01] at hi
    have : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) = 2 := by linear_combination 2 * hi
    rw [this] at h; norm_num at h
  · simp [a01] at hi
    exact Complex.exp_ne_zero _ (by linear_combination 2 * hi)

def PuncturedLineBasePoint : PuncturedLine a01 := ⟨1 / 2, by simpa using exp_div_two_notMem_range 0⟩

def LoopAroundZero : Path PuncturedLineBasePoint PuncturedLineBasePoint where
  toFun s := ⟨_, exp_div_two_notMem_range s⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [PuncturedLineBasePoint]
  target' := by ext; simp [PuncturedLineBasePoint]

def LoopAroundOne : Path PuncturedLineBasePoint PuncturedLineBasePoint where
  toFun s := ⟨_, one_sub_exp_div_two_notMem_range s⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [PuncturedLineBasePoint]; norm_num
  target' := by ext; simp [PuncturedLineBasePoint]; norm_num

theorem standard_loopAroundZero_loopAroundOne : Std PuncturedLineBasePoint LoopAroundZero LoopAroundOne :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

import Mathlib
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeOneParameterSubgroups
set_option autoImplicit false
open Matrix NumberField
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
variable {F : Type} [Field F] [NumberField F]

abbrev gam (X : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) : GL (Fin 1) ℂ := (Matrix.isUnit_exp ((t : ℂ) • X)).unit

def fX (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (X : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) : ℂ :=
  c (GeneralLinearGroup.det (j (gam X t)))

theorem gam_add (X : Matrix (Fin 1) (Fin 1) ℂ) (s t : ℝ) : gam X (s + t) = gam X s * gam X t := by
  apply Units.ext
  rw [Units.val_mul, exp_one, exp_one, exp_one]
  ext a b; fin_cases a; fin_cases b
  simp [Matrix.mul_apply, add_mul, Complex.exp_add]

theorem gam_zero (X : Matrix (Fin 1) (Fin 1) ℂ) : gam X 0 = 1 := by
  apply Units.ext
  rw [exp_one]
  ext a b; fin_cases a; fin_cases b
  simp

section
variable (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (X : Matrix (Fin 1) (Fin 1) ℂ)

theorem fX_add_eq_mul (s t : ℝ) : fX c j X (s + t) = fX c j X s * fX c j X t := by
  simp [fX, gam_add]

theorem fX_zero_eq_one : fX c j X 0 = 1 := by simp [fX, gam_zero]

theorem norm_fX_eq_one (hc : ∀ z, ‖c z‖ = 1) (t : ℝ) : ‖fX c j X t‖ = 1 := hc _
end

section
variable {φ : RamanujanSelberg.G F 1 → ℂ} {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g))
include hφc

theorem phi_mul (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (g : RamanujanSelberg.G F 1) (h : GL (Fin 1) ℂ) :
    φ (g * j h) = φ g * c (GeneralLinearGroup.det (j h)) := by
  rw [hφc (g * j h), hφc g, map_mul, map_mul, mul_assoc]

theorem lie_eq (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (X : Matrix (Fin 1) (Fin 1) ℂ) (g : RamanujanSelberg.G F 1) :
    RamanujanSelberg.lie j X φ g = φ g * deriv (fX c j X) 0 := by
  have e : (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : ℂ) • X)).unit)) = fun t => φ g * fX c j X t :=
    funext fun t => phi_mul hφc j g _
  simp only [RamanujanSelberg.lie]
  rw [e, deriv_const_mul_field']

theorem differentiableAt_fX_zero (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (hs : RamanujanSelberg.SmoothAt j φ) (h1 : φ 1 ≠ 0)
    (X : Matrix (Fin 1) (Fin 1) ℂ) : DifferentiableAt ℝ (fX c j X) 0 := by
  obtain ⟨Φ, hΦ, hΦe⟩ := hs 1
  set C : ℝ → (Fin 1 → Fin 1 → ℂ) := fun t _ _ => Complex.exp (t * X 0 0)
  have hf : fX c j X = fun t => Φ (C t) / φ 1 := by
    funext t
    have e1 := hΦe (gam X t)
    rw [phi_mul hφc j 1 (gam X t)] at e1
    rw [eq_div_iff h1, mul_comm]
    unfold fX
    rw [e1]
    exact congrArg Φ (exp_one X t)
  have hU : IsOpen {x : Fin 1 → Fin 1 → ℂ | (Matrix.of x).det ≠ 0} :=
    isOpen_compl_singleton.preimage (Continuous.matrix_det continuous_id)
  have hmem : C 0 ∈ {x : Fin 1 → Fin 1 → ℂ | (Matrix.of x).det ≠ 0} := by
    simp [C]
  have hΦd : DifferentiableAt ℝ Φ (C 0) :=
    (hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
  have hC : DifferentiableAt ℝ C 0 := by
    refine differentiableAt_pi.2 fun _ => differentiableAt_pi.2 fun _ => ?_
    fun_prop
  rw [hf]
  exact (hΦd.comp 0 hC).div_const _
end

theorem inf_one {φ : RamanujanSelberg.G F 1 → ℂ} {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g))
    (h1 : φ 1 ≠ 0) (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) {l : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l) : ∃ l0, l = {l0} ∧
      (deriv (fX c j (Matrix.single 0 0 1)) 0 - Complex.I * deriv (fX c j (Matrix.single 0 0 Complex.I)) 0) / 2 = l0 := by
  obtain ⟨hc, -, hcap⟩ := h
  obtain ⟨l0, rfl⟩ := Multiset.card_eq_one.1 hc
  refine ⟨l0, rfl, ?_⟩
  have e := hcap 0 1
  simp only [RamanujanSelberg.capelli, RamanujanSelberg.elementaryLieDerivative, List.finRange_succ, List.finRange_zero] at e
  simp [lie_eq hφc] at e
  apply mul_left_cancel₀ h1
  rw [mul_comm (φ 1) l0, ← e]
  ring

end ArtinGaloisProofs.F8B_hecke

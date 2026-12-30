import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.CongruenceMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.CharacterOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def tG {R : Type} [CommRing R] (x : GL (Fin n) R) : GL (Fin n) R :=
  ⟨x.valᵀ, x.invᵀ, by rw [← transpose_mul, x.inv_val, transpose_one], by rw [← transpose_mul, x.val_inv, transpose_one]⟩

theorem transposeGL_transposeGL₂ {R : Type} [CommRing R] (x : GL (Fin n) R) : tG (tG x) = x := Units.ext rfl

theorem kl_tr (C : AdelicGLComponentProperties k n) {l : Pl k} {t : l.adicCompletion k} {κ : GL (Fin n) (l.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ l n t) : tG κ ∈ PrincipalCongruenceSubgroup₉ l n t := by
  refine ⟨(C.ko l _).2 fun a b => ⟨((C.ko l κ).1 h.1 b a).1, ((C.ko l κ).1 h.1 b a).2⟩, fun a b => ?_⟩
  have := h.2 b a
  rw [Matrix.sub_apply] at this ⊢
  rw [Matrix.one_apply] at this ⊢
  simpa [tG, eq_comm] using this

theorem scalarBlock_rank_one_mul {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal 1 (a * b) : GL (Fin 1) R) = blockScalarDiagonal 1 a * blockScalarDiagonal 1 b := by
  apply Units.ext
  ext i j
  have hi : i = j := Subsingleton.elim _ _
  subst hi
  simp [blockScalarDiagonal]

theorem diagOne_one {R : Type} [CommRing R] : (blockScalarDiagonal 1 (1 : Rˣ) : GL (Fin 1) R) = 1 := by
  apply Units.ext
  ext i j
  simp [blockScalarDiagonal, Matrix.one_apply, Matrix.diagonal_apply]

theorem localCharacter_mul₆ (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (a b : (l.adicCompletion k)ˣ) : cu χ l (a * b) = cu χ l a * cu χ l b := by
  simp only [cu, scalarBlock_rank_one_mul, map_mul]

theorem localCharacter_one (χ : (Ad k)ˣ →* ℂ) (l : Pl k) : cu χ l 1 = 1 := by
  simp only [cu, diagOne_one, map_one]

theorem truncatedCharacter_apply_unit (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (t : l.adicCompletion k) (κ : GL (Fin n) (l.adicCompletion k)) :
    DetCharacterTestFunction χ l t (of.symm κ.val) = if κ ∈ PrincipalCongruenceSubgroup₉ l n t then (cu χ l (GeneralLinearGroup.det κ))⁻¹ else 0 := by
  have hu : IsUnit (of (of.symm κ.val)) := κ.isUnit
  have e : hu.unit = κ := Units.ext rfl
  simp only [DetCharacterTestFunction, dif_pos hu, e]

theorem cond (l : Pl k) (χ : (Ad k)ˣ →* ℂ) (N t : l.adicCompletion k) (hB : IsCongruenceBiInvariant l t (DetCharacterTestFunction χ l N : Mx n _ → ℂ)) (htN : ‖t‖ ≤ ‖N‖) (κ : GL (Fin n) (l.adicCompletion k)) (hκ : κ ∈ PrincipalCongruenceSubgroup₉ l n t) :
    cu χ l (GeneralLinearGroup.det κ) = 1 := by
  have h := (hB κ hκ (of.symm (1 : GL (Fin n) (l.adicCompletion k)).val)).1
  have e : (of.symm (κ.val * of (of.symm (1 : GL (Fin n) (l.adicCompletion k)).val)) : Mx n _) = of.symm κ.val := by simp
  rw [e, truncatedCharacter_apply_unit, truncatedCharacter_apply_unit, if_pos (kl_mono l t N htN κ hκ), if_pos ⟨one_mem _, fun a b => by simp⟩, map_one, localCharacter_one] at h
  simpa using h

def fl (l : Pl k) (a : (l.adicCompletion k)ˣ) (Ψ : Mx n (l.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ) (x : GL (Fin n) (l.adicCompletion k)) : ℂ :=
  Ψ (fun i j => a.val * x.val j i) * conj (cu χ l (GeneralLinearGroup.det x))

theorem dualLocalFactor_mul_of_mem_congruenceSubgroup (C : AdelicGLComponentProperties k n) (l : Pl k) (a : (l.adicCompletion k)ˣ) (Ψ : Mx n (l.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ) (t : l.adicCompletion k) (hB : IsCongruenceBiInvariant l t Ψ)
    (hc : ∀ κ ∈ PrincipalCongruenceSubgroup₉ l n t, cu χ l (GeneralLinearGroup.det κ) = 1) (x κ : GL (Fin n) (l.adicCompletion k)) (hκ : κ ∈ PrincipalCongruenceSubgroup₉ l n t) : fl l a Ψ χ (x * κ) = fl l a Ψ χ x := by
  have e : (fun i j => a.val * (x * κ).val j i : Mx n (l.adicCompletion k)) = of.symm ((tG κ).val * of (fun i j => a.val * x.val j i)) := by
    funext i j
    simp only [Units.val_mul, Matrix.mul_apply, Finset.mul_sum, tG, of_symm_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [fl]
  rw [e, (hB _ (kl_tr C hκ) _).1, map_mul, localCharacter_mul₆, hc κ hκ, mul_one]

theorem mem_congruenceSubgroup_of_dualLocalFactor_ne_zero (C : AdelicGLComponentProperties k n) (l : Pl k) (a : (l.adicCompletion k)ˣ) (Ψ : Mx n (l.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ) (t : l.adicCompletion k)
    (hs : ∀ y : Mx n (l.adicCompletion k), Ψ y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n t, ∀ i j, y i j = a.val * κ.val i j) (x : GL (Fin n) (l.adicCompletion k)) (hx : fl l a Ψ χ x ≠ 0) : x ∈ PrincipalCongruenceSubgroup₉ l n t := by
  obtain ⟨κ, hκ, h⟩ := hs _ (left_ne_zero_of_mul hx)
  have : x = tG κ := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ a.ne_zero (h j i)
  rw [this]; exact kl_tr C hκ

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral

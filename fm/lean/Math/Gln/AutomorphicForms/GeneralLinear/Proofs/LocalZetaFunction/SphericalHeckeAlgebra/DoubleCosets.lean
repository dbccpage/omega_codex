import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.PolynomialOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

section pure
variable {R : Type} [CommRing R] {n : ℕ}
theorem transposeInv_mul₆ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)
theorem transposeInv_transposeInv₇ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (transpose_transpose _)
def tH : GL (Fin n) R →* GL (Fin n) R where
  toFun := transposeInverse₃
  map_one' := Units.ext (by simp [transposeInverse₃])
  map_mul' := transposeInv_mul₆
theorem transposeInv_scalarBlock (j : ℕ) (ϖ : Rˣ) : transposeInverse₃ (blockScalarDiagonal j ϖ : GL (Fin n) R) = (blockScalarDiagonal j ϖ)⁻¹ := Units.ext (diagonal_transpose _)
theorem transposeInv_inv₄ (g : GL (Fin n) R) : transposeInverse₃ g⁻¹ = (transposeInverse₃ g)⁻¹ := map_inv tH g

theorem scalarMatrix_mul_comm₃ (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  ext a b
  show (diagonal (fun a : Fin n => if a.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal (fun a : Fin n => if a.val < n then (t : R) else 1)) a b
  rw [diagonal_mul, mul_diagonal, if_pos a.2, if_pos b.2, mul_comm]

theorem dia_inv_mul_wl {j : ℕ} (hj : j ≤ n) (ϖ : Rˣ) : (blockScalarDiagonal j ϖ : GL (Fin n) R)⁻¹ * wl n = wl n * ((blockScalarDiagonal n ϖ)⁻¹ * blockScalarDiagonal (n - j) ϖ) := by
  apply Units.ext
  ext a b
  show (diagonal (fun a : Fin n => if a.val < j then ((ϖ⁻¹ : Rˣ) : R) else 1) * (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm (Equiv.refl (Fin n)) : Matrix (Fin n) (Fin n) R) a b =
    ((1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm (Equiv.refl (Fin n)) * (diagonal (fun a : Fin n => if a.val < n then ((ϖ⁻¹ : Rˣ) : R) else 1) * diagonal (fun a : Fin n => if a.val < n - j then (ϖ : R) else 1)) : Matrix (Fin n) (Fin n) R) a b
  rw [diagonal_mul_diagonal, diagonal_mul, mul_diagonal]
  simp only [submatrix_apply, Equiv.refl_apply, one_apply, Fin.revPerm_apply]
  by_cases h : a.rev = b
  · subst h
    have e : (a.rev.val < n - j) ↔ ¬ a.val < j := by rw [Fin.val_rev]; have := a.2; omega
    by_cases h2 : a.val < j
    · rw [if_pos h2, if_pos rfl, if_pos a.rev.2, if_neg (by rw [e]; exact not_not.2 h2)]; simp
    · rw [if_neg h2, if_pos rfl, if_pos a.rev.2, if_pos (e.2 h2)]; simp
  · simp [h]
end pure

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem mem_maximalCompact_iff_transposeInv_mem (C : AdelicGLComponentProperties k n) (x : GL (Fin n) (v.adicCompletion k)) : x ∈ KO v n ↔ transposeInverse₃ x ∈ KO v n := by
  rw [C.ko, C.ko]
  exact ⟨fun h a b => ⟨(h b a).2, (h b a).1⟩, fun h a b => ⟨(h b a).2, (h b a).1⟩⟩

theorem longestElement_mem_maximalCompact (C : AdelicGLComponentProperties k n) : (wl n : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  rw [C.ko]
  intro a b
  constructor
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix Fin.revPerm (Equiv.refl _) a b‖ ≤ 1
    rw [submatrix_apply, one_apply]; split_ifs <;> simp
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix (Equiv.refl _) Fin.revPerm a b‖ ≤ 1
    rw [submatrix_apply, one_apply]; split_ifs <;> simp

theorem ex_w (hd : DoubleCosetWeightSums) (hcos : SymmetricFunctions.St_cos) (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {j : ℕ} (hj : j ≤ n) :
    ∃ w, IsLeftBalanced (KO v n) (blockScalarDiagonal j ϖ) w ∧ IsRightBalanced (KO v n) (blockScalarDiagonal j ϖ) w := by
  obtain ⟨w, h1, h2⟩ := hd (GL (Fin n) (v.adicCompletion k)) (KO v n) (blockScalarDiagonal j ϖ) (fun x => (transposeInverse₃ x)⁻¹)
    (fun x y => by rw [transposeInv_mul₆, _root_.mul_inv_rev])
    (Function.Involutive.bijective fun x => by show (transposeInverse₃ (transposeInverse₃ x)⁻¹)⁻¹ = x; rw [transposeInv_inv₄, transposeInv_transposeInv₇, inv_inv])
    (fun x => by rw [(KO v n).inv_mem_iff]; exact mem_maximalCompact_iff_transposeInv_mem C x)
    (by rw [transposeInv_scalarBlock, inv_inv]) (GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hcos k v n j ϖ hϖ hj)
  exact ⟨w, ⟨h1, fun κ hκ κ' hκ' => (h2 κ hκ κ' hκ').1⟩, ⟨h1, fun κ hκ κ' hκ' => (h2 κ hκ κ' hκ').2⟩⟩

theorem hecke_comp_component (C : AdelicGLComponentProperties k n) (t : GL (Fin n) (v.adicCompletion k)) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) :
    hecke v t (θ ∘ gv v) = DoubleCosetSum₃ (KO v n) t θ ∘ gv v := by
  funext x
  simp only [hecke, DoubleCosetSum₃, Function.comp, map_mul, (C.jF v _).2.1]

theorem heckeOperators_rightInvariant_and_comm (hcm : ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute) (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i : ℕ} (hi : i ≤ n)
    {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) : IsRightInvariant (KO v n) (DoubleCosetSum₃ (KO v n) (blockScalarDiagonal i ϖ) θ) ∧
    ∀ j ≤ n, DoubleCosetSum₃ (KO v n) (blockScalarDiagonal i ϖ) (DoubleCosetSum₃ (KO v n) (blockScalarDiagonal j ϖ) θ) = DoubleCosetSum₃ (KO v n) (blockScalarDiagonal j ϖ) (DoubleCosetSum₃ (KO v n) (blockScalarDiagonal i ϖ) θ) := by
  obtain ⟨h1, -, h3⟩ := hcm k n v ϖ i (θ ∘ gv v) hϖ hi (fun x hx g => by
    simp only [Function.comp, map_mul, (C.jF v _).2.1]; exact hθ x hx _)
  refine ⟨fun x hx g => ?_, fun j hj => ?_⟩
  · have := h1 x hx (finitePlaceEmbedding v g)
    rw [hecke_comp_component C] at this
    simpa only [Function.comp, map_mul, (C.jF v _).2.1] using this
  · funext g
    have := congrFun (h3 j hj) (finitePlaceEmbedding v g)
    rw [hecke_comp_component C, hecke_comp_component C, hecke_comp_component C, hecke_comp_component C] at this
    simpa only [Function.comp, (C.jF v _).2.1] using this

theorem hs_inv (hd : DoubleCosetWeightSums) (hcos : SymmetricFunctions.St_cos) (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {j : ℕ} (hj : j ≤ n)
    {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) (g : GL (Fin n) (v.adicCompletion k)) :
    DoubleCosetSum₃ (KO v n) (blockScalarDiagonal j ϖ)⁻¹ θ g = DoubleCosetSum₃ (KO v n) (blockScalarDiagonal (n - j) ϖ) θ (g * (blockScalarDiagonal n ϖ)⁻¹) := by
  obtain ⟨w, hw, -⟩ := ex_w hd hcos C hϖ (Nat.sub_le n j)
  have hz : ∀ x : GL (Fin n) (v.adicCompletion k), (blockScalarDiagonal n ϖ)⁻¹ * x = x * (blockScalarDiagonal n ϖ)⁻¹ := fun x => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, scalarMatrix_mul_comm₃, mul_assoc, mul_inv_cancel, mul_one]
  have l2 := isLeftBalanced_of_doubleCoset_eq (lb_cen _ hz hw) (t' := (blockScalarDiagonal j ϖ)⁻¹) ((KO v n).inv_mem (longestElement_mem_maximalCompact C)) (longestElement_mem_maximalCompact C) (by
    rw [mul_assoc, dia_inv_mul_wl hj, inv_mul_cancel_left])
  rw [← lbA l2 hθ, act_mapDomain₃, ← lbA hw hθ]
  simp only [act, mul_assoc]

theorem hs_cen {z : GL (Fin n) (v.adicCompletion k)} (hz : ∀ x, z * x = x * z) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ)
    (g : GL (Fin n) (v.adicCompletion k)) : DoubleCosetSum₃ (KO v n) z θ g = θ (g * z) := by
  have l : IsLeftBalanced (KO v n) z (Finsupp.single z 1) := by
    refine ⟨fun x hx => ⟨1, (KO v n).one_mem, 1, (KO v n).one_mem, ?_⟩, fun κ hκ κ' hκ' => ?_⟩
    · have := Finsupp.support_single_subset hx
      simpa using this
    · rw [Finsupp.sum_single_index (by simp), if_pos]
      have : (κ * z * κ')⁻¹ * z = (κ * κ')⁻¹ := by
        rw [← hz κ, mul_assoc, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]
      exact (KO v n).inv_mem ((KO v n).mul_mem hκ hκ')
  rw [← lbA l hθ, act_single, one_mul]

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates

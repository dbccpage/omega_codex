import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.Frame
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.MatrixApproximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped NumberField TensorProduct Matrix Topology
open NumberField Filter
open scoped UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures.WeakApproximationDensity
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra
theorem finite_over (k : Type) [Field k] [NumberField k] (p : ℕ) [Fact p.Prime] :
    {w : Pl k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hp : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h0 : Ideal.span {(p : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hp
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ Ideal.span {(p : 𝓞 k)}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw
theorem rationalPointsDenseAtP_main : ThetaMeasures.UnitaryWeakApproximationAtP.RationalPointsDenseAtP := by
  intro k _ _ n p _ _ _ g U hU
  set S := (finite_over k p).toFinset with hSdef
  have hmem : ∀ w : Pl k, w ∈ S ↔ (p : 𝓞 k) ∈ w.asIdeal := fun w => by simp [S]
  set G := thA (n := n) (g.1.val) with hGdef
  have hG : G * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * Gᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := by
    have h0 : star g.1.val * g.1.val = 1 := by
      have := congrArg Units.val g.2
      simpa [Units.coe_star] using this
    have h1 : HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * Gᴴ * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * G = 1 := by
      rw [hGdef, ← adelicMatrixMap_star, ← map_mul, h0, map_one]
    have h2 := mul_eq_one_comm.1 h1
    calc G * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * Gᴴ = G * (HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * Gᴴ * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := by
          simp only [Matrix.mul_assoc, hermitianFormMatrix_mul_self, Matrix.mul_one]
      _ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := by rw [h2, Matrix.one_mul]
  set φ : ∀ w : Pl k, GL (UnitaryLift.OddUnitaryIndex n) (Fv k w) →* (UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ :=
    fun w => Units.map ((psW (n := n) w).symm : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv k w) →* UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)
  have hφc : ∀ w, Continuous (φ w) := fun w => Units.continuous_map (continuous_localMatrixEquiv_symm w)
  set V : ∀ w : Pl k, Set (GL (UnitaryLift.OddUnitaryIndex n) (Fv k w)) := fun w => φ w ⁻¹' U w
  have hV : ∀ w ∈ S, V w ∈ 𝓝 1 := fun w hw =>
    (hφc w).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU w ((hmem w).1 hw))
  obtain ⟨C, hC, hCw⟩ := exists_unitary_matrix_weak_approximation S G hG V hV
  have hC1 : C * (HermitianFormMatrix₂ n k * Cᴴ * HermitianFormMatrix₂ n k) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC, hermitianFormMatrix_mul_self]
  have hC2 : (HermitianFormMatrix₂ n k * Cᴴ * HermitianFormMatrix₂ n k) * C = 1 := mul_eq_one_comm.1 hC1
  let γu : (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)ˣ := ⟨C, HermitianFormMatrix₂ n k * Cᴴ * HermitianFormMatrix₂ n k, hC1, hC2⟩
  have hγ : γu ∈ UnitaryBaseChange.UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := by
    have hC3 : Cᴴ * C = 1 := by simpa [HermitianFormMatrix₂] using hC2
    show star γu * γu = 1
    exact Units.ext hC3
  refine ⟨⟨γu, hγ⟩, fun w hw => ?_⟩
  set y := UnitaryBaseChange.prW w (((UnitaryBaseChange.rationalUnitaryInclusion (E := k) ⟨γu, hγ⟩)⁻¹ * g).1)
  let x : GL (UnitaryLift.OddUnitaryIndex n) (Fv k w) :=
    Units.map ((psW (n := n) w) : UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w →* Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv k w)) y
  have hxy : φ w x = y := Units.ext (by
    show (psW (n := n) w).symm ((psW (n := n) w) y.val) = y.val
    exact (psW (n := n) w).symm_apply_apply _)
  have hxv : x.val = (C.map (AdelicSymplecticBasics.toV w))⁻¹ * G.map (AutomorphicRepresentationsGL.ev w) := by
    have e1 : y = (UnitaryBaseChange.prW w (UnitaryBaseChange.rationalUnitaryInclusion (E := k) ⟨γu, hγ⟩).1)⁻¹ * UnitaryBaseChange.prW w g.1 := by
      simp only [y, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    have e2 : x.val = psW (n := n) w y.val := rfl
    rw [e2, e1, Units.val_mul, map_mul]
    set z := UnitaryBaseChange.prW w (UnitaryBaseChange.rationalUnitaryInclusion (E := k) ⟨γu, hγ⟩).1
    have hz : psW (n := n) w z.val = C.map (AdelicSymplecticBasics.toV w) := localMatrixEquiv_rationalPoint w ⟨γu, hγ⟩
    have hzi : psW (n := n) w (z⁻¹).val = (C.map (AdelicSymplecticBasics.toV w))⁻¹ := by
      rw [← hz]
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hzi, localComponent_val, localMatrixEquiv_map_ev]
  have hx := hCw w ((hmem w).2 hw) x hxv
  have : φ w x ∈ U w := hx
  rwa [hxy] at this
end ThetaMeasures.WeakApproximationDensity

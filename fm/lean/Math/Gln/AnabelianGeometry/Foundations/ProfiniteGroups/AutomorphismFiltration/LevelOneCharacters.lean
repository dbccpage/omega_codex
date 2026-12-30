import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.LevelOneStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.AbelianizationCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.GradedAction

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem character_map_eq_natCast_mul {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [T2Space D] {I : Type} [DecidableEq I] {x : I → D} {i0 : I}
    {ch : I → D →* Multiplicative ℤ_[l]} (hG : Gen x) (hA : IsDualCharacterFamily₂ l x ch)
    (be : D ≃ₜ* D) (Q : ℕ) (g : I → D) (hbe : ∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹)
    (i : I) (y : D) :
    Multiplicative.toAdd (ch i (be y)) = (Q : ℤ_[l]) * Multiplicative.toAdd (ch i y) := by
  have h := (powerMapOnLowerCentralGraded_holds D I x i0 hG).1 be Q g hbe 1 le_rfl y (mem_closedLowerCentralSeries_one y)
  have hz := congrArg Multiplicative.toAdd ((hA.2.2 _).1 h i)
  simp only [pow_one, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
    nsmul_eq_mul] at hz
  linear_combination hz

theorem level_one_character_identity : LevelOneCharacterIdentity := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch hne hD B P Q G hB hP hE
  have hG : Gen x := hD.2.2.1
  have hCe : Ce x := hD.2.2.2.1
  have hA : IsDualCharacterFamily₂ l x ch := hD.2.2.2.2.2.1
  obtain ⟨fB, hfB⟩ := hB
  obtain ⟨fE, hfE⟩ := hE
  set E := P.symm.trans (B.symm.trans P) with hEdef
  have hEP : ∀ y, E (P y) = P (B.symm y) := by
    intro y; show P (B.symm (P.symm (P y))) = _; rw [ContinuousMulEquiv.symm_apply_apply]
  set f' : I → D := fun m => P.symm (E (G m) * fE m * (G m)⁻¹) with hf'def
  have hf' : ∀ m, B.symm (x m) = f' m * x m * (f' m)⁻¹ := by
    intro m; apply P.injective
    rw [← hEP]
    simp only [hP, map_mul, map_inv, map_pow, hfE.1, conj_pow, hf'def,
      ContinuousMulEquiv.apply_symm_apply]
    group
  have hE1 : ∀ i y, Multiplicative.toAdd (ch i (E y)) = Multiplicative.toAdd (ch i y) := by
    intro i y
    have := character_map_eq_natCast_mul (i0 := i0) hG hA E 1 fE (fun i => by rw [pow_one]; exact hfE.1 i) i y
    simpa using this
  have hBsC := conjugatorFamily_symm hfB
  have hBs1 : ∀ i y, Multiplicative.toAdd (ch i (B.symm y)) = Multiplicative.toAdd (ch i y) := by
    intro i y
    have := character_map_eq_natCast_mul (i0 := i0) hG hA B.symm 1 _ (fun i => by rw [pow_one]; exact hBsC.1 i) i y
    simpa using this
  have hP1 := character_map_eq_natCast_mul (i0 := i0) hG hA P Q G hP
  have key : ∀ i m, m ≠ i → Multiplicative.toAdd (ch i (fE m)) =
      -((Q : ℤ_[l]) * Multiplicative.toAdd (ch i (fB m))) := by
    intro i m hmi
    have e1 : B.symm (fB m)⁻¹ * x m * (B.symm (fB m)⁻¹)⁻¹ = f' m * x m * (f' m)⁻¹ := by
      rw [← hBsC.1 m, hf' m]
    have hc := hCe m (inv_mul_mem_centralizer_of_conj_eq e1)
    have hk := congrArg Multiplicative.toAdd (dualCharacter_eq_one_of_mem_zpowersClosure_ne hA (Ne.symm hmi) hc)
    have hw := hP1 i (f' m)
    have hPf : P (f' m) = E (G m) * fE m * (G m)⁻¹ := by
      rw [hf'def]; exact ContinuousMulEquiv.apply_symm_apply _ _
    rw [hPf] at hw
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one, hE1, hBs1] at hk hw
    linear_combination hw + (Q : ℤ_[l]) * hk
  refine ⟨fB, fun m => E (fB m) * fE m, hfB, conjugatorFamily_trans hfE hfB, ?_⟩
  intro i m m' hm hm'
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hE1, key i m hm, key i m' hm']
  ring

end AutFiltrationInduction
end G
end PadicSections

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.Unitriangular
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def finitePlaceComponentHom (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

omit [IsCMField k] in
theorem cpt_val (w : RamanujanSelberg.Pl k) (V : RamanujanSelberg.G k r) : (cpt w V).val = V.val.map (finitePlaceComponentHom w) := rfl

def Red (B0 : ℝ) (y : RamanujanSelberg.Ad k) : Prop := (∀ w : InfinitePlace k, ‖infinitePlaceComponentHom w y‖ ≤ B0) ∧ ∀ v : RamanujanSelberg.Pl k, Valued.v (finitePlaceComponentHom v y) ≤ 1

theorem unip_of_add (B0 : ℝ) (π : RamanujanSelberg.Ad k → k) (hπ : ∀ x : RamanujanSelberg.Ad k, Red B0 (x - algebraMap k _ (π x))) (r : ℕ) :
    ∃ B : ℝ, ∀ u : AdelicUpperUnipotent k r, ∃ γ : RationalGeneralLinear k r,
      (∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)) ≤ B ∧ ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)⁻¹) ≤ B) ∧
        γ.1 * u.1 ∈ SliceBoundedDenominatorSet 1 := by
  set c : ℝ := max B0 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 ≤ c := by linarith
  set E : ℝ := c + (r.factorial : ℝ) * c ^ r with hE
  have hcE : c ≤ E := le_add_of_nonneg_right (by positivity)
  refine ⟨(r : ℝ) * ((r : ℝ) * E), fun u => ?_⟩
  have hU := isUpperUnitriangular_of_mem_adelicUnipotent u
  set U := u.1.val with hUdef
  set G := gMat π U with hGdef
  have hG := isUpperUnitriangular_gMat π U
  have hdet : IsUnit G.det := by rw [det_eq_one_of_isUpperUnitriangular hG]; exact isUnit_one
  let γk : GL (Fin r) k := ⟨G, G⁻¹, Matrix.mul_nonsing_inv G hdet, Matrix.nonsing_inv_mul G hdet⟩
  let γ : RationalGeneralLinear k r := ⟨Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γk, ⟨γk, rfl⟩⟩
  refine ⟨γ, ?_⟩
  set V : RamanujanSelberg.G k r := γ.1 * u.1 with hVdef
  have hVval : V.val = G.map (algebraMap k (RamanujanSelberg.Ad k)) * U := rfl
  have hVU : IsUpperUnitriangularMatrix₃ V.val := by rw [hVval]; exact (isUpperUnitriangular_map _ hG).mul hU
  have hent : ∀ i j, V.val i j = 0 ∨ V.val i j = 1 ∨ Red B0 (V.val i j) := by
    intro i j
    rcases lt_trichotomy j i with h | h | h
    · left; exact hVU.1 i j h
    · subst h; right; left; exact hVU.2 j
    · right; right; rw [hVval, gMat_mul_gt π U hU i j h]; exact hπ _
  refine ⟨fun w => ?_, ?_⟩
  · have hb : ∀ i j, ‖cI w V i j‖ ≤ c := by
      intro i j
      rw [complexComponent_eq_map_infinitePlaceComponentHom, map_apply]
      rcases hent i j with h | h | h
      · rw [h, map_zero, norm_zero]; exact hc0
      · rw [h, map_one, norm_one]; exact hc1
      · exact (h.1 w).trans (le_max_left _ _)
    have hIU : IsUpperUnitriangularMatrix₃ (cI w V) := by rw [complexComponent_eq_map_infinitePlaceComponentHom]; exact isUpperUnitriangular_map _ hVU
    have hinv : cI w V⁻¹ = (cI w V)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← complexComponent_mul_distrib, mul_inv_cancel, complexComponent_map_one]
    have hb' : ∀ i j, ‖cI w V⁻¹ i j‖ ≤ E := by
      intro i j
      rw [hinv, inv_apply_eq_det_of_isUpperUnitriangular hIU]
      refine (norm_det_le _ c hc0 fun a b => ?_).trans (le_add_of_nonneg_left hc0)
      rcases updateRow_entry (cI w V) i j a b with e | e | e <;> rw [e]
      · exact hb a b
      · rw [norm_zero]; exact hc0
      · rw [norm_one]; exact hc1
    have hsum : ∀ M : Matrix (Fin r) (Fin r) ℂ, (∀ i j, ‖M i j‖ ≤ E) → ArtinGalois.KA.entrywiseNorm M ≤ (r : ℝ) * ((r : ℝ) * E) := by
      intro M hM
      unfold ArtinGalois.KA.entrywiseNorm
      calc ∑ i, ∑ j, ‖M i j‖ ≤ ∑ _i : Fin r, ∑ _j : Fin r, E := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM i j
        _ = (r : ℝ) * ((r : ℝ) * E) := by simp
    exact ⟨hsum _ fun i j => (hb i j).trans hcE, hsum _ hb'⟩
  · intro w i j
    have hF : ∀ a b, Valued.v ((cpt w V).val a b) ≤ 1 := by
      intro a b
      rw [cpt_val, map_apply]
      rcases hent a b with h | h | h
      · rw [h, map_zero, map_zero]; exact zero_le
      · rw [h, map_one, map_one]
      · exact h.2 w
    have hFU : IsUpperUnitriangularMatrix₃ (cpt w V).val := by rw [cpt_val]; exact isUpperUnitriangular_map _ hVU
    have hinv : (cpt w V⁻¹).val = ((cpt w V).val)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    refine ⟨by rw [Nat.cast_one, one_mul]; exact hF i j, ?_⟩
    rw [Nat.cast_one, one_mul, hinv, inv_apply_eq_det_of_isUpperUnitriangular hFU]
    refine val_det_le_one w _ fun a b => ?_
    rcases updateRow_entry ((cpt w V).val) i j a b with e | e | e <;> rw [e]
    · exact hF a b
    · rw [map_zero]; exact zero_le
    · rw [map_one]
end ArtinGaloisProofs.SliceL2Bound

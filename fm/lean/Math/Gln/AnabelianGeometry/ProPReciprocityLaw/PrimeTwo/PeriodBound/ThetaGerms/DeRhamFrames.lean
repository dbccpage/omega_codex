import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.Rigidity
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelRingDerivations

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Matrix MvPowerSeries MumfordTateTateForms.LG ProP.Family
open ProP.Family.Varieties (closedField mem_closedField isVarietyOver_fibre_iff)
open ProP.Count (Mat algebraicOver IsVarietyOver firstKind)
open Complex (I two_pi_I_ne_zero)

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {c : Fin g → ℕ}
  {S : Set ℂ} {Ω : Mat g ℂ} {T M F F' : Mat (g + g) ℂ} {a b : ℂ}

namespace Germs

def HasMultiplier (T : Mat (g + g) ℂ) (a : ℂ) : Prop := Tᵀ * riemannForm ℂ g * T = a • riemannForm ℂ g

namespace HasMultiplier
variable (h : HasMultiplier T a)
include h

theorem isUnit_det (ha : a ≠ 0) : IsUnit T.det := by
  have : IsUnit (a • riemannForm ℂ g) := isUnit_riemannForm.smul (Units.mk0 a ha)
  rw [← h, isUnit_iff_isUnit_det, det_mul] at this
  exact isUnit_of_mul_isUnit_right this

theorem transpose_mul (M : Mat (g + g) ℂ) :
    (T * M)ᵀ * riemannForm ℂ g * (T * M) = a • (Mᵀ * riemannForm ℂ g * M) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
  simp only [Matrix.transpose_mul, mul_assoc]

theorem mul (h' : HasMultiplier M b) : HasMultiplier (T * M) (a * b) := by
  rw [HasMultiplier, h.transpose_mul, h', smul_smul]

theorem smul (b : ℂ) : HasMultiplier (b • T) (b * (b * a)) := by
  simp only [HasMultiplier, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [h, smul_smul b a, smul_smul]

theorem inv (ha : a ≠ 0) : HasMultiplier T⁻¹ a⁻¹ := by
  rw [HasMultiplier, eq_inv_smul_iff₀ ha, ← h.transpose_mul, mul_nonsing_inv _ (h.isUnit_det ha)]
  simp

theorem map (σ : ℂ →+* ℂ) : HasMultiplier (T.map σ) (σ a) := by
  rw [HasMultiplier, ← map_riemannForm σ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext
  simp

end HasMultiplier

theorem thetaJet_mul (h : IsPeriodMatrix Ω) (T M N m β) :
    thetaJet Ω (T * M) N m β = subst (rowForm M) (thetaJet Ω T N m β) :=
  (hasTaylor_thetaJet h ..).unique ((hasTaylor_thetaJet h T N m β).comp (φ := (M *ᵥ ·))
    (hasTaylor_rowForm M) (mulVec_zero _))
    (.of_forall fun u => by rw [mulVec_mulVec])

theorem mem_of_jets_mem (h : IsPeriodMatrix Ω) (L : Subfield ℂ) (hT : HasMultiplier T a) (ha : a ≠ 0)
    (hM : HasMultiplier M 1) (hb : b ≠ 0) (first : ∀ β d, coeff d (thetaJet Ω T 1 0 β) / b ∈ L)
    (second : ∀ β d, coeff d (thetaJet Ω (T * M) 1 0 β) / b ∈ L) (i j) : M i j ∈ L := by
  refine LevelRing.Z.fixed L _ fun σ hσ => ?_
  have fixed {f : MvPowerSeries (Fin (g + g)) ℂ} (hf : ∀ d, coeff d f / b ∈ L) :
      (b⁻¹ • f).map σ.toRingHom = b⁻¹ • f := by
    ext d
    rw [coeff_map, coeff_smul, inv_mul_eq_div]
    exact hσ _ (hf d)
  have row (M : Mat (g + g) ℂ) : HasSubst (rowForm M) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp [rowForm]
  suffices T * M = T * M.map σ.toRingHom from
    (congrFun₂ (((isUnit_iff_isUnit_det _).2 (hT.isUnit_det ha)).mul_left_cancel this) i j).symm
  refine eq_of_thetaJet_eq h ((isUnit_iff_isUnit_det _).2 ((hT.mul hM).isUnit_det (by simpa)))
    (by rw [hT.mul hM, hT.mul (hM.map _), map_one]) fun β => (smul_right_inj (inv_ne_zero hb)).1 ?_
  rw [← fixed (second β), thetaJet_mul h, thetaJet_mul h, ← subst_smul (row _), ← subst_smul (row _),
    map_subst (row _), fixed (first β)]
  simp only [map_rowForm]

theorem torsionThetaJet_mem_closedField [Fact l.Prime] (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (v : Φ.T)
    (hV : IsVarietyOver S (Z v)) (ν m i α) : dz Φ (l ^ ν) m i α v ∈ closedField S := by
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  let E := algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  have base (f : RegK Φ K₀) : f.1 v ∈ E := by
    obtain ⟨G, hG, e⟩ := (LevelRing.brgRow _ _ _ Φ hF.b_dvd.2.1 _).1 f.2
    exact e v ▸ (Varieties.fld_le_iff hS hF v.2).2 ((isVarietyOver_fibre_iff hS hF v.2).1 hV)
      (LevelRing.Z.reg_fld Φ v hG)
  let value : BaseFunction Φ →+* ℂ := Pi.evalRingHom _ v
  have int : IsIntegral E (dz Φ (l ^ ν) m i α v) := (isIntegral_of_mem_levelRing std ν _ (thetaJet_mem_levelRing std ν m i α)).map_of_comp_eq
    ((value.comp (RegK Φ K₀).subtype).codRestrict E base) value rfl
  exact mem_closedField.2 (isIntegral_trans (A := E) _ int).isAlgebraic

theorem mul_mem_algebraicOver {p q r : Type} [Fintype q] {A : Matrix p q ℂ} {B : Matrix q r ℂ}
    (hA : ∀ i j, A i j ∈ algebraicOver S) (hB : ∀ i j, B i j ∈ algebraicOver S) (i j) :
    (A * B) i j ∈ algebraicOver S :=
  mem_closedField.1 (sum_mem fun _ _ => mul_mem (mem_closedField.2 (hA ..)) (mem_closedField.2 (hB ..)))

end Germs

open Germs

theorem framesInChart : FramesInChart := by
  intro K₀ n g Φ Z c l _ hS hF v hv
  have leg : HasMultiplier ((2 * Real.pi * I : ℂ) • Φ.per v) (2 * Real.pi * I) :=
    ((LevelRing.preRow _ _ _ Φ Z c l hS hF).1.dom.2.2 v hv).2
  obtain ⟨A, hA, hP⟩ := LevelRing.W.P_eq hF hS hv
  refine ⟨?_, ⟨(2 * Real.pi * I : ℂ)⁻¹ • A, ?_, ?_⟩, fun S hV i i' d => ?_⟩
  · have := leg.smul (2 * Real.pi * I : ℂ)⁻¹
    rwa [inv_smul_smul₀ two_pi_I_ne_zero, inv_mul_cancel₀ two_pi_I_ne_zero, mul_one] at this
  · exact ((isUnit_iff_isUnit_det _).2 hA.isUnit).smul (Units.mk0 _ (inv_ne_zero two_pi_I_ne_zero))
  · rw [Matrix.smul_mul, ← normalizedPeriods_eq_periods, ← hP, eq_inv_smul_iff₀ two_pi_I_ne_zero]
    exact Matrix.ext fun i j => (period_eq_two_pi_I_mul_periodMatrix v i j).symm
  obtain ⟨β, ν, -, jets⟩ := jetsInChart hS hF
  obtain ⟨hν, -, jets⟩ := jets v hv
  have mem (i d) : ν v * coeff d (thetaJet (Z v) ((2 * Real.pi * I : ℂ) • Φ.per v)⁻¹ 1 0 i) ∈
      closedField S := by
    obtain ⟨i, rfl⟩ := β.surjective i
    rw [← coeff_smul, jets, mul_nonsing_inv _ (leg.isUnit_det two_pi_I_ne_zero)]
    refine coeff_frameJet_mem _ _ (closedField S).toSubalgebra
      (fun _ _ => ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩) (fun α => ?_) d
    rw [coeff_taylorSeries_chartTheta hv]
    exact (closedField S).mul_mem (inv_mem (natCast_mem ..)) (torsionThetaJet_mem_closedField hS hF ⟨v, hv⟩ hV 0 0 i α)
  have := div_mem (mem i d) (mem i' 0)
  rwa [mul_div_mul_left _ _ hν, coeff_zero_eq_constantCoeff_apply, constantCoeff_thetaJet hV.1,
    torsionPoint_zero, mem_closedField] at this

theorem framesExist : FramesExist := fun _ _ hg h => by
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by decide) hg h
  exact ⟨_, framesInChart _ _ _ Φ Z 0 3 hS hF w hw⟩

theorem Germs.isUnit_det_frame (h : IsDeRhamFrame Ω F) : IsUnit F.det :=
  HasMultiplier.isUnit_det h.legendre (inv_ne_zero two_pi_I_ne_zero)

theorem _root_.MainClauses.AnabelianReciprocity.ProP.Two.IsDeRhamFrame.algebraic_change (h : IsDeRhamFrame Ω F)
    (h' : IsDeRhamFrame Ω F') (hV : IsVarietyOver S Ω) (i j) : (F' * F⁻¹) i j ∈ algebraicOver S := by
  obtain ⟨β', hβ'⟩ := Function.ne_iff.1 (Varieties.null_ne_zero hV.1)
  have ne := inv_ne_zero two_pi_I_ne_zero
  have hT := HasMultiplier.smul h'.legendre (2 * Real.pi * I)
  have hM := HasMultiplier.mul h'.legendre (.inv h.legendre ne)
  rw [mul_inv_cancel₀ two_pi_I_ne_zero, mul_one] at hT
  rw [mul_inv_cancel₀ ne] at hM
  have e : ((2 * Real.pi * I : ℂ) • F)⁻¹ = ((2 * Real.pi * I : ℂ) • F')⁻¹ * (F' * F⁻¹) := inv_eq_left_inv (by
    rw [Matrix.mul_assoc, Matrix.mul_smul, nonsing_inv_mul_cancel_right _ _ (isUnit_det_frame h),
      nonsing_inv_mul _ (hT.isUnit_det two_pi_I_ne_zero)])
  exact mem_closedField.1 (mem_of_jets_mem hV.1 (closedField S).toSubfield (hT.inv two_pi_I_ne_zero) ne hM hβ'
    (fun β d => mem_closedField.2 (h'.algebraic S hV β β' d))
    (e ▸ fun β d => mem_closedField.2 (h.algebraic S hV β β' d)) i j)

theorem Germs.endomorphism_mem (h : IsDeRhamFrame Ω F) (hV : IsVarietyOver S Ω) {φ} (hφ : IsHom Ω Ω φ)
    (i j) : (F * φ.map (Int.cast : ℤ → ℂ) * F⁻¹) i j ∈ algebraicOver S := by
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ :=
    exists_chart (l := 3) (by decide) (by have := i.pos; omega) hV.1
  have per := framesInChart _ _ _ Φ Z 0 3 hS hF w hw
  simpa only [LevelRing.dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_det_frame per)] using
    mul_mem_algebraicOver (per.algebraic_change h hV) (mul_mem_algebraicOver
      (Varieties.Frames.deRham_mem hS hF hw ((isVarietyOver_fibre_iff hS hF hw).1 hV)
        ((Varieties.hom_iff_isHom hS hF hw hw).2 hφ)) (h.algebraic_change per hV)) i j

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

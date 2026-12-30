import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

set_option autoImplicit false
open scoped Classical Matrix
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.IrreducibilityTransfer₂
variable {n : ℕ}

theorem unip_one {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x n) (hV : V.Irr) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsNilpotent M)
    (hc : ∀ w, M * V.ρ w = V.ρ w * M) : M = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hV.1⟩⟩
  have hS := hV.2 (LinearMap.ker M.mulVecLin) fun w a ha => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    rw [Matrix.mulVec_mulVec, hc w, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
  rcases hS with h | h
  · exfalso
    have inj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.1 h
    have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 inj
    obtain ⟨m, hm⟩ := hM
    have := hu.pow m
    rw [hm] at this
    exact not_isUnit_zero this
  · exact Matrix.ext_iff_mulVec.2 fun v => by
      have : v ∈ LinearMap.ker M.mulVecLin := h ▸ Submodule.mem_top
      simpa using this

theorem irr_move {p : ℕ} [Fact p.Prime] {x : LocalCorrespondence.LF} (ι : Ql p ≃+* ℂ) (V : LocalCorrespondence.WD x n) (hV : V.Irr)
    (u X : GL (Fin n) ℂ) (hu : IsNilpotent (u.val - 1)) (hc : ∀ w, u.val * V.ρ w = V.ρ w * u.val)
    (r : Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (T : Set (Γ p))
    (hr : ∀ w, ∃ γ ∈ T, (r γ).map ι * X.val = X.val * (LocalCorrespondence.LF.nrm 0 w • (V.ρ w * (u ^ (-LocalCorrespondence.LF.deg w) : GL (Fin n) ℂ).val)))
    (W : Submodule (PadicHodge.Qp p) (Fin n → PadicHodge.Qp p)) (hW : ∀ γ ∈ T, ∀ v ∈ W, r γ *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have e : u = 1 := Units.ext (sub_eq_zero.1 (unip_one V hV _ hu fun w => by
    rw [sub_mul, mul_sub, hc w]; simp))
  subst e
  let d : (Fin n → ℂ) → (Fin n → PadicHodge.Qp p) := fun y k => ι.symm ((X.val *ᵥ y) k)
  let S : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {y | d y ∈ W}
      zero_mem' := by
        have : d 0 = 0 := funext fun k => by simp [d]
        show d 0 ∈ W
        rw [this]; exact W.zero_mem
      add_mem' := fun {a b} ha hb => by
        have : d (a + b) = d a + d b := funext fun k => by simp [d, Matrix.mulVec_add]
        show d (a + b) ∈ W
        rw [this]; exact W.add_mem ha hb
      smul_mem' := fun c a ha => by
        have : d (c • a) = (ι.symm c : PadicHodge.Qp p) • d a := funext fun k => by simp [d, Matrix.mulVec_smul]
        show d (c • a) ∈ W
        rw [this]; exact W.smul_mem _ ha }
  have hS : ∀ w, ∀ a ∈ S, V.ρ w *ᵥ a ∈ S := fun w a ha => by
    obtain ⟨γ, hγ, eγ⟩ := hr w
    rw [one_zpow, Units.val_one, mul_one, (show LocalCorrespondence.LF.nrm 0 w = 1 by simp [LocalCorrespondence.LF.nrm]), one_smul] at eγ
    have : d (V.ρ w *ᵥ a) = r γ *ᵥ d a := funext fun k => by
      apply ι.injective
      simp only [d, RingEquiv.apply_symm_apply]
      rw [Matrix.mulVec_mulVec, ← eγ, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
    show d (V.ρ w *ᵥ a) ∈ W
    rw [this]; exact hW γ hγ _ ha
  have back : ∀ v : Fin n → PadicHodge.Qp p, d ((X⁻¹ : GL (Fin n) ℂ).val *ᵥ fun k => ι (v k)) = v := fun v => funext fun k => by
    simp only [d, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
      RingEquiv.symm_apply_apply]
  rcases hV.2 S hS with h | h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    have m : (X⁻¹ : GL (Fin n) ℂ).val *ᵥ (fun k => ι (v k)) ∈ S := by
      show d _ ∈ W
      rwa [back]
    rw [h, Submodule.mem_bot] at m
    rw [← back v, m]
    exact funext fun k => by simp [d]
  · refine .inr (eq_top_iff.2 fun v _ => ?_)
    have m : (X⁻¹ : GL (Fin n) ℂ).val *ᵥ (fun k => ι (v k)) ∈ S := h ▸ Submodule.mem_top
    have m' : d _ ∈ W := m
    rwa [back] at m'

end ArtinGaloisProofs.IrreducibilityTransfer₂

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DegreeOneExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section loc
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem deg_of_im (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) (hq : y.q = x.q) {w' : y.W} {w : x.W} (h : e.Im w' w) :
    LocalCorrespondence.LF.deg w = LocalCorrespondence.LF.deg w' := by
  obtain ⟨f, hf, hex⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex e
  have hf1 : f = 1 := by
    have h1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x
    rw [hq] at hf
    exact (Nat.pow_right_injective h1 (by simpa using hf.symm))
  obtain ⟨w0, h0, hd0⟩ := hex w'
  have : w = w0 := (hL.2.1.2.1 x y e w').unique h h0
  rw [this, hd0, hf1]; simp

theorem RF_eq_of_isRes (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (hq : y.q = x.q) {V : WD x n} {U : WD y n}
    (h : WD.IsRes e V U) {Φ : x.W} {Φ' : y.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hΦ' : LocalCorrespondence.LF.deg Φ' = -1) :
    InertiaInvariantFrobeniusRoots U Φ' = InertiaInvariantFrobeniusRoots V Φ := by
  obtain ⟨X, hXN, hXρ⟩ := h
  obtain ⟨w0, hw0, -⟩ := hL.2.1.2.1 x y e Φ'
  have hd0 : LocalCorrespondence.LF.deg w0 = -1 := by rw [deg_of_im hL e hq hw0, hΦ']
  rw [← frobenius_RF_eq_of_deg_eq_neg_one V hd0 hΦ]
  have hXi : X.val * (X⁻¹).val = 1 := by simp
  have hiX : (X⁻¹).val * X.val = 1 := by simp
  have fwd : ∀ z ∈ V.inertiaInvariantsKerMonodromy, X.val *ᵥ z ∈ U.inertiaInvariantsKerMonodromy := by
    intro z hz
    obtain ⟨h1, h2⟩ := (mem_inertiaInvariants_ker_iff V z).1 hz
    refine (mem_inertiaInvariants_ker_iff U _).2 ⟨fun w' hw' => ?_, ?_⟩
    · obtain ⟨w, hw, -⟩ := hL.2.1.2.1 x y e w'
      rw [Matrix.mulVec_mulVec, hXρ w' w hw, ← Matrix.mulVec_mulVec, h1 w (by rw [deg_of_im hL e hq hw, hw'])]
    · rw [Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  have bwd : ∀ z ∈ U.inertiaInvariantsKerMonodromy, (X⁻¹).val *ᵥ z ∈ V.inertiaInvariantsKerMonodromy := by
    intro z hz
    obtain ⟨h1, h2⟩ := (mem_inertiaInvariants_ker_iff U z).1 hz
    refine (mem_inertiaInvariants_ker_iff V _).2 ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨w', hw'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e hd hq w
      have e1 : V.ρ w * (X⁻¹).val = (X⁻¹).val * U.ρ w' := by
        calc V.ρ w * (X⁻¹).val = (X⁻¹).val * X.val * V.ρ w * (X⁻¹).val := by rw [hiX, Matrix.one_mul]
          _ = (X⁻¹).val * (U.ρ w' * X.val) * (X⁻¹).val := by rw [hXρ w' w hw']; simp [Matrix.mul_assoc]
          _ = (X⁻¹).val * U.ρ w' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hXi, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, h1 w' (by rw [← deg_of_im hL e hq hw', hw])]
    · have hXN' : V.N * (X⁻¹).val = (X⁻¹).val * U.N := by
        calc V.N * (X⁻¹).val = (X⁻¹).val * X.val * V.N * (X⁻¹).val := by rw [hiX, Matrix.one_mul]
          _ = (X⁻¹).val * (U.N * X.val) * (X⁻¹).val := by rw [hXN]; simp [Matrix.mul_assoc]
          _ = (X⁻¹).val * U.N := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hXi, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hXN', ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  let E : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] U.inertiaInvariantsKerMonodromy :=
    { toFun := fun z => ⟨X.val *ᵥ z.1, fwd z.1 z.2⟩
      invFun := fun z => ⟨(X⁻¹).val *ᵥ z.1, bwd z.1 z.2⟩
      map_add' := fun a b => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c a => Subtype.ext (by simp [Matrix.mulVec_smul])
      left_inv := fun z => Subtype.ext (by simp [Matrix.mulVec_mulVec, hiX])
      right_inv := fun z => Subtype.ext (by simp [Matrix.mulVec_mulVec, hXi]) }
  unfold InertiaInvariantFrobeniusRoots
  rw [← LinearEquiv.charpoly_conj E]
  congr 2
  apply LinearMap.ext
  rintro ⟨z, hz⟩
  apply Subtype.ext
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  show U.ρ Φ' *ᵥ z = X.val *ᵥ (V.ρ w0 *ᵥ ((X⁻¹).val *ᵥ z))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hXρ Φ' w0 hw0, Matrix.mul_assoc, hXi, Matrix.mul_one]

theorem single_iso {m : ℕ} {d : Fin 1 → ℕ} {A : ∀ i, WD x (d i)} {B : WD x m}
    (h : WD.IsSum A (fun _ => (0 : ℂ)) B) : ∃ hm : d 0 = m, (hm ▸ A 0 : WD x m).Iso B := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  have hm : d 0 = m := by rw [hn]; simp
  refine ⟨hm, ?_⟩
  have hj0 := hj 0
  have hsp0 : LinearMap.range (j 0).mulVecLin = ⊤ := by
    rw [← hsp]
    exact le_antisymm (le_iSup (fun i => LinearMap.range (j i).mulVecLin) 0)
      (iSup_le fun i => by rw [Subsingleton.elim i 0])
  clear hsp hj hn
  subst hm
  show (A 0).Iso B
  have hu : IsUnit (j 0) := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro z
    have : z ∈ LinearMap.range (j 0).mulVecLin := by rw [hsp0]; trivial
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb⟩
  refine ⟨hu.unit, ?_, fun w => ?_⟩
  · simp [hj0.1]
  · have e0 : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by unfold LocalCorrespondence.LF.nrm; simp
    simp [hj0.2 w, e0]

end loc
end ArtinGaloisProofs.a12_b41

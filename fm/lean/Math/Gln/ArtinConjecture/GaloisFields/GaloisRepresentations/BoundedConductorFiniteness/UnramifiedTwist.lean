import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.ProjectionFormula
set_option autoImplicit false
set_option maxHeartbeats 400000
open LocalCorrespondence (WD)
open Matrix
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

theorem nrm_ne {x : LocalCorrespondence.LF} (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (q_ne_zero x))

theorem tw_irr {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (h : V.Irr) (s : ℂ) : (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s).Irr := by
  refine ⟨h.1, fun S hS => h.2 S fun w a ha => ?_⟩
  have h1 := hS w a ha
  change (LocalCorrespondence.LF.nrm s w • V.ρ w) *ᵥ a ∈ S at h1
  rw [Matrix.smul_mulVec] at h1
  have h2 := S.smul_mem (LocalCorrespondence.LF.nrm s w)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ (nrm_ne s w), one_smul] at h2

theorem hom_self_pos {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (hn : 0 < n) : 0 < hom V V := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold hom
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, fun w => by simp⟩, ?_⟩
  intro h
  have := congrArg Subtype.val h
  exact one_ne_zero this

theorem commute_of_unramifiedTwist {x : LocalCorrespondence.LF} {n m : ℕ} {V : WD x n} {U : WD x m} (h : ArtinGalois.ConverseMainTheoremsReduction.UTw V U) (a b : x.W)
    (hc : V.ρ a * V.ρ b = V.ρ b * V.ρ a) : U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
  obtain ⟨z, hm, j, hj, hNρ⟩ := h
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  subst hm
  have hsurj : Function.Surjective (j ()).mulVec := by
    have : LinearMap.range (j ()).mulVecLin = ⊤ := by simpa using hj
    exact LinearMap.range_eq_top.mp this
  have hu : IsUnit (j ()) := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  have hdet : IsUnit (j ()).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  set J := j ()
  have hJ1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hdet
  have hJ2 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hdet
  have hr : ∀ w, U.ρ w = LocalCorrespondence.LF.nrm z w • (J * V.ρ w * J⁻¹) := fun w => by
    have e := (hNρ ()).2 w
    calc U.ρ w = U.ρ w * J * J⁻¹ := by rw [Matrix.mul_assoc, hJ1, Matrix.mul_one]
      _ = _ := by rw [e, Matrix.smul_mul]
  rw [hr a, hr b, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (LocalCorrespondence.LF.nrm z a)]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J⁻¹ J, hJ2, Matrix.one_mul, ← Matrix.mul_assoc J⁻¹ J, hJ2, Matrix.one_mul,
    ← Matrix.mul_assoc (V.ρ a), hc, Matrix.mul_assoc]

theorem unramifiedTwist_of_twist_trace_eq (hA : WDa) {x : LocalCorrespondence.LF} {d m : ℕ} (P : WD x d) (U : WD x m) (hP : P.N = 0) (hU : U.N = 0) (z : ℂ)
    (htr : (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ P z).tr = U.tr) : ArtinGalois.ConverseMainTheoremsReduction.UTw P U := by
  obtain ⟨h, g, hg⟩ := (hA x).1 d m (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ P z) U htr
  subst h
  refine ⟨z, by simp, fun _ => (g⁻¹ : GL (Fin m) ℂ).val, ?_, fun _ => ⟨by simp [hP, hU], fun w => ?_⟩⟩
  · simp only [ciSup_const]
    refine LinearMap.range_eq_top.mpr fun b => ⟨g.val *ᵥ b, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · have e := hg w
    change (LocalCorrespondence.LF.nrm z w • P.ρ w) * g.val = g.val * U.ρ w at e
    have h1 : (g⁻¹ : GL (Fin m) ℂ).val * g.val = 1 := Units.inv_mul g
    have h2 : g.val * (g⁻¹ : GL (Fin m) ℂ).val = 1 := Units.mul_inv g
    calc U.ρ w * (g⁻¹ : GL (Fin m) ℂ).val
        = (g⁻¹ : GL (Fin m) ℂ).val * (g.val * U.ρ w) * (g⁻¹ : GL (Fin m) ℂ).val := by
          rw [← Matrix.mul_assoc _ g.val, h1, Matrix.one_mul]
      _ = (g⁻¹ : GL (Fin m) ℂ).val * (LocalCorrespondence.LF.nrm z w • P.ρ w) := by
          rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_smul]

end ArtinGaloisProofs.BoundedConductorFiniteness₂

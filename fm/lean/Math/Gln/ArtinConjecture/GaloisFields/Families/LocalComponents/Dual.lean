import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SupercuspidalDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.GenericTwist
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.InvolutionTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.InvolutionTwistDual

variable {x : LF} {n : ℕ}

theorem irr_dual {V U : WD x n} (hd : V.IsDual U) (h : V.Irr) : U.Irr := by
  obtain ⟨B, -, hB⟩ := hd
  refine ⟨h.1, fun S hS => ?_⟩
  let T : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {a | ∀ s ∈ S, a ⬝ᵥ (B.val *ᵥ s) = 0}
      add_mem' := fun {a b} ha hb s hs => by rw [add_dotProduct, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ => zero_dotProduct _
      smul_mem' := fun c a ha s hs => by rw [smul_dotProduct, ha s hs, smul_zero] }
  have hT : ∀ w, ∀ a ∈ T, V.ρ w *ᵥ a ∈ T := by
    intro w a ha s hs
    have hs' : U.ρ w⁻¹ *ᵥ s ∈ S := hS _ _ hs
    have e : s = U.ρ w *ᵥ (U.ρ w⁻¹ *ᵥ s) := by
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
    rw [e, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hB w]
    exact ha _ hs'
  rcases h.2 T hT with hb | ht
  · right
    by_contra hS'
    obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hS') inferInstance
    let b : Fin n → ℂ := fun i => f (Pi.single i 1)
    have hb' : ∀ s, b ⬝ᵥ s = f s := fun s => by
      conv_rhs => rw [pi_eq_sum_univ' s, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let a : Fin n → ℂ := b ᵥ* (↑B⁻¹ : Mat n)
    have ha : a ∈ T := fun s hs => by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one, hb']
      have : f s ∈ S.map f := ⟨s, hs, rfl⟩
      rwa [hfS, Submodule.mem_bot] at this
    rw [hb, Submodule.mem_bot] at ha
    apply hf
    apply LinearMap.ext
    intro s
    rw [← hb' s]
    have : b = 0 := by
      have h0 : a ᵥ* B.val = 0 := by rw [ha, Matrix.zero_vecMul]
      simpa [a, Matrix.vecMul_vecMul] using h0
    rw [this, zero_dotProduct]; rfl
  · left
    rw [Submodule.eq_bot_iff]
    intro s hs
    have h0 : B.val *ᵥ s = 0 := dotProduct_eq_zero _ fun a => by
      rw [dotProduct_comm]
      have : a ∈ T := ht ▸ Submodule.mem_top
      exact this s hs
    have := congrArg ((↑B⁻¹ : Mat n) *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec] using this

theorem tempered_of_irreducible_of_norm_det_eq_one {U : WD x n} (h : U.Irr) (hdet : ∀ w, ‖(U.ρ w).det‖ = 1) : U.IsTemperedParameter := by
  refine ⟨1, fun _ => n, fun _ => U, fun _ => ⟨⟨n, 0, U, h, by ring, 1, ?_, fun w => ?_⟩, fun w => ?_⟩,
    by simp, fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
  · refine le_antisymm le_top (le_trans ?_ (le_iSup _ 0))
    simp [LinearMap.range_id]
  · simp [nrm]
  · simp [hdet w, nrm]
  · simp [LinearMap.range_id]
  · simp [nrm]

theorem thGL_scalar_eq_scalar_inv (z : x.Kˣ) :
    ArtinGalois.Fam.inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal n z : x.G n) = (RamanujanSelberg.blockScalarDiagonal n z⁻¹ : x.G n) := by
  apply Units.ext
  show (((RamanujanSelberg.blockScalarDiagonal n z : x.G n)⁻¹).val)ᵀ = (RamanujanSelberg.blockScalarDiagonal n z⁻¹ : x.G n).val
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, Matrix.transpose_apply, eq_comm]

theorem core (x : LF) (n : ℕ) (σ : Irr x n) (hn : 0 < n) (hsc : σ.SC) (hg : σ.Generic)
    (hω : ∃ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) :
    ∃ σ₂ : Irr x n, σ.IsDual σ₂ ∧ σ₂.Generic ∧ (∃ ω : x.Kˣ →* ℂˣ, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      ∀ (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec), IsLocalLanglandsData a ε r → (r x n σ₂).IsTemperedParameter := by
  obtain ⟨ω, hcc, hu⟩ := hω
  have htw := ArtinGaloisProofs.OrdinaryPartLine.thIrr_tw σ
  have hd : σ.IsDual (ArtinGaloisProofs.OrdinaryPartLine.thIrr σ) := ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist x n σ _ htw
  have hcc₂ : (ArtinGaloisProofs.OrdinaryPartLine.thIrr σ).IsCentralCharacter ω⁻¹ := fun z v => by
    show σ.π (ArtinGalois.Fam.inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal n z : x.G n)) v = (ω⁻¹ z : ℂ) • v
    rw [thGL_scalar_eq_scalar_inv]
    exact (hcc z⁻¹ v).trans (by rw [map_inv, MonoidHom.inv_apply]; rfl)
  have hu₂ : ∀ z, ‖((ω⁻¹ : x.Kˣ →* ℂˣ) z : ℂ)‖ = 1 := fun z => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  refine ⟨_, hd, ArtinGalois.Fam.genTw_holds x n σ _ htw hg, ⟨_, hcc₂, hu₂⟩, fun a ε r hL => ?_⟩
  have R := hL.2.2
  exact tempered_of_irreducible_of_norm_det_eq_one (irr_dual (R.dual x n σ _ hd) ((R.sc x n σ hn).1 hsc)) fun w => by
    rw [R.cc x n _ _ hcc₂ w]
    exact hu₂ _

end ArtinGaloisProofs.InvolutionTwistDual

theorem ArtinGalois.AutomorphicHeckeAnalysis.MemK2.kDual_holds : ArtinGalois.AutomorphicHeckeAnalysis.MemK2.SupercuspidalUnitaryConjugateDual := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MemK2.SupercuspidalUnitaryConjugateDual
  intro _ x n σ hn hsc hg hω _
  exact ArtinGaloisProofs.InvolutionTwistDual.core x n σ hn hsc hg hω

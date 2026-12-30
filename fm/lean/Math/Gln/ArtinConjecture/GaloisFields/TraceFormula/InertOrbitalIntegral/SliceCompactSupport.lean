import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.LowerBlock
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertSliceCompactSupport
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem sigma_symm_cont : Continuous Q.σ.symm :=
  (AddMonoidHomClass.isometry_of_norm Q.σ.symm (fun x => by
    have h := ArtinGaloisProofs.InertUnramifiedVector.norm_σ Q (Q.σ.symm x)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm)).continuous

theorem q_ne : (Q.x.q : ℝ) ≠ 0 := by
  rw [Nat.cast_ne_zero, LocalCorrespondence.LF.q]
  exact (Ideal.absNorm_eq_zero_iff).not.2 Q.x.v.ne_bot

theorem supp {n r : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : HasCompactSupport Φ) (hr : 2 * r < n) (t : ℤ) :
    HasCompactSupport (fun a : Q.x.G r =>
      if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral n r Φ a else 0) := by
  let π : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin r) (Fin r) Q.x.K := fun S i j =>
    Q.σ.symm (S ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩)
  have hπ : Continuous π := continuous_pi fun i => continuous_pi fun j =>
    (sigma_symm_cont Q).comp ((continuous_apply _).comp (continuous_apply _))
  have hC : IsCompact (π '' tsupport Φ) := hΦ.image hπ
  set D := π '' tsupport Φ ∩ {M | ‖M.det‖ = (Q.x.q : ℝ) ^ t} with hDdef
  have hD : IsCompact D := hC.inter_right (isClosed_eq (continuous_id.matrix_det.norm) continuous_const)
  have hdet : ∀ M ∈ D, M.det ≠ 0 := fun M hM h => by
    have h2 : ‖M.det‖ = (Q.x.q : ℝ) ^ t := hM.2
    rw [h, norm_zero] at h2
    exact zpow_ne_zero t (q_ne Q) h2.symm
  have hinv : ContinuousOn (fun M : Matrix (Fin r) (Fin r) Q.x.K => M⁻¹) D := by
    refine ContinuousOn.congr (f := fun M : Matrix (Fin r) (Fin r) Q.x.K => (M.det)⁻¹ • M.adjugate) ?_ ?_
    · exact (continuous_id.matrix_det.continuousOn.inv₀ hdet).smul continuous_id.matrix_adjugate.continuousOn
    · intro M _
      show M⁻¹ = (M.det)⁻¹ • M.adjugate
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hD' : IsCompact ((fun M : Matrix (Fin r) (Fin r) Q.x.K => M⁻¹) '' D) := hD.image_of_continuousOn hinv
  have hT : IsCompact (D ×ˢ (MulOpposite.unop ⁻¹' ((fun M : Matrix (Fin r) (Fin r) Q.x.K => M⁻¹) '' D))) :=
    hD.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hD')
  have hE := Units.isClosedEmbedding_embedProduct.isCompact_preimage hT
  have h2s : T2Space (Q.x.G r) := Units.instT2Space
  have : R1Space (Q.x.G r) := T2Space.r1Space
  refine HasCompactSupport.intro hE (fun a ha => ?_)
  by_contra hne
  apply ha
  have h1 : ‖a.val.det‖ = (Q.x.q : ℝ) ^ t := by
    by_contra h
    exact hne (if_neg h)
  have hH : Q.InertSliceIntegral n r Φ a ≠ 0 := by
    intro h0; exact hne (by rw [if_pos h1, h0])
  have hmem : a.val ∈ π '' tsupport Φ := by
    by_contra hno
    apply hH
    have hz : ∀ b : (QL.InertMiddleCoordinates n r → Q.y.K) × (QL.OffBlockIndex n r → Q.x.K),
        Φ (Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r b.1 b.2)) = 0 := by
      intro b
      by_contra hb
      apply hno
      refine ⟨_, subset_tsupport _ hb, ?_⟩
      refine Matrix.ext fun i j => ?_
      simp only [π]
      rw [low Q hr a b.1 b.2 i j, RingEquiv.symm_apply_apply]
    unfold QL.InertSliceIntegral
    simp [hz]
  refine ⟨⟨hmem, h1⟩, ?_⟩
  refine ⟨a.val, ⟨hmem, h1⟩, ?_⟩
  simp [Units.embedProduct, Matrix.coe_units_inv]

end ArtinGaloisProofs.InertSliceCompactSupport

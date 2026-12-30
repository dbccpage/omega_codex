import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.TateRamifiedConstant
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.GL1Character
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.ConductorExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.MonomialConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.ZetaIntegralOne
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.DualZetaIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.FourierTransformOfBall
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.GaussSumShell
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.WeilGroupCharacters

theorem iso_one {y : LocalCorrespondence.LF} {V U : LocalCorrespondence.WD y 1} (h : V.Iso U) (w : y.W) : U.ρ w = V.ρ w := by
  obtain ⟨X, -, hX⟩ := h
  have hd : X.val 0 0 ≠ 0 := by
    have h1 := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
    rwa [Matrix.det_fin_one] at h1
  have e := congrFun (congrFun (hX w) 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at e
  ext i j
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue]
  exact mul_right_cancel₀ hd (by rw [e, mul_comm])

theorem continuous_scalar_matrix_rank_one {y : LocalCorrespondence.LF} : Continuous fun z : y.Kˣ => (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · change Continuous (fun z : y.Kˣ => ((RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) : Matrix (Fin 1) (Fin 1) y.K))
    have : (fun z : y.Kˣ => ((RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) : Matrix (Fin 1) (Fin 1) y.K)) =
        fun z : y.Kˣ => (diagonal fun _ : Fin 1 => (z : y.K)) := funext fun z => ArtinGaloisProofs.a5_cc.scalarMatrix_coe_eq_diagonal 1 z
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val)
  · change Continuous (fun z : y.Kˣ => (((RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1)⁻¹ : y.G 1) : Matrix (Fin 1) (Fin 1) y.K))
    have : (fun z : y.Kˣ => (((RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1)⁻¹ : y.G 1) : Matrix (Fin 1) (Fin 1) y.K)) =
        fun z : y.Kˣ => (diagonal fun _ : Fin 1 => ((z⁻¹ : y.Kˣ) : y.K)) := by
      funext z
      have hi : (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1)⁻¹ = RamanujanSelberg.blockScalarDiagonal 1 z⁻¹ :=
        inv_eq_of_mul_eq_one_right (by rw [← ArtinGaloisProofs.a5_cc.scalarMatrixGL_mul, mul_inv_cancel, ArtinGaloisProofs.a5_cc.scalarMatrixGL_one])
      rw [hi]
      exact ArtinGaloisProofs.a5_cc.scalarMatrix_coe_eq_diagonal 1 z⁻¹
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_coe_inv)

theorem weilCharacter_trivial_near_one : ArtinGalois.EllipticWhittakerLocal.WeilCharacterSmooth := by
  intro a εf rr hL y χ ϖ hϖ
  obtain ⟨σ, hσ⟩ := hL.2.2.surj y 1 χ
  obtain ⟨ω, hω⟩ := ArtinGaloisProofs.a5_cc.cc_of σ
  have hcc := hL.2.2.cc y 1 σ ω hω
  have : Nontrivial σ.V := (ArtinGaloisProofs.a5_cc.irred_of σ.π σ.irr).1
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.V)
  let S : Set y.Kˣ := (fun z : y.Kˣ => (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1)) ⁻¹' {g | σ.π g v = v}
  have hS : IsOpen S := (σ.smooth v).preimage continuous_scalar_matrix_rank_one
  obtain ⟨O, hO, hOS⟩ := (Units.isEmbedding_val₀ (G₀ := y.K)).isInducing.isOpen_iff.1 hS
  have h1 : (1 : y.K) ∈ O := by
    have : (1 : y.Kˣ) ∈ S := by
      show σ.π (RamanujanSelberg.blockScalarDiagonal 1 (1 : y.Kˣ)) v = v
      rw [ArtinGaloisProofs.a5_cc.scalarMatrixGL_one, map_one]; rfl
    rw [← hOS] at this
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 1 h1
  have hlt : ‖(ϖ : y.K)‖ < 1 := ArtinGaloisProofs.TateRamifiedLocalConstant.unif_norm_lt hϖ
  obtain ⟨f, hf⟩ := exists_pow_lt_of_lt_one hδ hlt
  refine ⟨f, fun w hw _ => ?_⟩
  have hz : ((a y w : y.Kˣ) : y.K) ∈ O := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hw (by rw [norm_pow]; exact hf)
  have hzS : a y w ∈ S := by rw [← hOS]; exact hz
  have e1 : σ.π (RamanujanSelberg.blockScalarDiagonal 1 (a y w)) v = v := hzS
  rw [hω] at e1
  have hω1 : ω (a y w) = 1 := by
    apply Units.ext
    by_contra hne
    apply hv
    have e2 : ((ω (a y w) : ℂ) - 1) • v = 0 := by rw [sub_smul, e1, one_smul, sub_self]
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hne)
  rw [iso_one hσ w]
  apply ArtinGaloisProofs.TateRamifiedLocalConstant.one_eq
  rw [hcc w, hω1, Units.val_one]

theorem condEx : ArtinGalois.EllipticWhittakerLocal.CondExSt := ArtinGalois.EllipticWhittakerLocal.e6CondEx_holds weilCharacter_trivial_near_one
theorem gl1Rep : ArtinGalois.EllipticWhittakerLocal.GL1RepSt := ArtinGalois.EllipticWhittakerLocal.gl1RepOfSmoothCharacter_holds weilCharacter_trivial_near_one
theorem zetaDual : ArtinGalois.EllipticWhittakerLocal.ZetaDualSt := ArtinGalois.EllipticWhittakerLocal.e6ZetaDual_holds ArtinGalois.EllipticWhittakerLocal.e6HatBall_holds ArtinGalois.EllipticWhittakerLocal.e6Gauss_holds
theorem tateRam : ArtinGalois.EllipticWhittakerLocal.TateRamSt := ArtinGalois.EllipticWhittakerLocal.e6TateRam_holds gl1Rep ArtinGalois.EllipticWhittakerLocal.e6ZetaOne_holds zetaDual
theorem charCond : ArtinGalois.EllipticWhittakerLocal.CharCondSt := ArtinGalois.EllipticWhittakerLocal.e6CharJoin_holds condEx tateRam

end ArtinGaloisProofs.WeilGroupCharacters

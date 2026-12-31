import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.StabiliserFactor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

instance borelSpace_localField (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
instance secondCountableTopology_localField (x : LocalCorrespondence.LF) : SecondCountableTopology x.K :=
  inferInstanceAs (SecondCountableTopology (AdelicSymplecticBasics.Fv x.F x.v))

theorem continuous_baseField_embedding : Continuous Q.e.f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s : Q.y.K => ‖s - t‖) (𝓝 t) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
  have h2 := h1.pow 2
  rw [zero_pow two_ne_zero] at h2
  refine h2.congr fun s => ?_
  rw [← map_sub, ArtinGaloisProofs.InertUnramifiedVector.norm_e Q]

section
variable {n r j L : ℕ}

theorem continuous_sectionLowerRowEntry (b' b : Fin n) : Continuous fun yk : TYk n r (j - 1) → Q.x.K => SectionLowerRowEntry Q yk b' b := by
  simp only [SectionLowerRowEntry]
  split_ifs <;> first | exact continuous_const | exact continuous_apply _

theorem continuous_Rm : Continuous fun yk : TYk n r (j - 1) → Q.x.K => LowerBlockRealPart Q (j := j) yk := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [LowerBlockRealPart, of_apply]
  split_ifs
  · exact (ArtinGaloisProofs.a5y_fold.continuous_pR Q).comp (continuous_sectionLowerRowEntry Q a b)
  all_goals exact continuous_const

theorem continuous_bet : Continuous fun yk : TYk n r (j - 1) → Q.x.K => deltaRowRealPart Q (j := j) yk := by
  refine continuous_pi fun b => ?_
  simp only [deltaRowRealPart]
  split_ifs
  · exact (ArtinGaloisProofs.a5y_fold.continuous_pR Q).comp (continuous_const.mul (continuous_sectionLowerRowEntry Q _ b))
  · exact continuous_const

theorem continuous_wv₂ : Continuous fun yk : TYk n r (j - 1) → Q.x.K => wv Q (j := j) yk :=
  (continuous_bet Q).matrix_vecMul (continuous_Rm Q).matrix_adjugate

theorem continuous_cX (cc : Fin L → Q.y.K) : Continuous fun X : Fin (j - 1 - r) × Fin r → Q.y.K => cX Q X cc := by
  refine continuous_pi fun a => ?_
  simp only [cX]
  refine continuous_finset_sum _ fun t _ => ?_
  split_ifs
  · exact (continuous_apply _).mul continuous_const
  · exact continuous_const

theorem continuous_Nm₂ (cc : Fin L → Q.y.K) :
    Continuous fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => IwasawaCorrectionMatrix Q p.1 cc p.2 := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [IwasawaCorrectionMatrix, of_apply]
  split_ifs
  · exact (continuous_baseField_embedding Q).comp ((((continuous_apply _).comp ((continuous_cX Q cc).comp continuous_fst)).neg).mul
      ((continuous_apply _).comp ((continuous_wv₂ Q).comp continuous_snd)))
  · exact continuous_const

theorem cont_Low : Continuous fun X : Fin (j - 1 - r) × Fin r → Q.y.K => Low Q n r (j - 1) X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Low, of_apply]
  split_ifs
  · exact continuous_const.mul ((continuous_baseField_embedding Q).comp (continuous_apply _))
  · exact continuous_const

theorem continuous_sectionSubLowerPart (yd : TYd n r (j - 1) → Q.y.K) :
    Continuous fun yk : TYk n r (j - 1) → Q.x.K => SectionSubLowerPart Q (0 : Fin (j - 1 - r) × Fin r → Q.y.K) yd yk := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [SectionSubLowerPart, QL.uJ, Low, of_apply, Matrix.sub_apply]
  split_ifs <;> first | exact continuous_const | exact continuous_apply _ |
    exact (continuous_apply _).sub continuous_const | exact continuous_const.sub continuous_const

theorem continuous_correctedSectionMatrix (yd : TYd n r (j - 1) → Q.y.K) (cc : Fin L → Q.y.K) :
    Continuous fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => CorrectedSectionMatrix Q p.1 yd p.2 cc := by
  have e : (fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => CorrectedSectionMatrix Q p.1 yd p.2 cc) =
      fun p => (1 - IwasawaCorrectionMatrix Q p.1 cc p.2) * (1 - Low Q n r (j - 1) p.1 * PartialColumnMatrix Q n j L cc) * SectionSubLowerPart Q 0 yd p.2 := by
    funext p
    simp only [CorrectedSectionMatrix, Yf_independent_of_first_arg Q 0 p.1 yd p.2]
  rw [e]
  exact ((continuous_const.sub (continuous_Nm₂ Q cc)).matrix_mul
    (continuous_const.sub (((cont_Low Q).comp continuous_fst).matrix_mul continuous_const))).matrix_mul
    ((continuous_sectionSubLowerPart Q yd).comp continuous_snd)

theorem cont_fd (cc : Fin L → Q.y.K) :
    Continuous fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => iwasawaCorrectedCoordinates Q p.1 0 p.2 cc := by
  refine continuous_pi fun q => ?_
  simp only [iwasawaCorrectedCoordinates]
  exact (ArtinGaloisProofs.a5y_fold.continuous_pI Q).comp ((continuous_correctedSectionMatrix Q 0 cc).matrix_elem _ _)

theorem cont_fz (cc : Fin L → Q.y.K) :
    Continuous fun yk : TYk n r (j - 1) → Q.x.K => zh Q (0 : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) yk cc := by
  refine continuous_pi fun q => ?_
  simp only [zh]
  split_ifs <;> first | exact continuous_const | exact continuous_const.mul (continuous_sectionLowerRowEntry Q _ _) |
    exact continuous_const.add (continuous_const.mul (continuous_sectionLowerRowEntry Q _ _))

theorem continuous_shearedLowerCoordinates (cc : Fin L → Q.y.K) :
    Continuous fun p : (Fin (j - 1 - r) × Fin r → Q.y.K) × (TYk n r (j - 1) → Q.x.K) => ShearedLowerCoordinates Q p.1 cc p.2 := by
  refine continuous_pi fun q => ?_
  simp only [ShearedLowerCoordinates]
  split_ifs
  · exact ((continuous_apply q).comp continuous_fst).add
      (((continuous_apply _).comp ((continuous_cX Q cc).comp continuous_fst)).neg.mul
        ((continuous_apply _).comp ((continuous_wv₂ Q).comp continuous_snd)))
  · exact ((continuous_apply q).comp continuous_fst).congr fun p => by simp

end
end ArtinGaloisProofs.LeftColumnCoordinates

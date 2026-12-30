import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Complex Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.i1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.IdeleNormCharacters₂

variable {F : Type} [Field F] [NumberField F]

def chF (t : ℝ) : RamanujanSelberg.Form F := ⟨1, Nat.one_pos, ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t), ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (isHeckeCharacter_chi t)⟩

theorem normCharacterForm_rank (t : ℝ) : (chF (F := F) t).n = 1 := rfl

theorem normCharacterForm_spherical (t : ℝ) : Sph (chF (F := F) t).φ := ArtinGaloisProofs.HeckeCharacterOfForm.spherical_formOfCharacter (isHeckeCharacter_chi t)

theorem normCharacterForm_satake (t : ℝ) (v : RamanujanSelberg.Pl F) : RamanujanSelberg.Sat v (chF (F := F) t).φ {((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)} := by
  show RamanujanSelberg.Sat v (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) _
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) (g * RamanujanSelberg.finitePlaceEmbedding v k) = ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g := by
    rintro _ ⟨k, rfl⟩ g
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 k, ArtinGaloisProofs.HeckeCharacterOfForm.map_diagonalUnit, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
    conv_lhs => arg 2; rw [ArtinGaloisProofs.HeckeCharacterOfForm.toG, ← ArtinGaloisProofs.HeckeCharacterOfForm.uF]; erw [chi_local_unit_eq_norm_cpow, norm_unit]
    simp
  refine ⟨rfl, hK, fun ϖ hϖ i hi x => ?_⟩
  interval_cases i
  · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => by rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]; simp) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆ _) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
    have e' : ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)) = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
      show ((chi t (ArtinGaloisProofs.HeckeCharacterOfForm.uF v ϖ) : Circle) : ℂ) = _
      rw [chi_local_unit_eq_norm_cpow, norm_unif v ϖ hϖ, cpow_inv_q]
    rw [e']
    simp [Multiset.esymm, Multiset.powersetCard_one]
    ring

theorem no_real {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℝ) : False := by
  let f : ℂ ≃+* ℝ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.trans e
  have h := congrArg f I_mul_I
  rw [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg (f I)]

theorem iso_e {τ : F →+* ℂ} (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (hc : Continuous e)
    (he : ∀ x : F, e (algebraMap F _ x) = τ x) (c : (InfinitePlace.mk τ).Completion) : ‖e c‖ = ‖c‖ := by
  refine InfinitePlace.Completion.induction_on (v := InfinitePlace.mk τ) (p := fun c => ‖e c‖ = ‖c‖) c
    (isClosed_eq (continuous_norm.comp hc) continuous_norm) fun x => ?_
  show ‖e (x : (InfinitePlace.mk τ).Completion)‖ = _
  rw [InfinitePlace.Completion.norm_coe, InfinitePlace.apply]
  have h1 := he (WithAbs.equiv _ x)
  rw [InfinitePlace.Completion.algebraMap_apply] at h1
  rw [← h1]
  rfl

theorem det_gl_one_eq_entry (h : GL (Fin 1) ℂ) : (GeneralLinearGroup.det h : ℂ) = (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_unique]; rfl

theorem nA_det_jInf_eq_norm_sq {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (h : GL (Fin 1) ℂ) :
    nA (GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding w e h : RamanujanSelberg.G F 1)) = ‖(h : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 := by
  set z := GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding w e h : RamanujanSelberg.G F 1) with hzdef
  have hz : (z : RamanujanSelberg.Ad F) = ((1 + Pi.single w (e.symm ((GeneralLinearGroup.det h : ℂ) - 1)) : (w' : InfinitePlace F) → w'.Completion),
      (1 : FiniteAdeleRing (𝓞 F) F) + 0) := by
    simp only [z, RamanujanSelberg.infinitePlaceEmbedding, ArtinGaloisProofs.e_tw.det_emb]
    rfl
  have hf : fin z = 1 := Units.ext (by
    show (z : RamanujanSelberg.Ad F).2 = 1
    rw [hz]; exact add_zero _)
  unfold nA
  rw [hf, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one, Finset.prod_eq_single w]
  · show ‖(z : RamanujanSelberg.Ad F).1 w‖ ^ w.mult = _
    rw [hz]
    simp only [Prod.fst_add, Prod.fst_one, Pi.add_apply, Pi.one_apply, Pi.single_eq_same, map_sub, map_one,
      add_sub_cancel, hiso, det_gl_one_eq_entry]
    have hm : w.mult = 2 := by unfold InfinitePlace.mult; rw [if_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]
    rw [hm]
  · intro w' _ hw'
    show ‖(z : RamanujanSelberg.Ad F).1 w'‖ ^ w'.mult = 1
    rw [hz]
    simp [Pi.single_eq_of_ne hw']
  · simp

theorem toG_jInf (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (g : RamanujanSelberg.G F 1) (h : GL (Fin 1) ℂ) :
    ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) (g * RamanujanSelberg.infinitePlaceEmbedding w e h) = ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g *
      cexp (((-t * Real.log (‖(h : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2) : ℝ) : ℂ) * I) := by
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
  congr 1
  show ((Circle.exp (-t * Real.log (nA (GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding w e h : RamanujanSelberg.G F 1)))) : Circle) : ℂ) = _
  rw [Circle.coe_exp, nA_det_jInf_eq_norm_sq hw e hiso h]

theorem exp_entry (s : ℂ) (c : ℂ) :
    ((Matrix.isUnit_exp (s • Matrix.single (0 : Fin 1) (0 : Fin 1) c)).unit : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      cexp (s * c) := by
  have e1 : s • Matrix.single (0 : Fin 1) (0 : Fin 1) c = Matrix.diagonal (fun _ => s * c) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.single]
  rw [IsUnit.unit_spec, e1, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Complex.exp_eq_exp_ℂ, Pi.exp_def]

theorem hasDerivAt_mul_cexp_zero (a b : ℂ) : HasDerivAt (fun s : ℝ => b * cexp ((s : ℂ) * a)) (b * a) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const a).cexp).const_mul b
  simpa using this

theorem lie_re (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (g : RamanujanSelberg.G F 1) :
    RamanujanSelberg.lie (RamanujanSelberg.infinitePlaceEmbedding w e : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (Matrix.single 0 0 1) (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) g =
      ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g * (-2 * t * I) := by
  unfold RamanujanSelberg.lie
  refine HasDerivAt.deriv ((hasDerivAt_mul_cexp_zero _ _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  dsimp only
  rw [toG_jInf t hw e hiso, exp_entry]
  simp only [Complex.coe_algebraMap, mul_one, Complex.norm_exp_ofReal]
  rw [Real.log_pow, Real.log_exp]
  push_cast
  ring_nf

theorem lie_im (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (g : RamanujanSelberg.G F 1) :
    RamanujanSelberg.lie (RamanujanSelberg.infinitePlaceEmbedding w e : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (Matrix.single 0 0 RCLike.I) (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) g = 0 := by
  unfold RamanujanSelberg.lie
  refine HasDerivAt.deriv ((hasDerivAt_const (0 : ℝ) (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_))
  dsimp only
  rw [toG_jInf t hw e hiso, exp_entry]
  simp

theorem derivative_toG_chi_eq (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (g : RamanujanSelberg.G F 1) :
    RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w e : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) 0 0 (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) g =
      -((t : ℂ) * I) * ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [lie_re t hw e hiso, lie_im t hw e hiso, Complex.finrank_real_complex]
  push_cast
  ring

theorem cap_val (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) (u : ℂ) (g : RamanujanSelberg.G F 1) :
    RamanujanSelberg.capelli (RamanujanSelberg.infinitePlaceEmbedding w e : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) u (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) g =
      (u + -((t : ℂ) * I)) * ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g := by
  unfold RamanujanSelberg.capelli
  simp
  rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, List.foldr_cons, List.foldr_nil]
  rw [derivative_toG_chi_eq t hw e hiso]
  ring

theorem smooth_val (t : ℝ) {w : InfinitePlace F} (hw : w.IsComplex) (e : w.Completion ≃+* ℂ)
    (hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖) :
    RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) := by
  intro g
  refine ⟨fun x => ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g * cexp (((-t * Real.log (‖x 0 0‖ ^ 2) : ℝ) : ℂ) * I), ?_,
    fun h => toG_jInf t hw e hiso g h⟩
  have h1 : ContDiff ℝ ∞ (fun x : Fin 1 → Fin 1 → ℂ => ‖x 0 0‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp (contDiff_apply ℝ (Fin 1 → ℂ) (0 : Fin 1)))
  have h2 : ContDiffOn ℝ ∞ (fun x : Fin 1 → Fin 1 → ℂ => Real.log (‖x 0 0‖ ^ 2))
      {x | (Matrix.of x).det ≠ 0} :=
    h1.contDiffOn.log fun x hx => by
      have : x 0 0 ≠ 0 := by simpa [Matrix.det_unique] using hx
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 this)
  have h3 := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const (c := -t).mul h2)
  exact contDiffOn_const.mul ((h3.mul contDiffOn_const).cexp)

theorem normCharacterForm_infinity_type (t : ℝ) (τ : F →+* ℂ) (hw : (InfinitePlace.mk τ).IsComplex) :
    RamanujanSelberg.HasInfinitesimalCharacter τ (chF (F := F) t).φ {-((t : ℂ) * I)} := by
  refine ⟨fun e => (no_real hw e).elim, fun e hc he => ?_⟩
  have hiso : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖ := fun y => by rw [← iso_e e hc he (e.symm y), e.apply_symm_apply]
  refine ⟨rfl, smooth_val t hw e hiso, fun u g => ?_⟩
  refine (cap_val t hw e hiso u g).trans ?_
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  rfl

end ArtinGaloisProofs.i1

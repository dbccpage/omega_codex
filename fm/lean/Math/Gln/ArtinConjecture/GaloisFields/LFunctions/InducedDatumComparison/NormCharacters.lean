import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedDatumPositivePairing
open ArtinGalois.Aut ArtinGalois.Pair

variable {F : Type} [Field F] [NumberField F]

def nc (t : ℝ) : (RamanujanSelberg.Ad F)ˣ →* Circle where
  toFun d := Circle.exp (-t * Real.log (AutomorphicRepresentationsGL.abI (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ d)))
  map_one' := by simp [AutomorphicRepresentationsGL.ideleNorm_one₂]
  map_mul' x y := by
    rw [map_mul ArtinGaloisProofs.HeckeCharacterExtension₂.Φ, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne', mul_add, Circle.exp_add]

theorem hk_norm_character (t : ℝ) : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (nc (F := F) t) := by
  refine ⟨?_, fun y => ?_⟩
  · show Continuous fun d => Circle.exp (-t * Real.log (AutomorphicRepresentationsGL.abI (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ d)))
    exact Circle.exp.continuous.comp (continuous_const.mul
      ((AutomorphicRepresentationsGL.continuous_ideleNorm₃.comp ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.toHomeomorph.continuous).log fun d => (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'))
  · show Circle.exp (-t * Real.log (AutomorphicRepresentationsGL.abI (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ _))) = 1
    erw [ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]
    simp

theorem ideleNorm_det_finiteEmbedding (v : RamanujanSelberg.Pl F) (g : GL (Fin 1) (v.adicCompletion F)) :
    AutomorphicRepresentationsGL.abI (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g))) = ‖(GeneralLinearGroup.det g).val‖ := by
  set d := GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)
  have hd : (d : RamanujanSelberg.Ad F) = ((1 : InfiniteAdeleRing F) + 0,
      1 + RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v ((GeneralLinearGroup.det g).val - 1)) := by
    simp only [d, RamanujanSelberg.finitePlaceEmbedding, ArtinGaloisProofs.e_tw.det_emb]
    rfl
  have h1 : (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 d).1 = 1 := Units.ext (by show (d : RamanujanSelberg.Ad F).1 = 1; rw [hd]; exact add_zero _)
  show AutomorphicRepresentationsGL.abI (ArtinGaloisProofs.HeckeCharacterExtension₂.e3 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 d).1, (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 d).2) = _
  rw [h1, map_one, AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, Units.val_one, abs_one, norm_one, one_pow,
    Finset.prod_const_one, one_mul, AutomorphicRepresentationsGL.abF]
  rw [finprod_eq_single _ v]
  · show ‖(d : RamanujanSelberg.Ad F).2 v‖ = _
    rw [hd]
    show ‖(1 : v.adicCompletion F) + RestrictedProduct.single _ v _ v‖ = _
    rw [RestrictedProduct.single_eq_same, add_sub_cancel]
  · intro w hw
    show ‖(d : RamanujanSelberg.Ad F).2 w‖ = 1
    rw [hd]
    show ‖(1 : w.adicCompletion F) + RestrictedProduct.single _ v _ w‖ = _
    rw [RestrictedProduct.single_eq_of_ne _ _ hw, add_zero, norm_one]

theorem at_holds : ExistsUnramifiedTwistCharacter F := by
  intro t
  refine ⟨⟨1, one_pos, ArtinGaloisProofs.HeckeCharacterOfForm.toG (nc t), ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (hk_norm_character t)⟩, rfl, fun v => ?_⟩
  have hval : ∀ g, (nc t (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)) : ℂ) =
      cexp ((-t * Real.log ‖(GeneralLinearGroup.det (g : GL (Fin 1) (v.adicCompletion F))).val‖ : ℝ) * I) := fun g => by
    show (Circle.exp _ : ℂ) = _
    rw [Circle.coe_exp, ideleNorm_det_finiteEmbedding]
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, ArtinGaloisProofs.HeckeCharacterOfForm.toG (nc t) (g * RamanujanSelberg.finitePlaceEmbedding v k) = ArtinGaloisProofs.HeckeCharacterOfForm.toG (nc t) g := by
    rintro _ ⟨k, rfl⟩ g
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
    conv_lhs => arg 2; rw [ArtinGaloisProofs.HeckeCharacterOfForm.toG, hval]
    have hle : ∀ u : (v.adicCompletionIntegers F)ˣ, ‖((u : v.adicCompletionIntegers F) : v.adicCompletion F)‖ ≤ 1 :=
      fun u => Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 u.1.2)
    set u := GeneralLinearGroup.det k
    have he : (GeneralLinearGroup.det (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)).val =
        ((u : v.adicCompletionIntegers F) : v.adicCompletion F) := by
      rw [GeneralLinearGroup.map_det]; rfl
    have hmul : ‖((u : v.adicCompletionIntegers F) : v.adicCompletion F)‖ *
        ‖((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).1‖ = 1 := by
      rw [← norm_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, norm_one]
    have h1 : ‖((u : v.adicCompletionIntegers F) : v.adicCompletion F)‖ = 1 := by
      nlinarith [hle u, hle u⁻¹, norm_nonneg ((u : v.adicCompletionIntegers F) : v.adicCompletion F),
        norm_nonneg ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).1]
    rw [he, h1]; simp
  refine ⟨rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  rw [ArtinGaloisProofs.e_tw.hecke_one hK, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
  conv_lhs => arg 2; rw [ArtinGaloisProofs.HeckeCharacterOfForm.toG, hval]
  interval_cases i
  · have hd : RamanujanSelberg.blockScalarDiagonal (n := 1) 0 ϖ = 1 := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
    simp [hd, Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [ArtinGaloisProofs.e_tw.det_diagonal_embedding, SymplecticTransfer.norm_of_val v hϖ]
    have hq : (0 : ℝ) < RamanujanSelberg.q v := one_pos.trans (one_lt_residueCardinality v)
    rw [show SymplecticTransfer.qv v ^ (-1 : ℤ) = (RamanujanSelberg.q v)⁻¹ from zpow_neg_one _, Real.log_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq.ne'), ← Complex.ofReal_log hq.le]
    simp [Multiset.esymm, Multiset.powersetCard_one]
    ring_nf

end ArtinGaloisProofs.InducedDatumPositivePairing

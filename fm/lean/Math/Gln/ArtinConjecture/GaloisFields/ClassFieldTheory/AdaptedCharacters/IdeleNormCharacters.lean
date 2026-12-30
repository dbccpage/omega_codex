import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.NormPowerCharacters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdeleNormCharacters₂

variable {F : Type} [Field F] [NumberField F]

def fin : (RamanujanSelberg.Ad F)ˣ →* (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ :=
  Units.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom

def nA (z : (RamanujanSelberg.Ad F)ˣ) : ℝ := (∏ w : InfinitePlace F, ‖z.val.1 w‖ ^ w.mult) * AutomorphicRepresentationsGL.abF (fin z)

theorem idele_infinite_component_ne_zero (z : (RamanujanSelberg.Ad F)ˣ) (w : InfinitePlace F) : z.val.1 w ≠ 0 := by
  refine left_ne_zero_of_mul_eq_one (b := (z⁻¹).val.1 w) ?_
  have : (z.val * (z⁻¹).val).1 w = 1 := by rw [z.mul_inv]; rfl
  exact this

theorem ideleNorm_pos₄ (z : (RamanujanSelberg.Ad F)ˣ) : 0 < nA z :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (idele_infinite_component_ne_zero z w)) _) (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _)

theorem ideleNorm_one₄ : nA (1 : (RamanujanSelberg.Ad F)ˣ) = 1 := by
  rw [nA, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
  refine Finset.prod_eq_one fun w _ => ?_
  show ‖(1 : w.Completion)‖ ^ w.mult = 1
  rw [norm_one, one_pow]

theorem ideleNorm_mul₅ (a b : (RamanujanSelberg.Ad F)ˣ) : nA (a * b) = nA a * nA b := by
  rw [nA, nA, nA, map_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_mul, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun w _ => ?_)
  show ‖a.val.1 w * b.val.1 w‖ ^ w.mult = _
  rw [norm_mul, mul_pow]

theorem continuous_ideleNorm₅ : Continuous (nA (F := F)) :=
  (continuous_finsetProd _ fun w _ =>
    ((((continuous_apply w).comp (continuous_fst : Continuous (Prod.fst : RamanujanSelberg.Ad F → InfiniteAdeleRing F))).comp
      (Units.continuous_val : Continuous (Units.val : (RamanujanSelberg.Ad F)ˣ → RamanujanSelberg.Ad F))).norm).pow _).mul
    (AutomorphicRepresentationsGL.isLocallyConstant_finiteIdeleNorm.continuous.comp
      (Continuous.units_map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom
        continuous_snd))

theorem ideleNorm_algebraMap_eq_one (a : Fˣ) : nA (Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom a) = 1 := by
  rw [← prod_abs_eq_one a.ne_zero, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) rfl
  refine congrArg (· ^ w.mult) ?_
  exact InfinitePlace.Completion.norm_coe w _

def chi (t : ℝ) : (RamanujanSelberg.Ad F)ˣ →* Circle :=
  MonoidHom.mk' (fun z => Circle.exp (-t * Real.log (nA z))) fun a b => by
    rw [ideleNorm_mul₅, Real.log_mul (ideleNorm_pos₄ a).ne' (ideleNorm_pos₄ b).ne', mul_add, Circle.exp_add]

theorem isHeckeCharacter_chi (t : ℝ) : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (chi (F := F) t) :=
  ⟨(map_continuous Circle.exp).comp (continuous_const.mul (continuous_ideleNorm₅.log fun z => (ideleNorm_pos₄ z).ne')), fun y => by
    show Circle.exp (-t * Real.log (nA _)) = 1
    rw [ideleNorm_algebraMap_eq_one, Real.log_one, mul_zero, Circle.exp_zero]⟩

theorem chi_val (t : ℝ) (z : (RamanujanSelberg.Ad F)ˣ) : (chi t z : ℂ) = (nA z : ℂ) ^ (-((t : ℂ) * I)) := by
  rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (ideleNorm_pos₄ z).ne'), ← Complex.ofReal_log (ideleNorm_pos₄ z).le]
  show (Circle.exp (-t * Real.log (nA z)) : ℂ) = _
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem nA_uF_eq_norm (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : nA (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x) = ‖(x : v.adicCompletion F)‖ := by
  have h1 : (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : RamanujanSelberg.Ad F).1 = 1 := by
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
    exact add_zero _
  rw [nA, AutomorphicRepresentationsGL.abF, h1, finprod_eq_single _ v]
  · rw [Finset.prod_eq_one fun w _ => by
      show ‖(1 : w.Completion)‖ ^ w.mult = 1
      rw [norm_one, one_pow], one_mul]
    show ‖(ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : RamanujanSelberg.Ad F).2 v‖ = _
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
    show ‖1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v _ v‖ = _
    rw [RestrictedProduct.single_eq_same]
    simp
  · intro w h
    show ‖(ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : RamanujanSelberg.Ad F).2 w‖ = 1
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
    show ‖1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v _ w‖ = 1
    rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
    exact norm_one

theorem chi_local_unit_eq_norm_cpow (t : ℝ) (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    (chi t (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x) : ℂ) = (‖(x : v.adicCompletion F)‖ : ℂ) ^ (-((t : ℂ) * I)) := by
  rw [chi_val, nA_uF_eq_norm]

theorem norm_unif (v : RamanujanSelberg.Pl F) (ϖ : (v.adicCompletion F)ˣ) (h : RamanujanSelberg.Unif v ϖ) :
    ‖(ϖ : v.adicCompletion F)‖ = ((RamanujanSelberg.q v : ℝ))⁻¹ := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  erw [WithZero.unzero_coe]
  simp [RamanujanSelberg.q]

theorem norm_unit (v : RamanujanSelberg.Pl F) (u : (v.adicCompletionIntegers F)ˣ) :
    ‖((u : v.adicCompletionIntegers F) : v.adicCompletion F)‖ = 1 := by
  have a : ∀ y : v.adicCompletionIntegers F, ‖(y : v.adicCompletion F)‖ ≤ 1 := fun y =>
    Valued.toNormedField.norm_le_one_iff.2 y.2
  have h : ‖((u : v.adicCompletionIntegers F) : v.adicCompletion F)‖ *
      ‖(((u⁻¹ : _ˣ) : v.adicCompletionIntegers F) : v.adicCompletion F)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, u.mul_inv]; simp
  nlinarith [a u, a (u⁻¹ : _ˣ), norm_nonneg ((u : v.adicCompletionIntegers F) : v.adicCompletion F)]

theorem cpow_inv_q (v : RamanujanSelberg.Pl F) (t : ℝ) :
    (((RamanujanSelberg.q v : ℝ)⁻¹ : ℝ) : ℂ) ^ (-((t : ℂ) * I)) = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (by unfold RamanujanSelberg.q; positivity)]; exact Real.pi_ne_zero.symm), cpow_neg, inv_inv]

end ArtinGaloisProofs.IdeleNormCharacters₂

open ArtinGaloisProofs.IdeleNormCharacters₂ in
theorem ArtinGalois.IdeleNormCharacters.absT_holds : ArtinGalois.IdeleNormCharacters.NormPowerCharacterExists := by
  intro F _ _ t
  refine ⟨⟨1, Nat.one_pos, ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t), ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (isHeckeCharacter_chi t)⟩, rfl,
    ArtinGaloisProofs.HeckeCharacterOfForm.spherical_formOfCharacter (isHeckeCharacter_chi t), fun v => ⟨?_, fun y => ?_⟩⟩
  · show RamanujanSelberg.Sat v (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t)) _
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
  · show ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) / ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) 1 = _
    rw [show ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi (F := F) t) 1 = 1 by simp [ArtinGaloisProofs.HeckeCharacterOfForm.toG], div_one]
    exact chi_local_unit_eq_norm_cpow t v y

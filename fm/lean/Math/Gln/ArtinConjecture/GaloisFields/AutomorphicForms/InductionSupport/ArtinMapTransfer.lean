import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
open NumberField Matrix DworkFamily.St
open BaseChangeAndInduction (Chr ch ov)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem norm_g₂ {K L : Type} [Field K] [Field L] (f : K →+* L) (a : K) :
    (letI := f.toAlgebra; Algebra.norm K (f a)) = a ^ (letI := f.toAlgebra; Module.finrank K L) := by
  letI := f.toAlgebra
  exact Algebra.norm_algebraMap a

theorem norm_embedding_eq_pow_deg {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (a : x.K) : e.nm (e.f a) = a ^ e.deg := by
  unfold LocalCorrespondence.Ext.nm LocalCorrespondence.Ext.deg
  exact @norm_g₂ x.K y.K _ _ e.f a

variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl k'}

theorem norm_valuation_localExtension (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) (b : (WeilDeligneTheory.ptV k' w).Kˣ) :
    (LocalCoefficients.BaseChangeRankOne.nmP (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.ptV k' w) h b).val = e.nm b.val := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hf : WeilDeligneTheory.F.Ex (algebraMap k k') (v := v) (w := w) e.f := ⟨e.cont, he⟩
  show AutomorphicRepresentationsGL.nmL v w b.val = _
  rw [AutomorphicRepresentationsGL.localNorm_eq hf]; rfl

theorem norm_embedding_localExtension (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over)
    (χ : Chr (WeilDeligneTheory.ptV k v)) (z : (LocalCorrespondence.lf v).Kˣ) :
    BaseChangeAndInduction.cN h w χ (Units.map (e.f : (LocalCorrespondence.lf v).K →* (LocalCorrespondence.lf w).K) z) = χ z ^ e.deg := by
  rw [← map_pow]
  refine congrArg χ (Units.ext ?_)
  rw [norm_valuation_localExtension e he, Units.val_pow_eq_pow_val]
  exact norm_embedding_eq_pow_deg e z.val

theorem deg_pos (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) :
    0 < e.deg := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hf : WeilDeligneTheory.F.Ex (algebraMap k k') (v := v) (w := w) e.f := ⟨e.cont, he⟩
  letI := e.f.toAlgebra
  have := hf.fin
  exact Module.finrank_pos

theorem comp_norm_iff_artin {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) (μ : Chr (WeilDeligneTheory.ptV k v))
    (η : Chr (WeilDeligneTheory.ptV k' w)) :
    (∀ w' u, e.Im w' u → (η (a _ w') : ℂ) = μ (a (LocalCorrespondence.lf v) u)) ↔ η = BaseChangeAndInduction.cN h w μ := by
  have key : ∀ w' u, e.Im w' u → LocalCoefficients.BaseChangeRankOne.nmP (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.ptV k' w) h (a _ w') = a (LocalCorrespondence.lf v) u := fun w' u hu => by
    refine Units.ext ?_
    rw [norm_valuation_localExtension e he]
    exact ((llc.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 w' u hu |>.symm
  constructor
  · intro H
    ext b
    obtain ⟨w', rfl⟩ := (hL.1 (LocalCorrespondence.lf w)).1 b
    obtain ⟨u, hu, -⟩ := llc.2.1.2.1 _ _ e w'
    rw [H w' u hu, ← key w' u hu]; rfl
  · rintro rfl w' u hu
    rw [← key w' u hu]; rfl

theorem nrm_ne {v : RamanujanSelberg.Pl k} : ∃ g : (LocalCorrespondence.lf v).W, ‖LocalCorrespondence.LF.nrm 1 g‖ ≠ 1 := by
  obtain ⟨g, hg⟩ := (llc.2.1.1 (LocalCorrespondence.lf v)).2.2
  refine ⟨g, fun h1 => ?_⟩
  have hq : (1 : ℝ) < (LocalCorrespondence.lf v).q := SymplecticTransfer.one_lt_residueCard₇ v
  rw [LocalCorrespondence.LF.nrm, hg, mul_one, Complex.cpow_intCast, norm_zpow, Complex.norm_natCast, _root_.zpow_neg_one, inv_eq_one] at h1
  exact hq.ne' h1

end ArtinGaloisProofs.l3b

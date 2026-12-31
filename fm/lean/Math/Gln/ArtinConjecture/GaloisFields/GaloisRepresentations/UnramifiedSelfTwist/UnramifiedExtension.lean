import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.UnramifiedIndex
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.LocalRestrictionInduction
set_option autoImplicit false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

theorem unif_iff {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (a : v.adicCompletion F) :
    Valued.v a = WithZero.exp (-1 : ℤ) ↔ ‖a‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-1 : ℤ) := by
  have key : ∀ b : v.adicCompletion F, Valued.v b = WithZero.exp (-1 : ℤ) →
      ‖b‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-1 : ℤ) := fun b h => by
    rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    erw [WithZero.unzero_coe]
    simp
  refine ⟨key a, fun h => ?_⟩
  have one : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer F v
  set b : v.adicCompletion F := (π : v.adicCompletion F)
  have hb : Valued.v b = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [hπ]
  have e := (key b hb).trans h.symm
  rw [FinitePlace.norm_def, FinitePlace.norm_def] at e
  have e2 := (WithZeroMulInt.toNNReal_strictMono one).injective (NNReal.coe_injective e)
  rw [← e2, hb]

theorem unr_ext (x : LocalCorrespondence.LF) (n : ℕ) (hn : 0 < n) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) :
    ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y), j.deg = n ∧ y.q = x.q ^ n ∧
      ∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ' := by
  have Wl := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  let M : LocalCorrespondence.LocalFieldModel x := (LocalCorrespondence.Fin0.modelNonempty_holds x).some
  obtain ⟨z, le, hq, zx, mem, hd⟩ := unr_pt M.pt n hn
  obtain ⟨e, hpre⟩ := LocalCorrespondence.Fin0.up x M.pt M.c M.ι z M.pre le
  let M' : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf z.v) := hpre.toModel₂ LocalCorrespondence.Fin0.dw3
  have ov : LocalCorrespondence.ModelLiesOver e M M' 1 := ⟨le.1, one_mem _, fun a => rfl⟩
  obtain ⟨-, hdeg, -⟩ := WeilDeligneDictionary.Fin1.ovFact x (LocalCorrespondence.lf z.v) e M M' 1 ov
  have hdeg' : e.deg = n := by
    rw [hdeg]
    show z.W.relIndex (WeilDeligneTheory.WW M.pt.k z.P) = n
    rw [← le.2]
    exact relIdx M.pt z mem
  have hexc := (LocalCorrespondence.Fin0.exc WeilDeligneDictionary.Fin1.ovFact x (LocalCorrespondence.lf z.v) e M M' le (fun a => rfl)).1
  obtain ⟨f, hf, -⟩ := R.ext M.pt z le
  have hcomp : ∀ a, e.f (M.c a) = f a := fun a => hexc f hf a
  have hfin : (letI := f.toAlgebra; Module.finrank M.pt.K z.K) = n := by
    rw [← hdeg']
    unfold LocalCorrespondence.Ext.deg
    let _ := f.toAlgebra
    let _ := e.f.toAlgebra
    exact Algebra.finrank_eq_of_equiv_equiv M.c (RingEquiv.refl z.K) (RingHom.ext fun a => hcomp a)
  refine ⟨LocalCorrespondence.lf z.v, e, hdeg', ?_, ?_⟩
  · show Ideal.absNorm z.v.asIdeal = x.q ^ n
    rw [← (Wl.phi z).2.2.2, hq, M.q]
  · have hu : e.f ϖ ≠ 0 := (map_ne_zero e.f).2 ϖ.ne_zero
    refine ⟨Units.mk0 _ hu, rfl, ?_⟩
    show Valued.v (e.f ϖ) = WithZero.exp (-1 : ℤ)
    have h1 : e.f ϖ = f (M.c.symm ϖ) := by rw [← hcomp, M.c.apply_symm_apply]
    rw [h1, val_ext hn le zx hd hf hfin]
    rw [unif_iff]
    have h2 : ‖M.c.symm (ϖ : x.K)‖ = ‖(ϖ : x.K)‖ := by rw [← M.tp.nrm, M.c.apply_symm_apply]
    rw [h2, (unif_iff x.v _).1 hϖ]
    show ((x.q : ℕ) : ℝ) ^ (-1 : ℤ) = _
    rw [← M.q, (Wl.phi M.pt).2.2.2]

end ArtinGaloisProofs.a5_e2d

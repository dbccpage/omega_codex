import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.FullInducedIsomorphism
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open ArtinGalois.PrincipalSeriesJacquet ArtinGalois.ParahoricJacquetModule

section
variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev one (χ : (v.adicCompletion F)ˣ →* ℂˣ) : Rp (GLv ι v) :=
  AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ.comp GeneralLinearGroup.det)

theorem one_reidx {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (χ : (v.adicCompletion F)ˣ →* ℂˣ) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.reidx e (one (ι := ι) χ)) (one (ι := ι') χ) :=
  ⟨LinearEquiv.refl ℂ ℂ, fun g (y : ℂ) => by
    show (χ (GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv (v.adicCompletion F) (v.adicCompletion F) e).toMulEquiv.toMonoidHom g)) : ℂ) * y =
      (χ (GeneralLinearGroup.det g) : ℂ) * y
    congr 3
    exact Units.ext (Matrix.det_reindexAlgEquiv (v.adicCompletion F) (v.adicCompletion F) e g.val)⟩
end

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {x : LocalCorrespondence.LF}

theorem chr_one (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (M : LocalCorrespondence.LocalFieldModel x) (U : LocalCorrespondence.WD x 1) (C : x.Kˣ →* ℂˣ) (hU : ChU a U C) :
    Continuous (C.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) ∧
      M.par U = AutomorphicRepresentationsGL.rec' M.pt (Fin 1) (one (ι := Fin 1) (C.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M))) := by
  obtain ⟨σ, hσ⟩ := hL.2.2.surj x 1 U
  obtain ⟨ω, hωc, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x 1 σ
  have heq : ω = C := by
    refine MonoidHom.ext fun z => ?_
    obtain ⟨w, rfl⟩ := (hL.1 x).1 z
    refine Units.ext ?_
    obtain ⟨X, -, hX⟩ := hσ
    have h := congrArg Matrix.det (hX w)
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm X.val.det] at h
    have h2 := mul_right_cancel₀ X.det_ne_zero h
    rw [hL.2.2.cc x 1 σ ω hω w, Matrix.det_fin_one, hU w] at h2
    exact h2.symm
  subst heq
  have hc : Continuous (ω.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) := hωc.comp (LocalCorrespondence.LocalLanglandsTwistDual.continuous_cu₂ M)
  refine ⟨hc, ?_⟩
  have g := LocalCorrespondence.LocalLanglandsTwistDual.good_p LocalCorrespondence.generic_induced_data_holds M σ
  obtain ⟨χ, -, hiso⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one g
  have hcc := LocalCorrespondence.LocalLanglandsTwistDual.cc_pull M ((LocalCorrespondence.generic_induced_data_holds.cc x 1 σ ω).1 hω)
  have hχ : χ = ω.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M) := by
    obtain ⟨e, he⟩ := hiso
    refine MonoidHom.ext fun z => Units.ext ?_
    have h := he (GeneralLinearGroup.scalar (Fin 1) z) (1 : ℂ)
    rw [hcc z] at h
    have hd : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z) = z :=
      Units.ext (by simp [GeneralLinearGroup.scalar])
    change e ((χ (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z)) : ℂ) • (1 : ℂ)) =
      ((ω.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) z : ℂ) • e (1 : ℂ) at h
    rw [hd] at h
    have h3 : (χ z : ℂ) • (1 : ℂ) = ((ω.comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) z : ℂ) • (1 : ℂ) :=
      e.injective (h.trans (e.map_smul _ _).symm)
    simpa using h3
  rw [← hχ, ← ((WeilDeligneDictionary.pIso x M 1).1 _ _).1 hσ, (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).2.2 1 σ]
  exact LocalCorrespondence.LocalLanglandsTwistDual.r_iso (AutomorphicRepresentationsGL.Lc.isRec (LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) M.pt) g (LocalCorrespondence.LocalLanglandsTwistDual.rep_iso_symm hiso)

theorem iso_ind (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (hg : σ.Generic) (hN : (r x n σ).N = 0)
    (C : Fin n → (x.Kˣ →* ℂˣ)) (U : Fin n → LocalCorrespondence.WD x 1) (hS : LocalCorrespondence.WD.IsSum U 0 (forgetMonodromy (r x n σ)))
    (hU : ∀ k, ChU a (U k) (C k)) (M : LocalCorrespondence.LocalFieldModel x) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct (AutomorphicRepresentationsGL.borel n) fun i => one ((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M))) (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) := by
  have hss : forgetMonodromy (r x n σ) = r x n σ := by
    revert hN
    generalize r x n σ = V
    intro hN
    cases V
    simp only at hN
    subst hN
    rfl
  rw [hss] at hS
  have H := LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (AutomorphicRepresentationsGL.Lc.isRec H M.pt)
  let π : ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, Rp (GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v) := fun i => one ((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M))
  have hπ : ∀ i, (π i).Good := fun i =>
    AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist AutomorphicRepresentationsGL.Lc.good_triv (chr_one hL M (U i) (C i) (hU i)).1
  have hpar : ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, M.par (U i) = AutomorphicRepresentationsGL.rec' M.pt _ (π i) := fun i => by
    obtain ⟨hc, he⟩ := chr_one hL M (U i) (C i) (hU i)
    rw [he]
    exact P.iso (Fin 1) ((AutomorphicRepresentationsGL.borel n).B i) (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) _ _
      (AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist AutomorphicRepresentationsGL.Lc.good_triv hc) (one_reidx _ _)
  have hsing : ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, ∃ p, AutomorphicRepresentationsGL.rec' M.pt _ (π i) = {p} := fun i => by
    have hne : Nonempty ((AutomorphicRepresentationsGL.borel n).B i) := ⟨⟨i, rfl⟩⟩
    obtain ⟨A, t, h⟩ := (P.sc _ (π i) hne (hπ i)).1 fun c ⟨b, hb⟩ =>
      absurd (Subtype.ext (b.2.trans c.2.symm)) (ne_of_gt hb)
    exact ⟨_, h⟩
  choose p hp using hsing
  have hS' : LocalCorrespondence.WD.IsSum U (fun i : Fin n => (((0 : ℝ)) : ℂ)) (r x n σ) := by
    rw [show (fun _ : Fin n => ((0 : ℝ) : ℂ)) = 0 from funext fun _ => Complex.ofReal_zero]
    exact hS
  have hsum : M.par (r x n σ) = ∑ i, ({p i} : WeilDeligneTheory.Par M.pt) := by
    rw [(WeilDeligneDictionary.Fin1.pSum x M (Fin n) (fun _ => 1) U (fun _ => (0 : ℝ)) n (r x n σ)).1 hS']
    exact Finset.sum_congr rfl fun i _ => by rw [SymmetricPowerDeduction.Loc.shift_zero, hpar i, hp i]
  rw [(LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).2.2 n σ] at hsum
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ex_psi M.pt LocalCoefficients.wlf
  have gσ := LocalCorrespondence.LocalLanglandsTwistDual.good_p LocalCorrespondence.generic_induced_data_holds M σ
  have hgen := (LocalCorrespondence.generic_induced_data_holds.genM x M n σ ψ G).1 hg
  have hu := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.GP_iff_unlinked LocalCoefficients.wlf P G).1 ((LocalHarmonicAnalysis.BernsteinZelevinskyTheory.generic_iff_isGenericParameter P gσ).1 (AutomorphicRepresentationsGL.Red.gen_iff.1 hgen))
  rw [hsum] at hu
  have hfn := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.prod_seg LocalCoefficients.wlf P G fun i => ⟨hπ i, hp i⟩).1.2 hu
  have gi : (AutomorphicRepresentationsGL.parabolicProduct (AutomorphicRepresentationsGL.borel n) π).Good := ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 hfn⟩
  refine P.inj (Fin n) _ _ gi gσ (Eq.trans ?_ hsum.symm)
  exact P.lang n (AutomorphicRepresentationsGL.borel n) π p _ (fun i => ⟨hπ i, hp i⟩)
    (fun i j _ => hu _ (by simp [Multiset.mem_sum]) _ (by simp [Multiset.mem_sum])) gi
    (AutomorphicComparison.quo_self (AutomorphicComparison.rightInvariant_parabolicInducedSpace (AutomorphicRepresentationsGL.borel n) π 0))

end ArtinGaloisProofs.FullInducedIsomorphism
end

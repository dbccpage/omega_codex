import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Subquotient
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesLanglandsParameter
open ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF}

def chi (c : x.Kˣ →* ℂˣ) (hc : Continuous c) : LocalCorrespondence.Irr x 1 :=
  LocalCorrespondence.GenericIrreducibleCharacters.mk (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (c.comp GeneralLinearGroup.det)) (by
    refine ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, (inferInstance : Nontrivial ℂ),
      fun W _ => eq_bot_or_eq_top (show Submodule ℂ ℂ from W)⟩
    filter_upwards [AutomorphicRepresentationsGL.Loc.char_open (c.comp GeneralLinearGroup.det) (hc.comp GeneralLinearGroup.continuous_det)] with g b
    show ((c.comp GeneralLinearGroup.det g : ℂˣ) : ℂ) • (y : ℂ) = y
    rw [b]
    exact one_smul ℂ y)

theorem chi_cc (c : x.Kˣ →* ℂˣ) (hc : Continuous c) : (chi c hc).IsCentralCharacter c := fun z y => by
  rw [LocalCorrespondence.GenericIrreducibleCharacters.diagonal_eq_generalLinearGroup_scalar]
  show ((c (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z)) : ℂˣ) : ℂ) • (y : ℂ) = (c z : ℂ) • (y : ℂ)
  congr 3
  exact Units.ext (by simp [GeneralLinearGroup.scalar])

theorem chi_cl {pt : WeilDeligneTheory.Pt} (e : pt.K ≃+* x.K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (c : x.Kˣ →* ℂˣ) (hc : Continuous c) :
    LocalHarmonicAnalysis.LinkedSegments.cl (x := pt) (AutomorphicRepresentationsGL.Ld.pull e (chi c hc).rp) = BaseChangeAndInduction.ch (c.comp (Units.map e.toRingHom.toMonoidHom)) :=
  LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good _)) ⟨LinearEquiv.refl ℂ ℂ, fun g y => by
    show ((c _ : ℂˣ) : ℂ) • (y : ℂ) = ((c _ : ℂˣ) : ℂ) • (y : ℂ)
    congr 3
    exact Units.ext (RingHom.map_det e.toRingHom g.val).symm⟩

theorem sup_N0 {pt : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ pt.k pt.P ℂ n) (h : V.N = 0) : SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf pt) V.par = V.par := by
  have key : ∀ φ : WeilDeligneTheory.Par pt, (∀ a ∈ φ, a.1.2 = 0) → SymmetricPowerDeduction.Loc.sup φ = φ := fun φ => by
    induction φ using Multiset.induction_on with
    | empty => intro _; simp [SymmetricPowerDeduction.Loc.sup]
    | cons b S ih =>
      intro hS
      obtain ⟨⟨b1, b2⟩, t⟩ := b
      obtain rfl : b2 = 0 := hS _ (Multiset.mem_cons_self _ _)
      rw [← Multiset.singleton_add, SolubleTowers.SmallParameters.sup_add, ih fun a ha => hS a (Multiset.mem_cons_of_mem ha)]
      exact congrArg (· + S) (SolubleTowers.SmallParameters.sup_one b1 t)
  refine key _ fun a ha => ?_
  rw [WeilDeligneTheory.P.par_N0 V h, WeilDeligneTheory.parameterOfCharacter] at ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  rfl

theorem main {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (n : ℕ) (σ : LocalCorrespondence.Irr x n)
    (C : Fin n → (x.Kˣ →* ℂˣ)) (h : Con C σ) :
    ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) ∧ ∀ k, ChU a (U k) (C k) := by
  obtain ⟨M⟩ : Nonempty (LocalCorrespondence.LocalFieldModel x) := LocalCorrespondence.Fin0.modelNonempty_holds x
  have Z := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hg := LocalCorrespondence.GenericIrreducibleCharacters.good σ
  have hk : ∀ k, Continuous (C k) := cont_of_ne C (ne_of_con hg h)
  refine ⟨fun k => r x 1 (chi (C k) (hk k)), ?_, fun k w => ?_⟩
  swap
  · rw [← hL.2.2.cc x 1 (chi (C k) (hk k)) (C k) (chi_cc _ _) w]
    exact (Matrix.det_fin_one _).symm
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · refine ⟨by simp, fun i => i.elim0, ?_, fun i => i.elim0⟩
    exact Subsingleton.elim _ _
  have hm : ∀ m (τ : LocalCorrespondence.Irr x m), M.par (r x m τ) = AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) :=
    (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists Z a ε r hL x M).2.2
  let c : Fin n → BaseChangeAndInduction.Chr M.pt := fun k => (C k).comp (Units.map M.c.toRingHom.toMonoidHom)
  have hc : ∀ k, Continuous (c k) := fun k => (hk k).comp (Continuous.units_map _ M.tp.cont)
  have gp : (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good := M.tp.good hg
  have hd : LocalHarmonicAnalysis.LinkedSegments.Dat (AutomorphicRepresentationsGL.borel n) (blk c) (List.ofFn fun k => BaseChangeAndInduction.ch (c k)) :=
    ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (blk_cl c i).symm (BaseChangeAndInduction.good_chr (hc i)),
      congrArg List.ofFn (funext fun i => blk_cl c i)⟩
  have hs : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := M.pt) (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) =
      Finset.univ.val.map fun k => BaseChangeAndInduction.ch (c k) := by
    rw [Fin.univ_val_map]
    exact LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal ⟨n, _, AutomorphicRepresentationsGL.borel n, blk c, gp, rfl, hd, subquotient_borelInduction_of_constituent M.c M.tp h⟩ fun d hd' => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hd'
      exact BaseChangeAndInduction.cuspidal_charClass (hc k)
  have hU : ∀ k, SolubleTowers.SmallParameters.R (BaseChangeAndInduction.ch (c k)) = M.par (r x 1 (chi (C k) (hk k))) := fun k => by
    rw [hm, ← SolubleTowers.SmallParameters.rec_cl Z (M.tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good _)), chi_cl _ M.tp]
  have hsum := SolubleTowers.SmallParameters.sum_R Z gp n0
  rw [hs, ← hm n σ, Multiset.map_map] at hsum
  have hss : M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) = SymmetricPowerDeduction.Loc.sup (M.par (r x n σ)) := by
    have e0 : SymmetricPowerDeduction.Loc.sup (M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) = M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) :=
      sup_N0 (M.fl (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) rfl
    rw [← e0]
    refine (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ?_
    exact ((((WeilDeligneDictionary.flat x M).2 n).1 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))).2.2.1).trans
      ((((WeilDeligneDictionary.flat x M).2 n).1 (r x n σ)).2.2.1).symm
  have key : M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) = ∑ k, SymmetricPowerDeduction.Loc.shift (0 : ℝ) (M.par (r x 1 (chi (C k) (hk k)))) := by
    rw [hss, ← hsum, Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => (hU k).trans (SymmetricPowerDeduction.Loc.shift_zero _).symm)
  have := (WeilDeligneDictionary.Fin1.pSum x M (Fin n) (fun _ => 1) (fun k => r x 1 (chi (C k) (hk k))) (fun _ => (0 : ℝ)) n
    (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))).2 key
  simp only [Complex.ofReal_zero] at this
  exact this

end ArtinGaloisProofs.PrincipalSeriesLanglandsParameter

theorem ArtinGalois.PrincipalSeriesJacquet.localLanglandsPrincipalSeriesFactor_holds : ArtinGalois.PrincipalSeriesJacquet.LocalLanglandsPrincipalSeriesFactor := by
  unfold ArtinGalois.PrincipalSeriesJacquet.LocalLanglandsPrincipalSeriesFactor
  exact fun a ε r hL x n σ C h => ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.main hL n σ C h

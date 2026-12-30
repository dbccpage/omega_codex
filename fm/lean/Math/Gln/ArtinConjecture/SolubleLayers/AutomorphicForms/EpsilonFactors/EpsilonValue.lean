import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.UnitaryTwistComponents
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.SumOfTwists
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.CommonComponent
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.EpsilonChangeOfCharacter
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {n N r : ℕ}
namespace EpsVal
open ArtinGaloisProofs ArtinGaloisProofs.LocalParameterResInd
theorem sum_iso {x : LocalCorrespondence.LF} {m : ℕ} {d : Fin m → ℕ} {W : ∀ i, LocalCorrespondence.WD x (d i)} {s} {V U : LocalCorrespondence.WD x r} (h : LocalCorrespondence.WD.IsSum W s V) (i : U.Iso V) :
    LocalCorrespondence.WD.IsSum W s U := by
  obtain ⟨X, a, b⟩ := (iso_iff _ _).2 ((iso_iff _ _).1 i).symm
  obtain ⟨n, j, sup, h⟩ := h
  refine ⟨n, fun i => X.1 * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · simp_rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, sup, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit)
  · rw [← Matrix.mul_assoc, a, Matrix.mul_assoc, (h i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, b, Matrix.mul_assoc, (h i).2, Matrix.mul_smul, Matrix.mul_assoc]

theorem isSum (hI : GammaParameterIsobaric.ParIso) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {c : Cf (base T) r} {t S} (hpt : IsPt c t S) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r}
    (hσ : IsobaricHasFiniteParameter rr w S (rr _ r σ)) {π : ∀ i, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (c.2.1 i).out.1.n} (l : ∀ i, ArtinGalois.Aut.Loc w (c.2.1 i).out.1.φ (π i)) :
    LocalCorrespondence.WD.IsSum (fun i => rr _ _ (π i)) (fun i => t i * Complex.I) (rr _ r σ) := by
  let τ (i) := F8B_tw.twIrr (π i) (CuspFormCharacterTwist.cw (IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t i)) w) (CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t i)) w _)
  obtain ⟨V, hV⟩ := sum_ex (fun i => rr (LocalCorrespondence.lf w) _ (τ i)) (show r = ∑ i, (c.2.1 i).out.1.n from c.2.2.symm)
  obtain ⟨σ', i⟩ := hL.2.2.surj _ _ V
  choose Y y1 y2 using fun i => hL.2.2.tw (LocalCorrespondence.lf w) _ (π i) (τ i) _
    (CuspFormCharacterTwist.continuous_localCharacter₂ (IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t i)) w) ⟨LinearEquiv.refl ℂ (π i).V, fun _ _ => rfl⟩
  have j := hI k k' L K hS T r c t S _ hpt (FrobeniusRootsInertiaInvariants.pt_S0 T c t) a ε rr a ε rr hL hL w σ σ' hσ
    ⟨fun i => rr (LocalCorrespondence.lf w) _ (τ i), fun i => ⟨τ i, TwistedLocalComponents.localComponent_unitaryTwist _ (l i).1 (t i) (l i), StrongMultiplicityOneSatake₂.wdIso_refl _⟩, sum_iso hV i⟩
  exact TwistedLocalComponents.sum_tw _ _ _ _ (sum_iso (sum_iso hV i) ((hL.2.2.inj ..).1 j)) Y y1 fun i g => by rw [y2 i g, FrobeniusRootsInertiaInvariants.normCharacter_localComponent_artin hL.1 (t i) w g]

theorem localEpsilon_eq_tensor_epsilon (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {f h : RamanujanSelberg.Form k} {w : RamanujanSelberg.Pl k} {τ σ} (lf : ArtinGalois.Aut.Loc w f.φ τ) (lh : ArtinGalois.Aut.Loc w h.φ σ) :
    ∃ (m : ℕ) (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) m), (rr _ _ σ).IsTensorProductWD (rr _ _ τ) U ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ s, localEpsilonPair g f h w s = U.eps ε Φ ((g.Z 1).ψl w) s := by
  have key {f : RamanujanSelberg.Form k} {τ} (l : ArtinGalois.Aut.Loc w f.φ τ) :
      ∃ φ, OfForm rr f φ ∧ ∀ {m n} {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) m} {U : LocalCorrespondence.WD (LocalCorrespondence.lf w) n}, (φ.fin w).IsTensorProductWD V U → (rr _ _ τ).IsTensorProductWD V U := by
    obtain ⟨⟨m, φ⟩, o⟩ := EpsilonGammaBounds.ofForm_ex tr.comp hL l.1
    obtain ⟨rfl : f.n = m, p⟩ := (tr.compF a ε rr hL k f l.1).2.2 _ o
    exact ⟨_, o, isTensor_congr ((iso_iff _ _).2 ((iso_iff _ _).1 ((p w _).1 ⟨τ, l, StrongMultiplicityOneSatake₂.wdIso_refl _⟩)).symm) (StrongMultiplicityOneSatake₂.wdIso_refl _)⟩
  obtain ⟨φ, f1, f2⟩ := key lf
  obtain ⟨ψ, h1, h2⟩ := key lh
  obtain ⟨η, t⟩ := exists_tensor_family₃ φ ψ
  exact ⟨_, _, h2 (isTensor_symm₂ (f2 (t.1 w))), fun _ d => Fr.EpsChg.localEpsilon_pair_eq (g := g) tr hL lf.1 lh.1 f1 h1 t d⟩
end EpsVal

theorem rankinSelbergEpsilon_eq_prod (hP : Tf.FunctionalEquationPremises) (hG : LocalMeanUniquenessFixedData.ParGen) (hI : GammaParameterIsobaric.ParIso) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {Tw : Tower2 k} {e d} {f : RamanujanSelberg.Form k}
    (hm : Tw.Member e d f) (r0 : 0 < r) (rN : r < f.n) {c : Cf (base T) r} {t S} (hpt : IsPt c t S) {w : RamanujanSelberg.Pl k}
    {τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hτ : ArtinGalois.Aut.Loc w f.φ τ) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r} (hσ : IsobaricHasFiniteParameter rr w S (rr _ r σ))
    {D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)} (hD : (g.Z r).ψl w = D.ψ) (M : ℝ) :
    rankinSelbergEpsilon D τ σ (1 / 2 + M) = ∏ b, localEpsilonPair g f (c.2.1 b).out.1 w (1 / 2 + ArtinGalois.AsaiFamilyMasses.line M t b) := by
  choose π l using fun i => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex (c.2.1 i).out.1 (c.2.1 i).out.2.1 w
  choose m V ten val using fun i => EpsVal.localEpsilon_eq_tensor_epsilon g hP.1 hL hτ (l i)
  obtain ⟨Φ, dg⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (LocalCorrespondence.lf w)
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr _ _ τ) (rr _ r σ)
  have ps : (g.Z 1).ψl w = D.ψ := by rw [← hD]; exact DFunLike.ext _ _ fun y => DFunLike.congr_fun ((g.hψ.1 1).trans (g.hψ.1 r).symm) _
  have sum := ArtinGaloisProofs.WeilDeligneProjectionFormula.dist (ArtinGaloisProofs.EpsilonFactorOfSum.sum_tw (EpsVal.isSum T hI hL hpt hσ l))
    (fun i => ArtinGaloisProofs.EpsilonFactorOfSum.isTensor_twist (ten i) (t i * Complex.I)) (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ hU)
  rw [(ArtinGaloisProofs.EpsilonFactorOfSum.key hL D τ σ (ArtinGaloisProofs.TowerMemberLocalComponents.loc_gen hP.1 f hτ.1 hτ) ((hG k k' L K hS T r c t S hpt a ε rr hL w).1 σ hσ).1 r0 rN.le dg hU).2,
    ArtinGaloisProofs.e_s4.eps_isSum hL.2.1 D sum ((ArtinGaloisProofs.e_ranks.tr_sum sum).2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [ArtinGaloisProofs.e_s4.norm_character_zero]))]
  refine Finset.prod_congr rfl fun i _ => (ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D dg (V i) _ _).2.trans ?_
  rw [val i Φ dg, ps, add_assoc]; rfl
end ArtinSoluble.X.L7

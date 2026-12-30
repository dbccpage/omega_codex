import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SplitPlaceInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.QuadraticExtensionCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

variable {K : Fld} {y : Qb}

theorem pm (hy : y ^ 2 ∈ K) {g : G} (hg : g ∈ Gal K) : g y = y ∨ g y = -y := by
  have : (g y) ^ 2 = y ^ 2 := by rw [← map_pow]; exact CharactersWithLocalConditions.mem_Gal.1 hg _ hy
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

theorem neg_ne (h0 : y ≠ 0) : -y ≠ y := fun h => h0 (by
  have : (2 : Qb) * y = 0 := by linear_combination -h
  simpa using this)

def sg (K : Fld) (y : Qb) (hy : y ^ 2 ∈ K) (h0 : y ≠ 0) : Gal K →* ℂˣ where
  toFun g := if (g : G) y = y then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have n := neg_ne h0
    rcases pm hy a.2 with ha | ha <;> rcases pm hy b.2 with hb | hb <;>
      simp [hb, map_neg, ha, n]

theorem sg_eq_one_of_mem_gal_adjoin (hy : y ^ 2 ∈ K) (h0 : y ≠ 0) (g : Gal K) (hg : (g : G) ∈ Gal (IntermediateField.adjoin ℚ {y})) :
    sg K y hy h0 g = 1 := by
  have : (g : G) y = y := CharactersWithLocalConditions.mem_Gal.1 hg y (IntermediateField.subset_adjoin ℚ {y} rfl)
  simp [sg, this]

instance fd_adj (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)


section
variable {K : Fld} [NumberField K] {ξ : Gal K →* ℂˣ} {η : Hecke K}

theorem unr (hc : Continuous ξ) (ha : IsArt ξ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (hI : ∀ g : Gal K, (g : G) ∈ Ine P → ξ g = 1) : η.Unr (PolarisedDeformation.pt K P hP).v := by
  intro u hu
  obtain ⟨g, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt K P hP) u
  have e : ‖((weilReciprocityMap (PolarisedDeformation.pt K P hP) g : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K)‖ =
      SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v ^ (-(-deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g)) := by
    rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt K P hP) g)
  have d0 : deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g = 0 := by
    rw [neg_neg] at e
    have e' : SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v ^ deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g = 1 := e.symm.trans hu
    have q1 := SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt K P hP).v
    exact (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 e'
  have gi : (g : G) ∈ LocalInertiaGroup (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P := (WeilDeligneTheory.weil.ker _ _ g.2).1.1 d0
  have gE : (g : G) ∈ Gal K := (Subgroup.mem_inf.1 gi).2
  rw [PolarisedDeformation.hv.artin_local_reciprocity_apply hc ha hP g gE]
  exact hI ⟨g, gE⟩ (Subgroup.mem_inf.1 gi).1

theorem co_one (hc : Continuous ξ) (ha : IsArt ξ η) (w : CP K) (z : ℂˣ) :
    (η.χ (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) z))) : ℂ) = 1 := by
  have e : adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) z)) = ((1, fun w' =>
      Matrix.GeneralLinearGroup.det ((Pi.mulSingle w (Matrix.GeneralLinearGroup.scalar (Fin 1) z) :
        CP K → GL (Fin 1) ℂ) w')), 1) :=
    Prod.ext (Prod.ext (by ext; simp [adelicDet, jC]) rfl) (by simp [adelicDet, jC])
  rw [e, ha, (WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K hc).2 _]; rfl

theorem sph_tw {n : ℕ} {π : Cusp K (Fin n)} {v : AutomorphicTensorProduct.Pl K} (hχ : η.Unr v) (h : (π.loc v).Sph) :
    ((π.tw η).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds K n (π.tw η) v).2.2.1 _ ((LocalCoefficients.locF_holds K n π v).2.2.2.1 η)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show (((((η.loc v).comp Matrix.GeneralLinearGroup.det) κ : _) : ℂ) • (π.loc v).π κ) y = y
  have d : ‖((Matrix.GeneralLinearGroup.det κ : (AdelicSymplecticBasics.Fv K v)ˣ) : AdelicSymplecticBasics.Fv K v)‖ = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκ).2
  have d' : η.loc v (Matrix.GeneralLinearGroup.det κ) = 1 := hχ _ d
  rw [MonoidHom.comp_apply, d', Units.val_one]; simpa using b κ hκ

theorem frob_val {y : Qb} (hy : y ^ 2 ∈ K) (h0 : y ≠ 0) {η : Hecke K} (hc : Continuous (sg K y hy h0))
    (ha : IsArt (sg K y hy h0) η) {P : Ideal Zb} (hP : P.IsMaximal) (u : η.Unr (PolarisedDeformation.pt K P hP).v)
    (hI : ∀ g ∈ Ine P ⊓ Gal K, g y = y) {φ : G} (hφ : IsFrob K P φ) :
    ((η.loc (PolarisedDeformation.pt K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = if φ y = y then 1 else -1 := by
  have := hP
  have f' := WeilDeligneTheory.frob_Phi K P
  have hw : WeilDeligneTheory.Phi K P ∈ Gal K := by simpa using inv_mem f'.1
  rw [PolarisedDeformation.hv.artin_local_uniformizer_eq_frobenius hc ha hP u hw]
  have d := WeilDeligneTheory.frob_dec hφ (WeilDeligneTheory.mem_weilGroup_of_isFrob f')
  rw [WeilDeligneTheory.deg_frob f', zpow_one] at d
  have e : (φ⁻¹ * (WeilDeligneTheory.Phi K P)⁻¹) y = y := hI _ ⟨WeilDeligneTheory.mem_inertia_of_mem_localInertiaGroup d, WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup d⟩
  have e2 : (WeilDeligneTheory.Phi K P)⁻¹ y = φ y := by
    have := congrArg φ e
    rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply φ, mul_inv_cancel, AlgEquiv.one_apply] at this
  have e3 : WeilDeligneTheory.Phi K P y = y ↔ φ y = y := by
    have key : ∀ g : G, g y = y → g⁻¹ y = y := fun g h => by
      calc g⁻¹ y = g⁻¹ (g y) := by rw [h]
        _ = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rw [← e2]
    exact ⟨key _, fun h => by simpa using key _ h⟩
  show (((if WeilDeligneTheory.Phi K P y = y then 1 else -1 : ℂˣ)) : ℂ) = _
  by_cases h : φ y = y
  · rw [if_pos (e3.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (e3.1 h')), if_neg h]; rfl
end

theorem quadraticCharacterStatement_holds : QCh := by
  intro K _ _ y hy h0
  obtain ⟨η, uh, hc, ha⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := IntermediateField.adjoin ℚ {y}) (sg K y hy h0) (sg_eq_one_of_mem_gal_adjoin hy h0)
  refine ⟨η, fun A uA => ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uh uA, ?_, fun w => ?_, fun P hP hI hs => ?_⟩⟩
  · simp only [AutomorphicTensorProduct.rank, AutomorphicTensorProduct.twI, Multiset.map_map]; rfl
  · simp only [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.twI, Multiset.bind_map]
    refine Multiset.bind_congr fun π _ => ?_
    rw [((LocalCoefficients.locInf K π.rk π.f).2 w).2.2.1 η 0 0 fun z => by rw [co_one hc ha]; simp [chC]]
    simp
  · have u : η.Unr (PolarisedDeformation.pt K P hP).v := unr hc ha hP fun g hg => by simp [sg, hI g ⟨hg, g.2⟩]
    have s' : AutomorphicTensorProduct.SphI (AutomorphicTensorProduct.twI η A) (PolarisedDeformation.pt K P hP).v := fun π hπ => by
      obtain ⟨π', m, rfl⟩ := Multiset.mem_map.1 hπ
      exact sph_tw u (hs π' m)
    refine ⟨s', fun φ hφ => ?_⟩
    have e : sI (AutomorphicTensorProduct.twI η A) P hP = (sI A P hP).map (· * (η.loc (PolarisedDeformation.pt K P hP).v (SymplecticTransfer.unif _) : ℂ)) := by
      unfold sI AutomorphicTensorProduct.satI AutomorphicTensorProduct.twI
      rw [Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun π m => ?_
      exact BaseChangeAndInduction.SupportCharacterSeparation.sat_tw AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds π.f π.2 η (hs π m) (s' _ (Multiset.mem_map_of_mem _ m))
    rw [e, frob_val hy h0 hc ha hP u hI hφ]
    refine Multiset.map_congr rfl fun α _ => ?_
    split_ifs <;> simp
end TotallyRealModularity.QuadraticExtensionCharacter

namespace TotallyRealModularity.QuadraticExtensionCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {F K : Fld} [NumberField F] [NumberField K]

theorem bcw (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) {h : F ≤ K} {A : Isob F} {A' : Isob K} (e : TotallyRealFunctoriality.IsWeilRestriction A A') {v : AutomorphicTensorProduct.Pl F}
    {w : AutomorphicTensorProduct.Pl K} (m : w ∈ BaseChangeAndInduction.ov h v) : LocalLanglandsCorrespondence.CharacterInduction.BCw A A' v w := by
  have o := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m
  have t' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A = LocalLanglandsCorrespondence.wI o.mid A := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point o.mid A
  have r : LocalLanglandsCorrespondence.wI (ptV K w) A' = restrictConjCharacter (ptV K w).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A) :=
    (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K w) A').symm.trans (e (ptV K w).P (ptV K w).max)
  rw [t', LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.wI_mid_eq_resC S T o A, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.res_comp o] at r
  exact r

theorem ex_down (I : AutomorphicTensorProduct.In) {h : F ≤ K} {A : Isob F} {A' : Isob K} {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl K} {e}
    (he : IsSplitCompletionIso (incl h) v x e) (hx : IsExactAtSplitPlaces h A A') (uA' : AutomorphicTensorProduct.Unit A') (s : SphI A' x) :
    SphI A v ∧ satI A v = satI A' x := by
  obtain ⟨Y, y1, y2⟩ := TotallyRealFunctoriality.exists_unramified_exponents_lt_half I.glob I.exp A' x uA' s
  have e1 : isobaricSupport A v = Y.map fun z => ch (nu (ptV F v) z) := by
    refine Multiset.map_injective (pull_inj e.symm) ?_
    rw [← hx v x e he, y2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (BaseChangeAndInduction.SplitPlaceTransport.pull_nu he z).symm
  obtain ⟨a, b⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob v Y y1 e1
  obtain ⟨-, d⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob x Y y1 y2
  have q : SymplecticTransfer.qv x = SymplecticTransfer.qv v := by rw [qv_eq_qv_placeUnder_pow_residueDegree h x, BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso he, pow_one, placeUnder_eq_of_splE he]
  rw [q] at d
  exact ⟨a, b.trans d.symm⟩

theorem exs (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) : ExS := by
  intro k K _ _ h A A' tk tK uA uA' W P hP hl s
  have res := (X k K h tk tK A A' uA uA').1 W
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨S, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have ex : IsExactAtSplitPlaces h A A' := CMBaseChange.exact_baseChange_of_restriction hy T fun v w m => bcw S T res m
  obtain ⟨e, he⟩ := SplitPlaceGoodReduction.exists_completion_equiv_of_split h hP hl
  exact ex_down I he ex uA' s
end TotallyRealModularity.QuadraticExtensionCharacter

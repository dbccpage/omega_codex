import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealJInvariant.Approximation
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.EulerPolynomialOfTwists
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.HeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.WeierstrassTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.Modularity
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.HasseWeil
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
import Gln.Functoriality.SmallRank.Assembly.Ramanujan.GL2BaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.ComplexMultiplication
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.J.QuadraticHeckeTwist
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open TotallyRealModularity.QuadraticExtensionCharacter (sg sg_eq_one_of_mem_gal_adjoin unr co_one sph_tw frob_val)

theorem resRC_tensor_signCharacter (e : Bool) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (e, 0), 0)}) = restrictRealParameterToComplex φ := by
  have t : SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (e, 0), 0)} =
      φ.bind fun a : SymmetricPowerDeduction.RI × ℝ => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 (.inl (e, 0))).map fun c : SymmetricPowerDeduction.RI => (c, a.2 + 0) := by
    show (φ.bind fun a => ({(.inl (e, 0), 0)} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b =>
      (WeilDeligneTheory.locR.ten a.1 b.1).map fun c => (c, a.2 + b.2)) = _
    simp only [Multiset.singleton_bind]
    rfl
  rw [t]
  simp only [restrictRealParameterToComplex]
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨a | a, x⟩ <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition]

variable {K : Fld} [NumberField K]

theorem artinCharacter_real_place_eq_sign {ξ : Gal K →* ℂˣ} {η : Hecke K} (hc : Continuous ξ) (ha : IsArt ξ η) (v : RP K) (c : Gal K)
    (hcv : IsConjAt K v.1 c) (e : Bool) (he : ((ξ c : ℂˣ) : ℂ) = (-1) ^ e.toNat) (y : ℝˣ) :
    (η.χ (adelicDet (jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      chR e.toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y := by
  have e0 : adelicDet (jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y)) = ((Pi.mulSingle v y, 1), 1) :=
    Prod.ext (Prod.ext (by
      ext x
      by_cases h : x = v
      · subst h; simp [adelicDet, jR]
      · simp [adelicDet, jR, Pi.mulSingle_eq_of_ne h]) (by funext x; simp [adelicDet, jR])) (by simp [adelicDet, jR])
  rw [e0, ha]
  have hy : (y : ℝ) ≠ 0 := y.ne_zero
  rcases lt_or_gt_of_ne hy with n | p
  · rw [((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K hc).1 v y).2 n c hcv, he]
    simp [chR, n]
  · rw [((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K hc).1 v y).1 p]
    simp [chR, p]

theorem inf_tw {n : ℕ} (π : Cusp K (Fin n)) (η : Hecke K)
    (hR : ∀ v : RP K, ∃ e : Bool, ∀ y : ℝˣ, (η.χ (adelicDet (jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      chR e.toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y)
    (hC : ∀ (w : CP K) (z : ℂˣ), (η.χ (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) z))) : ℂ) = 1)
    (τ : K →+* ℂ) : (π.tw η).inf τ = π.inf τ := by
  have pc : ∀ w : CP K, (π.tw η).parC w = π.parC w := fun w => by
    rw [((LocalCoefficients.locInf K n π).2 w).2.2.1 η 0 0 fun z => by rw [hC]; simp [chC]]
    simp
  have pr : ∀ v : RP K, restrictRealParameterToComplex ((π.tw η).parR v) = restrictRealParameterToComplex (π.parR v) := fun v => by
    obtain ⟨e, he⟩ := hR v
    rw [((LocalCoefficients.locInf K n π).1 v).2.2.2.1 η e 0 0 he]
    exact resRC_tensor_signCharacter e _
  simp only [Cusp.inf, pc, pr]

end CyclicBaseChange.J.QuadraticHeckeTwist
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.J
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob cf satI WBC twI SphI und fd)
open TotallyRealModularity (sI)

theorem quadraticHeckeCharacterExists_holds : QuadraticHeckeCharacterExists := by
  intro K _ y hy h0
  obtain ⟨η, uh, hc, ha⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := IntermediateField.adjoin ℚ {y}) (TotallyRealModularity.QuadraticExtensionCharacter.sg K y hy h0) (TotallyRealModularity.QuadraticExtensionCharacter.sg_eq_one_of_mem_gal_adjoin hy h0)
  have hR : ∀ v : RP K, ∃ e : Bool, ∀ t : ℝˣ, (η.χ (adelicDet (jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) t))) : ℂ) =
      chR e.toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) t := fun v => by
    obtain ⟨c, φ, hcv, -⟩ := AutomorphicRepresentationsGL.conj_ex' K v
    by_cases h : c.1 y = y
    · exact ⟨false, QuadraticHeckeTwist.artinCharacter_real_place_eq_sign hc ha v c hcv false (by simp [TotallyRealModularity.QuadraticExtensionCharacter.sg, h])⟩
    · exact ⟨true, QuadraticHeckeTwist.artinCharacter_real_place_eq_sign hc ha v c hcv true (by simp [TotallyRealModularity.QuadraticExtensionCharacter.sg, h])⟩
  refine ⟨η, fun A uA => ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uh uA, ?_, fun φ => ?_, fun P hP hI hs => ?_⟩⟩
  · simp only [AutomorphicTensorProduct.rank, AutomorphicTensorProduct.twI, Multiset.map_map]; rfl
  · simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, AutomorphicTensorProduct.twI, Multiset.bind_map]
    exact Multiset.bind_congr fun π _ => QuadraticHeckeTwist.inf_tw π.f η hR (TotallyRealModularity.QuadraticExtensionCharacter.co_one hc ha) φ
  · have u : η.Unr (PolarisedDeformation.pt K P hP).v := TotallyRealModularity.QuadraticExtensionCharacter.unr hc ha hP fun g hg => by simp [TotallyRealModularity.QuadraticExtensionCharacter.sg, hI g ⟨hg, g.2⟩]
    have s' : AutomorphicTensorProduct.SphI (AutomorphicTensorProduct.twI η A) (PolarisedDeformation.pt K P hP).v := fun π hπ => by
      obtain ⟨π', m, rfl⟩ := Multiset.mem_map.1 hπ
      exact TotallyRealModularity.QuadraticExtensionCharacter.sph_tw u (hs π' m)
    refine ⟨s', fun φ hφ => ?_⟩
    have e : sI (AutomorphicTensorProduct.twI η A) P hP = (sI A P hP).map (· * (η.loc (PolarisedDeformation.pt K P hP).v (SymplecticTransfer.unif _) : ℂ)) := by
      show ((A.map fun π => cf (π.f.tw η) π.2).bind fun π => AutomorphicTensorProduct.sat (π.f.loc (PolarisedDeformation.pt K P hP).v)) =
        (A.bind fun π => AutomorphicTensorProduct.sat (π.f.loc (PolarisedDeformation.pt K P hP).v)).map _
      rw [Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun π m => ?_
      exact BaseChangeAndInduction.SupportCharacterSeparation.sat_tw AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds π.f π.2 η (hs π m) (s' _ (Multiset.mem_map_of_mem _ m))
    rw [e, TotallyRealModularity.QuadraticExtensionCharacter.frob_val hy h0 hc ha hP u hI hφ]
    refine Multiset.map_congr rfl fun α _ => ?_
    split_ifs <;> simp

theorem bcA (hB : CyclicBaseChange.E.BaseChangeGL2₂) : BcA := by
  intro F K _ _ _ h π hw
  let u : UC F := ⟨⟨2, π⟩, two_pos, hw.1⟩
  have T : TotallyRealAndCMFunctoriality.Tempered u := LocalLanglandsCorrespondence.Top.theoremC.c3a F u (by show 2 ≤ 5; omega)
  have H : RamanujanSelberg.TemperedSatakeParameter.H := ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩
  obtain ⟨A, uA, rA, hG, hI⟩ := hB F K h (cf π two_pos) (Or.inl ‹_›) rfl hw.1
  have nc : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → CyclicBaseChange.E.IsUnramifiedAtConjugates (cf π two_pos) v := fun v s => ⟨fun c hc => by
      rw [Multiset.mem_singleton] at hc; subst hc; exact s, fun {i} => by
      exfalso
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) (IsTotallyReal.isReal w)⟩
  have key : ∀ w : AutomorphicTensorProduct.Pl K, (π.loc (und h w)).Sph →
      SphI A w ∧ satI A w = (AutomorphicTensorProduct.sat (π.loc (und h w))).map (· ^ fd h w) := fun w s => by
    have t := hG w (nc _ s)
    rw [TotallyRealModularity.Bx.satI_singleton₂] at t
    exact t
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  refine ⟨A, uA, rA, ?_, ?_, fun φ => ?_, ?_⟩
  · refine ae.mono fun w s => ⟨(key w s).1, fun α hα => ?_⟩
    rw [(key w s).2] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    rw [norm_pow, ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 β hβ, one_pow]
  · exact ae.mono fun w s => (key w s).2.trans (by rw [TotallyRealModularity.Bx.satI_singleton₂])
  · rw [hI φ]
    show (Multiset.bind {cf π two_pos} fun c => c.f.inf (φ.comp (incl h))) = _
    rw [Multiset.singleton_bind]
    exact (TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds _ π hw.1).1 hw _
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt F P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
end CyclicBaseChange.J
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Hecke incl)
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob satI WBC SphI und fd UnrIn)
open TotallyRealModularity (sI)
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.J
namespace WeakBaseChangeExtension
variable {K k₁ X : Fld} [NumberField K] [NumberField k₁] [NumberField X]
theorem eventually_cofinite_under₅ (h : k₁ ≤ X) {Q : AutomorphicTensorProduct.Pl k₁ → Prop} (hQ : ∀ᶠ v in cofinite, Q v) : ∀ᶠ w in cofinite, Q (und h w) := by
  have hb := Filter.eventually_cofinite.1 hQ
  refine Filter.eventually_cofinite.2 ((hb.biUnion fun v _ => (BaseChangeAndInduction.ov h v).finite_toSet).subset fun w hw => ?_)
  exact Set.mem_biUnion hw (Finset.mem_coe.2 (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl))
theorem weakBaseChange_intermediate₂ (h : K ≤ k₁) (h' : k₁ ≤ X) {A : Isob K} {B : Isob k₁} {D : Isob X} (hB : WBC h A B)
    (hD : WBC (h.trans h') A D) : WBC h' B D := by
  filter_upwards [hD, eventually_cofinite_under₅ h' hB] with w e1 e2
  rw [e1, e2, Multiset.map_map, BaseChangeAndInduction.placeUnder_trans₂ h h' w, BaseChangeAndInduction.fd_trans h h' w]
  exact Multiset.map_congr rfl fun a _ => pow_mul a _ _
theorem aux (I : AutomorphicTensorProduct.In) (w : SolubleTowers.WXb) (t : SolubleTowers.TwF) (n : ℕ) : ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K')
    (A : Isob K) (A' : Isob K'), SolStep K K' → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (∀ (X : Fld) [NumberField X] (hX : K ≤ X), ∃ B, AutomorphicTensorProduct.Unit B ∧ WBC hX A B) →
    ∀ P hP, loc K P ≤ Gal K' → SphI A' (pt K' P hP).v → K.relfinrank K' = n →
      SphI A (pt K P hP).v ∧ sI A P hP = sI A' P hP := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K K' _ _ h A A' hs uA uA' W hX P hP hl sp hn
  by_cases e : K = K'
  · subst e
    have e1 : A = A' := I.smo K A A' uA uA' (W.mono fun v hv => by
      rw [hv, AutomorphicTensorProduct.placeUnder_refl₃, AutomorphicTensorProduct.fd_refl h v]; simp)
    subst e1
    exact ⟨sp, rfl⟩
  · obtain ⟨k₁, _, d, s, σ, η, dp, C, s₁, lt⟩ := t.2.2.1 K K' hs e
    obtain ⟨B, uB, wB⟩ := hX k₁ C.le
    have hk : k₁ ≤ K' := s₁.1
    have W' : WBC hk B A' := weakBaseChange_intermediate₂ C.le hk wB W
    have hX' : ∀ (X : Fld) [NumberField X] (h' : k₁ ≤ X), ∃ D, AutomorphicTensorProduct.Unit D ∧ WBC h' B D := fun X _ h' => by
      obtain ⟨D, uD, wD⟩ := hX X (C.le.trans h')
      exact ⟨D, uD, weakBaseChange_intermediate₂ C.le h' wB wD⟩
    have hl' : loc k₁ P ≤ Gal K' := fun g hg => hl ⟨hg.1, Gal_anti C.le hg.2⟩
    obtain ⟨sB, eB⟩ := ih _ (hn ▸ lt) k₁ K' hk B A' s₁ uB uA' W' hX' P hP hl' sp rfl
    have hlk : loc K P ≤ Gal k₁ := hl.trans (Gal_anti hk)
    have hv : und C.le (pt k₁ P hP).v = (pt K P hP).v := CMBaseChange.und_eq_of_under_eq C.le P _ _ rfl rfl
    have wx := w K k₁ d s σ η C dp A B (pt k₁ P hP).v uA uB wB
    have ur : UnrIn C.le (und C.le (pt k₁ P hP).v) := by
      rw [hv]
      exact (CMBaseChange.unramifiedIn_iff_inertia_inf_le (UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.gal_cyc C) C.le P hP _ rfl).2 fun g hg =>
        hlk ⟨P.inertia_le_stabilizer hg.1, hg.2⟩
    have sA : SphI A (pt K P hP).v := hv ▸ wx.2 ur sB
    have e2 := (wx.1 (hv.symm ▸ sA)).2
    obtain ⟨e', he⟩ := TotallyRealModularity.SplitPlaceGoodReduction.exists_completion_equiv_of_split C.le hP hlk
    have f1 : fd C.le (pt k₁ P hP).v = 1 := BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso he
    refine ⟨sA, ?_⟩
    have e3 : sI B P hP = sI A P hP := by
      simp only [sI]
      rw [e2, f1, hv]; simp
    exact e3.symm.trans eB
end WeakBaseChangeExtension
theorem exT (I : AutomorphicTensorProduct.In) (w : SolubleTowers.WXb) (t : SolubleTowers.TwF) : ExT :=
  fun K K' _ _ h A A' hs uA uA' W hX P hP hl sp => WeakBaseChangeExtension.aux I w t _ K K' h A A' hs uA uA' W hX P hP hl sp rfl
end CyclicBaseChange.J
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI WBC satI)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
open TotallyRealModularity (sI sE pl Good q GoodM AlmostAllDegreeOnePlaces tw GoodModelsExist GoodModelsStableSplitExtension QuadraticTwistAlmostAllPlaces BaseChangeInductionTraces)
open TotallyRealModularity.WeierstrassTwists (unram_fix tw_map frob_of sgn sum_sgn sign_comb loc_eq)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.TotallyRealJInvariant

theorem tempered_ae_quadratic_twist {K : Fld} [NumberField K] {χ : Hecke K} {y : Qb} (hχ : J.IsQuadraticHeckeCharacter χ y) {A : AutomorphicTensorProduct.Isob K} (u : AutomorphicTensorProduct.Unit A)
    (t : IsTemperedAlmostEverywhere₃ A) : IsTemperedAlmostEverywhere₃ (twI χ A) := by
  obtain ⟨B, hB⟩ := unram_fix y
  have key : ∀ P hP, Off B P → Tp A (PolarisedDeformation.pt K P hP).v → Tp (twI χ A) (PolarisedDeformation.pt K P hP).v := fun P hP o ht => by
    have := hP
    obtain ⟨φ, hφ⟩ := exists_frob K P
    obtain ⟨s1, s2⟩ := (hχ A u).2.2.2 P hP (fun g hg => hB P hP o g hg.1) ht.1
    refine ⟨s1, fun α hα => ?_⟩
    have e : AutomorphicTensorProduct.satI (twI χ A) (PolarisedDeformation.pt K P hP).v = (AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v).map
        (fun α => if φ y = y then α else -α) := s2 φ hφ
    rw [e] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    split_ifs
    · exact ht.2 β hβ
    · rw [norm_neg]; exact ht.2 β hβ
  exact (t.and (LocalLanglandsCorrespondence.pg.ev_of_off (Q := fun v => Tp A v → Tp (twI χ A) v) key)).mono fun v h => h.2 h.1

theorem frob_y {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (le : k ≤ k') {P : Ideal Zb} [P.IsMaximal]
    {f : ℕ} (hq : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f) {y : Qb} (u : ∀ g ∈ Ine P ⊓ Gal k, g y = y) {φ ψ : G}
    (hφ : IsFrob k' P φ) (hψ : IsFrob k P ψ) : φ y = (ψ ^ f) y := by
  have h1 := WeilDeligneTheory.frob_dec hψ (WeilDeligneTheory.weilGroup_le_of_le le (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ))
  rw [WeilDeligneTheory.deg_sub le hq (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one, zpow_natCast] at h1
  have h2 : ((ψ ^ f)⁻¹ * φ) y = y := u _ h1
  have h3 : (ψ ^ f) (((ψ ^ f)⁻¹ * φ) y) = (ψ ^ f) y := by rw [h2]
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h3
  exact h3

theorem pow_neg_y {ψ : G} {y : Qb} (h : ψ y = -y) (b : ℕ) : (ψ ^ b) y = (-1) ^ b * y := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, AlgEquiv.mul_apply, h, map_neg, ih, pow_succ]; ring

theorem pow_fix_y {ψ : G} {y : Qb} (h : ψ y = y) (b : ℕ) : (ψ ^ b) y = y := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem sign_pow {φ ψ : G} {y : Qb} (h0 : y ≠ 0) (e : ψ y = y ∨ ψ y = -y) {b : ℕ} (hb : φ y = (ψ ^ b) y) (a : ℕ) (α : ℂ) :
    (if φ y = y then α ^ (a * b) else -α ^ (a * b)) = (if ψ y = y then α ^ a else -α ^ a) ^ b := by
  have n : -y ≠ y := fun h' => h0 (by
    have : (2 : Qb) * y = 0 := by linear_combination -h'
    simpa using this)
  rcases e with e | e
  · rw [hb, pow_fix_y e, if_pos rfl, if_pos e, pow_mul]
  · have n' : ψ y ≠ y := by rw [e]; exact n
    rw [if_neg n', hb, pow_neg_y e, pow_mul]
    rcases Nat.even_or_odd b with eb | ob
    · rw [eb.neg_one_pow, one_mul, if_pos rfl, eb.neg_pow]
    · rw [ob.neg_one_pow, neg_one_mul, if_neg n, ob.neg_pow]

theorem weakBaseChange_quadratic_twist {F K X : Fld} [NumberField F] [NumberField K] [NumberField X] (h : F ≤ K) (hX : K ≤ X)
    {π₀ : Cusp F (Fin 2)} {A₀ : AutomorphicTensorProduct.Isob K} {AX : AutomorphicTensorProduct.Isob X} (u₀ : AutomorphicTensorProduct.Unit A₀) (uX : AutomorphicTensorProduct.Unit AX) (t₀ : IsTemperedAlmostEverywhere₃ A₀) (tX : IsTemperedAlmostEverywhere₃ AX)
    (b₀ : WBC h {AutomorphicTensorProduct.cf π₀ two_pos} A₀) (bX : WBC (h.trans hX) {AutomorphicTensorProduct.cf π₀ two_pos} AX) {y : Qb} {χ₀ : Hecke K} {χX : Hecke X}
    (q₀ : J.IsQuadraticHeckeCharacter χ₀ y) (qX : J.IsQuadraticHeckeCharacter χX y) (hy : y ^ 2 ∈ K) (hy0 : y ≠ 0) : WBC hX (twI χ₀ A₀) (twI χX AX) := by
  obtain ⟨B0, h0⟩ := LocalLanglandsCorrespondence.pg.off_of_ev b₀
  obtain ⟨B1, h1⟩ := LocalLanglandsCorrespondence.pg.off_of_ev bX
  obtain ⟨B2, h2⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (Q := fun v => Tp A₀ v) t₀
  obtain ⟨B3, h3⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (Q := fun v => Tp AX v) tX
  obtain ⟨B4, h4⟩ := unram_fix y
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B0 ∪ (B1 ∪ (B2 ∪ (B3 ∪ B4)))) fun P hP o => ?_
  obtain ⟨o0, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o1, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o2, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o3, o4⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  have := hP
  obtain ⟨ψ, hψ⟩ := exists_frob K P
  obtain ⟨φ, hφ⟩ := exists_frob X P
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hX P
  have hf : AutomorphicTensorProduct.fd hX (PolarisedDeformation.pt X P hP).v = f := by
    rw [PolarisedDeformation.ka.fd_pt hX P hP, AutomorphicRepresentationsGL.relativeResidueDegree₂, hq]
    exact Nat.log_pow (by rw [← PolarisedDeformation.ka.absNorm_pt P hP]; exact BaseChangeAndInduction.one_lt_absNorm _) f
  have e0 := h0 P hP o0
  have e1 := h1 P hP o1
  have s0 : satI (twI χ₀ A₀) (PolarisedDeformation.pt K P hP).v = (satI A₀ (PolarisedDeformation.pt K P hP).v).map _ :=
    ((q₀ A₀ u₀).2.2.2 P hP (fun g hg => h4 P hP o4 g hg.1) (h2 P hP o2).1).2 ψ hψ
  have sX : satI (twI χX AX) (PolarisedDeformation.pt X P hP).v = (satI AX (PolarisedDeformation.pt X P hP).v).map _ :=
    ((qX AX uX).2.2.2 P hP (fun g hg => h4 P hP o4 g hg.1) (h3 P hP o3).1).2 φ hφ
  have eu : AutomorphicTensorProduct.und (h.trans hX) (PolarisedDeformation.pt X P hP).v = (PolarisedDeformation.pt F P hP).v := PolarisedDeformation.ke.under_place_point_of_le F X P hP _
  have ef : AutomorphicTensorProduct.fd (h.trans hX) (PolarisedDeformation.pt X P hP).v = AutomorphicTensorProduct.fd h (PolarisedDeformation.pt K P hP).v * f := by
    rw [← hf, ← PolarisedDeformation.ka.under_place_point hX P hP]; exact BaseChangeAndInduction.fd_trans h hX _
  rw [eu, ef] at e1
  rw [PolarisedDeformation.ka.under_place_point h P hP] at e0
  rw [PolarisedDeformation.ka.under_place_point hX P hP, hf, s0, sX, e1, e0]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  exact sign_pow hy0 (sgn hψ.1 hy) (frob_y hX hq (fun g hg => h4 P hP o4 g hg.1) hφ hψ) _ α
end CyclicBaseChange.TotallyRealJInvariant
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI)
open TotallyRealModularity (sI sE pl Good q GoodM AlmostAllDegreeOnePlaces tw GoodModelsExist GoodModelsStableSplitExtension QuadraticTwistAlmostAllPlaces BaseChangeInductionTraces)
open TotallyRealModularity.WeierstrassTwists (unram_fix tw_map frob_of sgn sum_sgn sign_comb loc_eq)
noncomputable section
namespace CyclicBaseChange.TotallyRealJInvariant

theorem glob (gm : GoodModelsExist) (tb : BaseChangeInductionTraces) (tw2 : QuadraticTwistAlmostAllPlaces) (gs : GoodModelsStableSplitExtension) {F K F' K' : Fld} [NumberField F] [NumberField K]
    [NumberField F'] [NumberField K'] (hFK : F ≤ K) (hFF' : F ≤ F') (hKK' : K ≤ K') (hF'K' : F' ≤ K')
    (A B : F) (δ₀ : F') (hδ₀ : δ₀ ≠ 0) (hΔ : (tw A B 1).Δ ≠ 0) {y₀ y : Qb} (hy₀ : y₀ ^ 2 ∈ K) (hy : y ^ 2 ∈ K')
    (hy₀0 : y₀ ≠ 0) (hy0 : y ≠ 0) (hyy : (y * y₀) ^ 2 = (δ₀ : Qb))
    (π₀ : Cusp F (Fin 2)) (hM₀ : ∀ v, Good (tw A B 1) v → (π₀.loc v).Sph ∧ RamanujanSelberg.satR π₀ v = sE (tw A B 1) v)
    [(tw (incl hFF' A) (incl hFF' B) δ₀).IsElliptic]
    (π₁ : Cusp F' (Fin 2)) (hM₁ : ∀ v, Good (tw (incl hFF' A) (incl hFF' B) δ₀) v → (π₁.loc v).Sph ∧
      RamanujanSelberg.satR π₁ v = sE (tw (incl hFF' A) (incl hFF' B) δ₀) v)
    (A₀ : AutomorphicTensorProduct.Isob K) (u₀ : AutomorphicTensorProduct.Unit A₀) (s₀ : ∀ P hP, PolarisedDeformation.Sph π₀ P → loc F P ≤ Gal K →
      AutomorphicTensorProduct.SphI A₀ (PolarisedDeformation.pt K P hP).v ∧ sI A₀ P hP = AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v))
    (A₁ : AutomorphicTensorProduct.Isob K') (u₁ : AutomorphicTensorProduct.Unit A₁) (s₁ : ∀ P hP, PolarisedDeformation.Sph π₁ P → loc F' P ≤ Gal K' →
      AutomorphicTensorProduct.SphI A₁ (PolarisedDeformation.pt K' P hP).v ∧ sI A₁ P hP = AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v))
    {χ₀ : Hecke K} (hχ₀ : J.IsQuadraticHeckeCharacter χ₀ y₀) {χ : Hecke K'} (hχ : J.IsQuadraticHeckeCharacter χ y) (A' : AutomorphicTensorProduct.Isob K') (hb : AutomorphicTensorProduct.WBC hKK' (twI χ₀ A₀) A') :
    AlmostAllDegreeOnePlaces K' fun P hP => (sI A' P hP).sum = (sI (twI χ A₁) P hP).sum := by
  have hFK' := hFK.trans hKK'
  obtain ⟨B1, h1⟩ := ((tb K K' hKK' (twI χ₀ A₀) A').1 hb).2
  have : (tw A B 1).IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨B2, h2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_good gm (tw A B 1)
  obtain ⟨B3, h3⟩ := unram_fix y₀
  obtain ⟨B4, h4⟩ := unram_fix y
  have hΔ' : (tw (incl hFK' A) (incl hFK' B) 1).Δ ≠ 0 := by
    rw [← map_one (incl hFK'), ← tw_map, WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  obtain ⟨S, hS⟩ := (tw2 K').2 (incl hFK' A) (incl hFK' B) (incl hF'K' δ₀) (y * y₀) ((map_ne_zero _).2 hδ₀) hΔ' hyy
  refine ⟨B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ S))), fun P hP o hD => ?_⟩
  obtain ⟨o1, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o2, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o3, o⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  obtain ⟨o4, o5⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K' P
  have lK : loc K P = Dec P := loc_eq hKK' hD
  have lK' : loc K' P = Dec P := loc_eq le_rfl hD
  have lF : loc F P = Dec P := loc_eq hFK' hD
  have lF' : loc F' P = Dec P := loc_eq hF'K' hD
  have φK : IsFrob K P φ := frob_of hKK' hP (lK.trans lK'.symm) hφ
  have g0 := h2 P hP o2
  obtain ⟨sA₀, eA₀⟩ := s₀ P hP ⟨hP, (hM₀ _ g0).1⟩ (lF.le.trans (hD.trans (Gal_anti hKK')))
  have eT₀ := ((hχ₀ A₀ u₀).2.2.2 P hP (fun g hg => h3 P hP o3 g hg.1) sA₀).2 φ φK
  obtain ⟨b, hb0⟩ := ((gm F (tw A B 1)).1 _).1.1 g0
  have hba := ((gm F (tw A B 1)).1 _).2 b hb0
  obtain ⟨q1, g1⟩ := gs F K' hFK' (tw A B 1) P hP b (lF.le.trans hD)
  have hb1 := g1.1 hb0
  rw [tw_map, map_one] at hb1
  have hb2 := hS P hP o5 φ hφ b hb1
  obtain ⟨q2, g2⟩ := gs F' K' hF'K' (tw (incl hFF' A) (incl hFF' B) δ₀) P hP
    (if φ (y * y₀) = y * y₀ then b else -b) (lF'.le.trans hD)
  rw [tw_map] at g2
  have hb3 := g2.2 hb2
  have e1 := (gm F' (tw (incl hFF' A) (incl hFF' B) δ₀)).1 (pl F' P hP)
  have ha1 := e1.2 _ hb3
  obtain ⟨sph1, sat1⟩ := hM₁ _ (e1.1.2 ⟨_, hb3⟩)
  obtain ⟨sA₁, eA₁⟩ := s₁ P hP ⟨hP, sph1⟩ (lF'.le.trans hD)
  have eT := ((hχ A₁ u₁).2.2.2 P hP (fun g hg => h4 P hP o4 g hg.1) sA₁).2 φ hφ
  rw [h1 P hP o1 hD, eT₀, eT, sum_sgn, sum_sgn, eA₀, eA₁]
  have x0 : (AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v)).sum = (b : ℂ) / (√(q (pl F P hP)) : ℝ) := by
    rw [show AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v) = sE (tw A B 1) (pl F P hP) from (hM₀ _ g0).2, TotallyRealModularity.ModularityStatementComparison.sum_sE_eq_a_div_sqrt, hba]
  have x1 : (AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v)).sum =
      (((if φ (y * y₀) = y * y₀ then b else -b : ℤ)) : ℂ) / (√(q (pl F P hP)) : ℝ) := by
    rw [show AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v) = sE _ (pl F' P hP) from sat1, TotallyRealModularity.ModularityStatementComparison.sum_sE_eq_a_div_sqrt, ha1, q2, ← q1]
  rw [x0, x1]
  exact sign_comb hy₀0 hy0 (sgn φK.1 hy₀) (sgn hφ.1 hy) b _
end CyclicBaseChange.TotallyRealJInvariant
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI WBC)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
open TotallyRealModularity (sI sE pl Good q tw)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.J

theorem totallyRealJInvariantOfInputs₂ : TotallyRealJInvariantOfInputs := by
  intro gm mf te tb tw1 gs tw2 ap qc ex bc F K _ _ _ h W _ hj h0 h1
  obtain ⟨A, B, δ, C, hδ, hΔ, hC⟩ := tw1 F K (incl h) W ⟨W.j, hj⟩ rfl h0 h1
  have : (tw A B 1).IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨π₀, hW₀, hM₀⟩ := mf F (tw A B 1)
  obtain ⟨A₀, u₀, r₀, t₀, b₀, c₀, s₀⟩ := bc F K h π₀ hW₀
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (δ : Qb) two_pos
  have hδQ : (δ : Qb) ≠ 0 := fun e => hδ (Subtype.ext e)
  have hy₀0 : y₀ ≠ 0 := by rintro rfl; apply hδQ; rw [← hy₀]; ring
  have hy₀K : y₀ ^ 2 ∈ K := by rw [hy₀]; exact δ.2
  obtain ⟨χ₀, hχ₀⟩ := qc K y₀ hy₀K hy₀0
  have hq0 : IsQuadraticHeckeCharacter χ₀ y₀ := hχ₀
  obtain ⟨uT, rT, cT, -⟩ := hq0 A₀ u₀
  have all : ∀ (X : Fld) [NumberField X] (hX : K ≤ X), ∃ B, AutomorphicTensorProduct.Unit B ∧ WBC hX (twI χ₀ A₀) B ∧ IsTemperedAlmostEverywhere₃ B := fun X _ hX => by
    obtain ⟨AX, uX, -, tX, bX, -, -⟩ := bc F X (h.trans hX) π₀ hW₀
    obtain ⟨χX, hχX⟩ := qc X y₀ (hX hy₀K) hy₀0
    have qX : IsQuadraticHeckeCharacter χX y₀ := hχX
    exact ⟨twI χX AX, (qX AX uX).1, TotallyRealJInvariant.weakBaseChange_quadratic_twist h hX u₀ uX t₀ tX b₀ bX hq0 qX hy₀K hy₀0, TotallyRealJInvariant.tempered_ae_quadratic_twist qX uX tX⟩
  refine ⟨twI χ₀ A₀, uT, rT.trans r₀, fun w => (cT w).trans (c₀ w), fun P hP hG hI => ?_⟩
  obtain ⟨E, nE, δ₀, y, tE, hsol, hloc, hδ₀E, hδ₀0, hδ₀, hyfix⟩ := ap F K P (δ : Qb) h hP hI δ.2 hδQ
  have : NumberField E := nE
  have : IsTotallyReal E := tE
  have hFE : F ≤ E := hsol.1
  have : NumberField (E ⊔ K : Fld) := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hKK' : K ≤ E ⊔ K := le_sup_right
  have hEK' : E ≤ E ⊔ K := le_sup_left
  have hsK : SolStep K (E ⊔ K) := (SolubleTowers.twF.2.2.2.1 F E K inferInstance h hsol).1
  have hy0 : y ≠ 0 := by rintro rfl; apply hδ₀0; rw [hδ₀]; ring
  have hyK' : y ^ 2 ∈ (E ⊔ K : Fld) := by
    have e : y ^ 2 = δ₀ * (δ : Qb)⁻¹ := by rw [hδ₀]; field_simp
    rw [e]
    exact mul_mem (hEK' hδ₀E) (inv_mem (hKK' δ.2))
  obtain ⟨χ, hχ⟩ := qc (E ⊔ K) y hyK' hy0
  have hQ : IsQuadraticHeckeCharacter χ y := hχ
  set δ₀' : E := ⟨δ₀, hδ₀E⟩
  have : (tw (incl hFE A) (incl hFE B) δ₀').IsElliptic := ⟨by
    rw [TotallyRealModularity.WeierstrassTwists.tw_Δ, ← map_one (incl hFE), ← TotallyRealModularity.WeierstrassTwists.tw_map, WeierstrassCurve.map_Δ]
    refine (mul_ne_zero (pow_ne_zero _ fun e => hδ₀0 (congrArg Subtype.val e)) ((map_ne_zero _).2 hΔ)).isUnit⟩
  obtain ⟨π₁, hW₁, hM₁⟩ := mf E (tw (incl hFE A) (incl hFE B) δ₀')
  obtain ⟨A₁, u₁, -, t₁, -, -, s₁⟩ := bc E (E ⊔ K) hEK' π₁ hW₁
  obtain ⟨A', uA', bA', tA'⟩ := all (E ⊔ K) hKK'
  have hyy : (y * y₀) ^ 2 = (δ₀' : Qb) := by rw [mul_pow, hy₀]; exact hδ₀.symm
  have eq : A' = twI χ A₁ := te _ A' (twI χ A₁) uA' (hQ A₁ u₁).1 tA' (TotallyRealJInvariant.tempered_ae_quadratic_twist hQ u₁ t₁)
    (TotallyRealJInvariant.glob gm tb tw2 gs h hFE hKK' hEK' A B δ₀' (fun e => hδ₀0 (congrArg Subtype.val e)) hΔ
      hy₀K hyK' hy₀0 hy0 hyy π₀ hM₀ π₁ hM₁ A₀ u₀ s₀ A₁ u₁ s₁ hq0 hQ A' bA')
  have l1 : loc K P ≤ Gal (E ⊔ K) := fun g hg => mem_Gal_sup.2 ⟨(hloc ▸ hg : g ∈ loc E P).2, hg.2⟩
  have : NumberField (E ⊔ K ⊔ IntermediateField.adjoin ℚ {y} : Fld) :=
    { to_charZero := inferInstance, to_finiteDimensional := by
        have := TotallyRealModularity.WeierstrassTwists.fd_adj y
        infer_instance }
  have l2 : loc K P ≤ Gal (E ⊔ K ⊔ IntermediateField.adjoin ℚ {y}) := fun g hg =>
    mem_Gal_sup.2 ⟨l1 hg, TotallyRealModularity.WeierstrassTwists.fix_gal (hyfix g hg)⟩
  obtain ⟨qF', gF'⟩ := TotallyRealModularity.WeierstrassTwists.good_F' gm tw2 gs h hFE (le_sup_right.trans le_sup_left) (le_sup_left.trans le_sup_left)
    A B δ δ₀' (y := y) (le_sup_right (α := Fld) (IntermediateField.mem_adjoin_simple_self ℚ y)) hy0 hδ₀ W C hC P hP hG
    l2 (hloc ▸ l2)
  have e1 := (gm E (tw (incl hFE A) (incl hFE B) δ₀')).1 (pl E P hP)
  have ha := e1.2 _ gF'
  obtain ⟨sph1, sat1⟩ := hM₁ _ (e1.1.2 ⟨_, gF'⟩)
  obtain ⟨sA₁, eA₁⟩ := s₁ P hP ⟨hP, sph1⟩ (hloc ▸ l1)
  have inert : ∀ g ∈ Ine P ⊓ Gal (E ⊔ K), g y = y := fun g hg =>
    hyfix g ⟨Ine_le_Dec P hg.1, Gal_anti hKK' hg.2⟩
  obtain ⟨sT, eT⟩ := (hQ A₁ u₁).2.2.2 P hP inert sA₁
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob (E ⊔ K) P
  have hfix : φ y = y := hyfix φ ⟨frob_Dec hφ, Gal_anti hKK' hφ.1⟩
  obtain ⟨x1, x2⟩ := ex K (E ⊔ K) hKK' (twI χ₀ A₀) A' hsK uT uA' bA'
    (fun X _ hX => (all X hX).imp fun _ p => ⟨p.1, p.2.1⟩) P hP l1 (by rw [eq]; exact sT)
  refine ⟨x1, x2.trans ?_⟩
  rw [eq, eT φ hφ]
  simp only [hfix, ↓reduceIte, Multiset.map_id']
  rw [eA₁]
  exact sat1.trans (TotallyRealModularity.ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq qF' ha.symm)
end CyclicBaseChange.J
end
end
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
open AutomorphicRepresentationsGL (UC)
noncomputable section
namespace CyclicBaseChange.EntireMeromorphicContinuation
open TotallyRealModularity
theorem inertia_inf_le_of_ramificationIdx_eq_one (f k : Fld) [NumberField f] [NumberField k] [Algebra f k] (hi : RamanujanSelberg.Inc f k) (P : Ideal Zb) (hP : P.IsMaximal)
    (h : (P.under (𝓞 k)).ramificationIdx (𝓞 f) = 1) : Ine P ⊓ Gal f ≤ Gal k := by
  have : IsScalarTower f k Qb := IsScalarTower.of_algebraMap_eq fun x => (hi x).symm
  have e := WeilDeligneTheory.ram_eq f k P
  rw [h, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at e
  exact Subgroup.relIndex_eq_one.1 e.symm
theorem key' {f k : Fld} [NumberField f] [NumberField k] [Algebra f k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (hi : RamanujanSelberg.Inc f k) (s : f ≃+* F) (σ : k ≃+* K) (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))
    {A : AutomorphicTensorProduct.Isob k} (W : WeierstrassCurve K) [W.IsElliptic]
    (hG : ∀ P hP, Good (W.map (σ.symm : K →+* k)) (pl k P hP) → Ine P ⊓ Gal f ≤ Gal k →
      AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt k P hP).v ∧ sI A P hP = sE (W.map (σ.symm : K →+* k)) (pl k P hP))
    (v : TotallyRealModularity.Pl K) (hv : GoodUnr F W v) :
    AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧ SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v := by
  obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (AutomorphicRepresentationsGL.over_placeTransport σ v) W
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k (AutomorphicRepresentationsGL.plE σ v)
  have e' : pl k P hP = AutomorphicRepresentationsGL.plE σ v := HeightOneSpectrum.ext e
  have hr : (P.under (𝓞 k)).ramificationIdx (𝓞 f) = 1 := by
    rw [e, ← hv.2, ← RamanujanSelberg.RamificationInertiaTransport.e_eq s σ hc v]
    rfl
  obtain ⟨s', t⟩ := hG P hP (e' ▸ g1.2 hv.1) (inertia_inf_le_of_ramificationIdx_eq_one f k hi P hP hr)
  refine ⟨e' ▸ s', ?_, ?_⟩
  · have h : AutomorphicTensorProduct.satI A (pl k P hP) = sE (W.map (σ.symm : K →+* k)) (pl k P hP) := t
    rw [e'] at h
    rw [h]
    exact ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq g3 (g2 hv.1)
  · show ((Ideal.absNorm (AutomorphicRepresentationsGL.plE σ v).asIdeal : ℕ) : ℝ) = _
    exact_mod_cast g3
theorem exists_isobaric_model_of_curve {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (W : WeierstrassCurve K)
    {A : AutomorphicTensorProduct.Isob k} (hU : AutomorphicTensorProduct.Unit A) (hR : AutomorphicTensorProduct.rank A = 2) (hC : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) (T : TotallyRealModularity.Pl K → Prop)
    (hk : ∀ v, T v → AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧ SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v) :
    ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧
      ∀ v, T v → ∃ α β : ℂ, S.HasIsobaricSatakeParameters v {α, β} ∧ α * β = 1 ∧ (√(q v) : ℝ) * (α + β) = a W v := by
  obtain ⟨ple, hp, hT⟩ := RamanujanSelberg.tr K k σ.symm
  choose Tr hT1 hTi hTv using hT
  set M : Multiset (UC K) := A.map fun c => Tr (WeierstrassTwists.un c.1 c.2) with hM
  obtain ⟨S, hSu, hSr, hSs, hSi⟩ := WeierstrassTwists.ofM RamanujanSelberg.up M
  have hu : ∀ c ∈ A, (WeierstrassTwists.un c.1 c.2).1 = c.1 := fun c hc => WeierstrassTwists.un_val_of_unitary (hU c hc)
  refine ⟨S, ?_, hSu, fun τ => ?_, fun v hv => ?_⟩
  · rw [hSr, hM, Multiset.map_map, ← hR, AutomorphicTensorProduct.rank]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => ?_)
    simp only [Function.comp_apply]
    rw [hT1, hu c hc]
  · have e : (M.bind fun p => p.1.2.inf τ) = {1 / 2, -1 / 2} := by
      rw [← hC (τ.comp (σ : k →+* K)), BaseChangeAndInduction.isobaricInfinitesimalCharacter, hM, Multiset.bind_map]
      refine Multiset.bind_congr fun c hc => ?_
      have := hTi (WeierstrassTwists.un c.1 c.2) (τ.comp (σ : k →+* K))
      rw [show (τ.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ by ext; simp] at this
      refine this.trans ?_
      show (WeierstrassTwists.un c.1 c.2).1.2.inf _ = _
      rw [hu c hc]
    rw [← e]; exact hSi τ
  · obtain ⟨hsph, hsat', -⟩ := hk v hv
    set u := AutomorphicRepresentationsGL.plE σ v with hud
    have hpv : ple u = v := by
      refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp]
      show RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) y) ∈ v.asIdeal ↔ _
      have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) y) = y := by
        ext; simp
      rw [this]
    have hsph' : ∀ c ∈ A, (c.f.loc u).Sph := hsph
    obtain ⟨r, r', hroots, hsum, hprod⟩ := ModularityStatementComparison.vieta ((a W v : ℂ) / (√(q v) : ℝ))
    refine ⟨r, r', ?_, hprod, ?_⟩
    · have e2 : (M.bind fun p => RamanujanSelberg.satR p.1.2 v) = {r, r'} := by
        rw [← hroots, ← sE, ← hsat', hM, Multiset.bind_map, AutomorphicTensorProduct.satI]
        refine Multiset.bind_congr fun c hc => ?_
        rw [← hpv]
        refine ((hTv (WeierstrassTwists.un c.1 c.2) u).2.1 ?_).trans ?_
        · show ((WeierstrassTwists.un c.1 c.2).1.2.loc u).Sph
          rw [hu c hc]; exact hsph' c hc
        · show RamanujanSelberg.satR (WeierstrassTwists.un c.1 c.2).1.2 u = _
          rw [hu c hc]; rfl
      rw [← e2]
      refine hSs v fun p hp' => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp'
      rw [← hpv]
      refine (hTv _ u).1.2 ?_
      show ((WeierstrassTwists.un c.1 c.2).1.2.loc u).Sph
      rw [hu c hc]; exact hsph' c hc
    · rw [hsum]
      field_simp [ModularityQuadraticParameters.sqrt_ne (ModularityStatementComparison.q_pos v)]
end CyclicBaseChange.EntireMeromorphicContinuation
end
end
section
open NumberField CharactersWithLocalConditions IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.EntireMeromorphicContinuation
open TotallyRealModularity
variable {K : Type} [Field K] [NumberField K]
theorem e_ae (F : Type) [Field F] [NumberField F] [Algebra F K] :
    ∀ᶠ w : TotallyRealModularity.Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
theorem ent' {k : Fld} [NumberField k] (F : Type) [Field F] [NumberField F] [Algebra F K] (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) {A : AutomorphicTensorProduct.Isob k}
    (hU : AutomorphicTensorProduct.Unit A) (hC : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) (σ : k ≃+* K) (W : WeierstrassCurve K)
    (hk : ∀ v, GoodUnr F W v → AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧
      SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v) : EntireUnr F W := by
  intro Sf hSf
  let e := AutomorphicRepresentationsGL.plE σ
  have mem : ∀ v, e v ∈ Sf.image e ↔ v ∈ Sf := fun v => by simp
  obtain ⟨L, hL, hP⟩ := hE k A (Sf.image e) hU (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.no_abs hC) (fun u hu => by
      have h : e.symm u ∉ Sf := fun h => hu (Finset.mem_image.2 ⟨_, h, e.apply_symm_apply u⟩)
      have := (hk _ (hSf _ h)).1
      rwa [show AutomorphicRepresentationsGL.plE σ (e.symm u) = u from e.apply_symm_apply u] at this)
  refine ⟨L, hL, fun z hz => ?_⟩
  convert ((e.subtypeEquiv fun v => not_congr (mem v).symm).hasProd_iff).2 (hP z hz) using 2 with v
  obtain ⟨-, hs, hq⟩ := hk v.1 (hSf _ v.2)
  show _ = (((AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v.1)).map fun α => 1 - α * (SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v.1) : ℂ) ^ (1 / 2 - z)).prod)⁻¹
  rw [hq, RealJInvariantHasseWeil.factor W v.1 hs z]
theorem mero (W : WeierstrassCurve K) [W.IsElliptic] (hb : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v))
    (S : Finset (TotallyRealModularity.Pl K)) (hS : ∀ v ∉ S, Good W v) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      (1 - a W v * (q v.1 : ℂ) ^ (-s) + (q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) (L s)) :
    ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = W.LSeries s := by
  choose α β h ha hb' hg hn using fun v => HasseBoundPowerSeries.loc W v (hb v)
  have q0 : ∀ v : TotallyRealModularity.Pl K, (q v : ℂ) ≠ 0 := fun v => by have := HasseBoundPowerSeries.q2 v; exact_mod_cast (by omega)
  have d : ∀ v : TotallyRealModularity.Pl K, Differentiable ℂ fun s : ℂ => (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) :=
    fun v => by
      have : Differentiable ℂ fun s : ℂ => (q v : ℂ) ^ (-s) := differentiable_id.neg.const_cpow (.inl (q0 v))
      fun_prop
  refine ⟨fun s => (∏ v ∈ S, ((1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)))⁻¹) * L s,
    fun x => ?_, fun s hs => ?_⟩
  · exact (MeromorphicAt.fun_prod fun v _ => ((d v).analyticAt x).meromorphicAt.inv).mul
      (hL.analyticAt x).meromorphicAt
  · refine ((S.hasProd _).mul_compl ?_).unique (HasseBoundPowerSeries.euler W h ha hb' hs)
    refine HasProd.congr_fun (hP s hs) fun v => Eq.symm ?_
    obtain ⟨e1, e2⟩ := hg v.1 (hS _ v.2)
    have : (q v.1 : ℂ) ^ (1 - 2 * s) = q v.1 * ((q v.1 : ℂ) ^ (-s)) ^ 2 := by
      rw [show 1 - 2 * s = 1 + (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_add _ _ (q0 _), Complex.cpow_one,
        Complex.cpow_nat_mul]
    simp only [Function.comp]
    rw [this, ← e1, ← e2]
    congr 1; ring
end CyclicBaseChange.EntireMeromorphicContinuation
namespace CyclicBaseChange
open TotallyRealModularity EntireMeromorphicContinuation
theorem realJAny_of (hF : CyclicBaseChange.J.TotallyRealJInvariantStatement) (hC : EllipticTateModule.CMEllipticCurveModularHasseWeil) (h0 : TotallyRealModularity.HasCMOfJZeroOr1728) (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) : TotallyRealJModularityAnyField := by
  intro F K _ _ _ _ _ _ W _ hj
  by_cases h : W.j = 0 ∨ W.j = 1728
  · obtain ⟨⟨S, h1, h2, h3, h4⟩, hw1, L, hL, -, hL2⟩ := hC K W (h0 K W h)
    exact ⟨⟨S, h1, h2, h3, fun v hv => h4 v hv.1⟩, fun Sf hSf => hw1 Sf fun v hv => (hSf v hv).1, L, hL, hL2⟩
  obtain ⟨n0, n1⟩ := not_or.1 h
  obtain ⟨f, k, _, _, _, _, s, σ, hi, hc, -, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.mod1 F K
  have hfk : f ≤ k := fun x hx => by
    have := hi ⟨x, hx⟩
    rw [show x = ((algebraMap f k ⟨x, hx⟩ : k) : Qb) from this.symm]
    exact (algebraMap f k ⟨x, hx⟩).2
  obtain ⟨y, hy⟩ := hj
  set W' := W.map (σ.symm : K →+* k) with hW'
  have hj : W'.j = σ.symm W.j := WeierstrassCurve.map_j _ _
  have hy' : W'.j = algebraMap f k (s.symm y) := by
    apply σ.injective
    rw [hj, hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hy]
  have hjf : (W'.j : Qb) ∈ f := by
    rw [hy', hi]
    exact (s.symm y).2
  have m0 : W'.j ≠ 0 := by rw [hj]; exact (map_ne_zero _).2 n0
  have m1 : W'.j ≠ 1728 := by
    rw [hj]; intro e; apply n1
    have := congrArg σ e
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.trans (map_ofNat σ 1728)
  obtain ⟨A, hU, hR, hI, hG⟩ := hF f k hfk W' hjf m0 m1
  have hk := key' hi s σ hc W hG
  have hb := RealJInvariantHasseWeil.hasse σ W W.isUnit_Δ.ne_zero
  have en := ent' F hE hU hI σ W hk
  have fin : {v : TotallyRealModularity.Pl K | ¬ GoodUnr F W v}.Finite := ((gm K W).2.and (e_ae F)).mono fun v hv => hv
  obtain ⟨L, hL, hP⟩ := en fin.toFinset (fun v hv => by simpa using hv)
  exact ⟨exists_isobaric_model_of_curve σ W hU hR hI _ hk, en, mero W hb fin.toFinset (fun v hv => (by simpa using hv : GoodUnr F W v).1) hL hP⟩
theorem rationalEllipticCurveModularity_of_totallyRealJ (h : TotallyRealJModularityAnyField) : RationalEllipticCurveModularityAnyField := fun K _ _ E _ => by
  have : (E.baseChange K).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  obtain ⟨h1, h2, -⟩ := h ℚ K (E.baseChange K) ⟨E.j, (WeierstrassCurve.map_j _ _).symm⟩
  exact ⟨h1, h2⟩
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
open E
theorem J.baseChangeIsobaric_holds : BaseChangeGL2₂ := baseChangeInput (bcc (patch towerTranslation_proof) (fam fld towerTranslation_proof dat (E.core Top.inn Top.o2.mb E.geo E.spec E.dualDatumExists_holds₂)))
theorem J.totallyRealJInvariantStatement_holds : J.TotallyRealJInvariantStatement := J.totallyRealJInvariantOfInputs₂ TotallyRealModularity.gm TotallyRealModularity.modFld TotallyRealModularity.trEq' TotallyRealModularity.baseChangeInductionTraces_holds TotallyRealModularity.tw1 TotallyRealModularity.gSpl TotallyRealModularity.tw2 J.solubleTotallyRealApproximation_holds J.quadraticHeckeCharacterExists_holds
  (J.exT Top.inn (SolubleTowers.wXb Top.inn) SolubleTowers.twF) (J.bcA J.baseChangeIsobaric_holds)
theorem realJAny : TotallyRealJModularityAnyField := realJAny_of J.totallyRealJInvariantStatement_holds EllipticTateModule.mainCM TotallyRealModularity.j0 (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
theorem rationalEllipticCurveModularityAnyField₂ : RationalEllipticCurveModularityAnyField := rationalEllipticCurveModularity_of_totallyRealJ realJAny
end CyclicBaseChange
end

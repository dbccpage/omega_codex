import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.IwahoriLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.WeakTensorSatake
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt WeightTwoMatchingOverCM sI hs)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.PotentialModularityGaloisCM₂
variable {l : ℕ} [Fact l.Prime]

theorem tempered_ae_of_unitary_rank_two (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) {k : Fld} [NumberField k] [IsCMField k] (π : Cusp k (Fin 2)) (hu : π.Unitary) :
    IsTemperedAlmostEverywhere₃ {cf π two_pos} := by
  let u : UC k := ⟨⟨2, π⟩, two_pos, hu⟩
  obtain ⟨F₀, L, _, _, a, b, ss⟩ := SolubleTowers.Tw.adm_cm k inferInstance
  have T : TotallyRealAndCMFunctoriality.Tempered u := C.c3b F₀ k L a b ss u (by show 2 ≤ 5; omega)
  refine (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π).mono fun w s => ⟨AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s, fun α hα => ?_⟩
  rw [TotallyRealModularity.Bx.satI_singleton₂] at hα
  exact ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 α hα

theorem exK {F K₀ : Fld} [NumberField F] [NumberField K₀] [IsCMField K₀] (hF : F ≤ K₀) :
    ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K), GalOver F K ∧ K₀ ≤ K ∧
      ∀ P : Ideal Zb, (∀ x ∈ Gal F, loc F (x • P) ≤ Gal K₀) → loc F P ≤ Gal K := by
  obtain ⟨L, fL, hKL, nL⟩ := exists_normal K₀
  have sub : Gal L ≤ TotallyRealModularity.PotentialModularityFields₂.nc F K₀ := fun g hg => TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => by
    have := nL x⁻¹ g hg
    rw [inv_inv] at this
    exact Gal_anti hKL this
  obtain ⟨K₁, f₁, e₁⟩ := fld_of_sub (TotallyRealModularity.PotentialModularityFields₂.nc F K₀) fL sub
  have h01 : K₀ ≤ K₁ := TotallyRealModularity.PotentialModularityFields₂.le_of_gal (e₁ ▸ fun g hg => by simpa using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  have nK : NumberField ↥K₁ := { to_finiteDimensional := f₁ }
  have : IsTotallyComplex ↥K₁ := CMBaseChange.isTotallyComplex_of_isCMField_le h01
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have cm : IsCMField ↥K₁ := CMBaseChange.isCMField_of_complexConjAgreeOn hc fun c' h' x hx => by
    have t : c⁻¹ * c' ∈ Gal K₁ := by
      rw [e₁]
      refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun y _ => mem_Gal.2 fun z hz => ?_
      have e := CMBaseChange.complexConjAgreeOn_of_isCMField (K := K₀) (CMBaseChange.isComplexConj_conj hc y) _ (CMBaseChange.isComplexConj_conj h' y) z hz
      have d : y⁻¹ * (c⁻¹ * c') * y = (y⁻¹ * c * y)⁻¹ * (y⁻¹ * c' * y) := by group
      rw [d]
      show (y⁻¹ * c * y).symm ((y⁻¹ * c' * y) z) = z
      rw [e]
      exact (y⁻¹ * c * y).symm_apply_apply z
    have a : c.symm (c' x) = x := mem_Gal.1 t x hx
    exact (c.apply_symm_apply _).symm.trans (congrArg c a)
  refine ⟨K₁, nK, cm, ⟨hF.trans h01, fun g hg h hh => ?_⟩, h01, fun P hP g hg => ?_⟩
  · rw [e₁] at hh ⊢
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
    have := TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hh (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
    simpa [mul_assoc] using this
  · have hgF : g ∈ Gal F := hg.2
    rw [e₁]
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
    have : x⁻¹ * g * x ∈ loc F (x⁻¹ • P) :=
      Subgroup.mem_inf.2 ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using hg.1),
        mul_mem (mul_mem (inv_mem hx) hgF) hx⟩
    exact hP _ (inv_mem hx) this

theorem bcC (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (hT : TotallyRealModularity.BaseChangeInductionTraces) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (h0 : WeightZeroOrTowerImplication) (hW : WtC) (hE : SphericalBaseChangeExactCM)
    {k K : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) {π : Cusp k (Fin 2)}
    (w : W0 π) : ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ IsTemperedAlmostEverywhere₃ A ∧ (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) ∧
      ∀ P hP, Sph π P → loc k P ≤ Gal K → AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) := by
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w.1
  obtain ⟨A, uA, wb⟩ := hB k K h (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und h v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical H.1 s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical H.1 (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und h v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und h v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w.2.1 w'
  have cA := h0 K A uA rA pr ((hW k K h _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  refine ⟨A, uA, rA, ((hT k K h _ A).1 wb).1 (tempered_ae_of_unitary_rank_two H C π w.1), cA, fun P hP a d => ?_⟩
  obtain ⟨hP', s⟩ := a
  have sp : AutomorphicTensorProduct.SphI {cf π two_pos} (pt k P hP).v := AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s
  have x := hE k K h _ A u₀ uA r₀ wb P hP
  refine ⟨x.1 sp, ((x.2 d).2 sp).trans ?_⟩
  exact TotallyRealModularity.Bx.satI_singleton₂ _ _ _

theorem exW (hC : TotallyRealModularity.CuspCM) (hb : ∀ (K₀ K' : Fld) [NumberField K₀] [IsCMField K₀] [NumberField K'] [IsCMField K']
      (_ : K₀ ≤ K') (π : Cusp K₀ (Fin 2)), W0 π → ∃ A : Isob K', AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ IsTemperedAlmostEverywhere₃ A ∧
        (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) ∧ ∀ P hP, Sph π P → loc K₀ P ≤ Gal K' →
          AutomorphicTensorProduct.SphI A (pt K' P hP).v ∧ sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt K₀ P hP).v))
    {F K₀ K' : Fld} [NumberField F] [NumberField K₀] [IsCMField K₀]
    [NumberField K'] [IsCMField K'] (hF : F ≤ K₀) (h : K₀ ≤ K') {s : TotallyRealModularity.Pl F → Multiset ℂ} {π₀ : Cusp K₀ (Fin 2)}
    (w : W0 π₀) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (hR : IsRep (Gal F) R) (hi : Irr (Gal K') (red R))
    {B₀ B : Finset ℕ} (fr : ∀ P hP, Off B₀ P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP))))
    (m : ∀ P hP, Off B P → Dec P ≤ Gal K' → SphericalWithParameterAt F s π₀ P hP) :
    ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π' ∧ ∀ P hP, Sph π₀ P → loc K₀ P ≤ Gal K' →
      Sph π' P ∧ AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = AutomorphicTensorProduct.sat (π₀.loc (pt K₀ P hP).v) := by
  obtain ⟨A, uA, rA, tA, cA, sA⟩ := hb K₀ K' h π₀ w
  have FK := hF.trans h
  have key : ∀ P hP, Off B P → Dec P ≤ Gal K' → sI A P hP = s (pl F P hP) ∧ AutomorphicTensorProduct.SphI A (pt K' P hP).v := fun P hP o d => by
    obtain ⟨a, b⟩ := m P hP o d
    obtain ⟨c, e⟩ := sA P hP a (inf_le_left.trans d)
    exact ⟨e.trans b, c⟩
  have rep : IsRep (Gal K') R := ⟨fun a ha b hb => hR.1 a (Gal_anti FK ha) b (Gal_anti FK hb),
    hR.2.mono (Gal_anti FK)⟩
  obtain ⟨π', rfl⟩ := hC l K' ι A R uA rA cA rep hi ⟨B₀ ∪ B, fun P hP o d => by
    have o₀ := TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_left o
    have e := (key P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).1
    obtain ⟨u, f⟩ := fr P hP o₀
    have q : GaloisComparison.qq K' P = GaloisComparison.qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ FK hP (inf_le_left.trans d)
    refine ⟨fun g hg => u g ⟨hg.1, Gal_anti FK hg.2⟩, fun φ hφ => ?_⟩
    rw [e, q]
    exact f φ ⟨Gal_anti FK hφ.1, fun x => by
      have := hφ.2 x
      rwa [show Nat.card (𝓞 ↥K' ⧸ Ideal.under (𝓞 ↥K') P) = GaloisComparison.qq F P from q] at this⟩⟩
  have sat1 : ∀ v, satI {cf π' two_pos} v = AutomorphicTensorProduct.sat (π'.loc v) := fun v => by simp [satI]
  refine ⟨π', ⟨uA _ (Multiset.mem_singleton_self _), tA, fun c => by simpa [TotallyRealFunctoriality.coI] using cA c, B, fun P hP o d => ?_⟩,
    fun P hP a d => ?_⟩
  · obtain ⟨e, c⟩ := key P hP o d
    exact ⟨⟨hP, c _ (Multiset.mem_singleton_self _)⟩, (sat1 _).symm.trans e⟩
  · obtain ⟨c, e⟩ := sA P hP a d
    exact ⟨⟨hP, c _ (Multiset.mem_singleton_self _)⟩, (sat1 _).symm.trans e⟩
end ModularityOverCMFields.PotentialModularityGaloisCM₂
namespace ModularityOverCMFields

theorem potentialModularity_galois_cmField_implication (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : PotentialModularityGaloisImplication := by
  intro hc hU hT hB h0 hW hE F _ _ good s hg l _ ι R ⟨hR, hi, B₀, fr⟩ hD
  obtain ⟨Y, fY, gY, tY⟩ := TotallyRealModularity.PotentialModularityFields₂.exY hR
  refine ⟨Y, fY, gY, fun X Z fX gX hZ => ?_⟩
  have hFX : F ≤ X ⊔ Y := gX.1.trans le_sup_left
  obtain ⟨B₁, hB₁⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hg
  obtain ⟨T, hT', cT⟩ := TotallyRealModularity.PotentialModularityFields₂.exT hc hFX (fd_sup fX fY) B₁
  obtain ⟨K₀, nK₀, cK₀, π₀, B, hFK, w, m, z⟩ := hD (Z ∪ T) fun P hP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact hZ P h
    · exact ⟨(hT' P h).1, hB₁ P _ (hT' P h).2⟩
  obtain ⟨K, nK, cK, gK, hKK, sp⟩ := PotentialModularityGaloisCM₂.exK hFK
  have sp' : ∀ P ∈ Z ∪ T, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal K := fun P hP g hg => sp _ fun x hx => by
    rw [smul_smul]
    exact (z P hP _ (mul_mem hx hg)).1
  have hd : LinearlyDisjointFromGalois F K (X ⊔ Y) := fun g hg => by
    obtain ⟨P, hP, φ, f, e⟩ := cT g hg
    have a := sp' P (Finset.mem_union_right _ hP) 1 (one_mem _)
    rw [one_smul] at a
    exact ⟨φ, a (frob_loc inferInstance (hT' P hP).1 f), e⟩
  have up : ∀ (K' : Fld) [NumberField K'] [IsCMField K'], K ≤ K' → LinearlyDisjointFromGalois F K' Y →
      ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π' ∧ ∀ P hP, Sph π₀ P → loc K₀ P ≤ Gal K' →
        Sph π' P ∧ AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = AutomorphicTensorProduct.sat (π₀.loc (pt K₀ P hP).v) := fun K' _ _ le d =>
    have h0' : K₀ ≤ K' := hKK.trans le
    PotentialModularityGaloisCM₂.exW hU (fun _ _ _ _ _ _ h _ w => PotentialModularityGaloisCM₂.bcC H C hT hB h0 hW hE h w) hFK h0' w ι hR
      (TotallyRealModularity.PotentialModularityFields₂.irr_up hR (hFK.trans h0') gY.1 hi d tY) fr
      fun P hP o dd => m P hP o (dd.trans (Gal_anti h0'))
  obtain ⟨π, wit, tr⟩ := up K le_rfl fun g hg => by
    obtain ⟨h, a, b⟩ := hd g hg
    exact ⟨h, a, Gal_anti le_sup_right b⟩
  refine ⟨K, nK, cK, π, gK, fun g hg => ?_, wit, fun P hP g hg =>
    ⟨sp' P (Finset.mem_union_left _ hP) g hg, fun hQ => ?_⟩,
    fun K' _ _ le d => (up K' le d).imp fun _ h => h.1⟩
  · obtain ⟨h, a, b⟩ := hd g hg
    exact ⟨h, a, Gal_anti le_sup_left b⟩
  · obtain ⟨b, c⟩ := (z P (Finset.mem_union_left _ hP) g hg).2 hQ
    obtain ⟨e, f⟩ := tr _ hQ b ((loc_mono hFK).trans (sp' P (Finset.mem_union_left _ hP) g hg))
    exact ⟨e, f.trans c⟩

end ModularityOverCMFields

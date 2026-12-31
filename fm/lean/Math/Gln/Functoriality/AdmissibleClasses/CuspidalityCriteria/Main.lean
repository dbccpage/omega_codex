import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part08
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Assembly
import Gln.Functoriality.AdmissibleClasses.MainClauses.Clauses
import Gln.Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace AdmissibleClasses.P.Y
structure CuspidalityCriterionFrame (𝒞 : Fld → Prop) : Prop where
  cm : ∀ (k : Fld) [NumberField k], IsTotallyReal k ∨ IsCMField k → 𝒞 k
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → _root_.SolubleTowers.PrimeCyclicTowerLe n k K → 𝒞 K
  join : ∀ (k k' : Fld) [NumberField k] [NumberField k'], 𝒞 k → 𝒞 k' → 𝒞 (k ⊔ k')
  tp : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), _root_.SolubleTowers.HasTensorProducts h
  t4 : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
  mix : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → 𝒞 K → 𝒞 K' → _root_.SolubleTowers.N.AIx K K' ∧ _root_.SolubleTowers.N.BCx K K'
  tensorSpherical : ∀ (K : Fld) [NumberField K], 𝒞 K → _root_.AdmissibleField.In.TensorSphericalEverywhere K
def AdM (𝒞 : Fld → Prop) (K : Type) [Field K] : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* K), 𝒞 k
@[reducible] def cl (𝒞 : Fld → Prop) : AdmissibleFieldClass := ⟨𝒞, fun K _ => AdM 𝒞 K⟩
variable {𝒞 : Fld → Prop}
theorem mem_class_fieldRange_of_models {K : Type} [Field K] [NumberField K] (g : K →ₐ[ℚ] Qb) (a : AdM 𝒞 K) : 𝒞 g.fieldRange :=
  haveI : NumberField g.fieldRange := NumberField.of_ringEquiv K _ (AlgEquiv.ofInjectiveField g).toRingEquiv
  a _ (AlgEquiv.ofInjectiveField g).toRingEquiv.symm
theorem numberField_fieldRange_algHom {K : Type} [Field K] [NumberField K] (g : K →ₐ[ℚ] Qb) : NumberField g.fieldRange :=
  NumberField.of_ringEquiv K _ (AlgEquiv.ofInjectiveField g).toRingEquiv
def emb {K : Type} [Field K] [NumberField K] {k : Fld} (σ : k ≃+* K) : K →ₐ[ℚ] Qb :=
  (k.val.toRingHom.comp σ.symm.toRingHom).toRatAlgHom
theorem fieldRange_emb_eq {K : Type} [Field K] [NumberField K] {k : Fld} (σ : k ≃+* K) : (emb σ).fieldRange = k := by
  ext x; constructor
  · rintro ⟨y, rfl⟩; exact (σ.symm y).2
  · intro h; exact ⟨σ ⟨x, h⟩, by simp [emb]⟩
theorem frame_admissible_of_prime_galois (Y : CuspidalityCriterionFrame 𝒞) : _root_.TransferCuspidality.Ext fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime → AdM 𝒞 F → AdM 𝒞 K := by
  intro F K _ _ _ _ _ G p a k _ σ
  have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have st := RamanujanSelberg.ClauseTransportFieldIso.solStep (_root_.SolubleTowers.InductionAlongTowers.sol_prime p) (emb σ)
  haveI := numberField_fieldRange_algHom ((emb σ).comp (algebraMap F K).toRatAlgHom)
  obtain ⟨n, t⟩ := _root_.SolubleTowers.twF.2.1 _ _ inferInstance st
  rw [← fieldRange_emb_eq σ]
  exact Y.up _ _ n (mem_class_fieldRange_of_models _ a) t
theorem frame_admissible_compositum (Y : CuspidalityCriterionFrame 𝒞) : _root_.TransferCuspidality.Ext fun F K _ _ _ _ _ => AdM 𝒞 K → ∀ (M : Type) [Field M] [NumberField M] [Algebra F M]
    (i j : K →ₐ[F] M), i.fieldRange ⊔ j.fieldRange = ⊤ → AdM 𝒞 M := by
  intro F K _ _ _ _ _ a M _ _ _ i j e m _ σ
  let g₁ : K →ₐ[ℚ] Qb := (emb σ).comp i.toRingHom.toRatAlgHom
  let g₂ : K →ₐ[ℚ] Qb := (emb σ).comp j.toRingHom.toRatAlgHom
  haveI := numberField_fieldRange_algHom g₁
  haveI := numberField_fieldRange_algHom g₂
  have J := Y.join _ _ (mem_class_fieldRange_of_models g₁ a) (mem_class_fieldRange_of_models g₂ a)
  have E : g₁.fieldRange ⊔ g₂.fieldRange = m := by
    rw [← fieldRange_emb_eq σ]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨x, rfl⟩; exact ⟨i x, rfl⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨j x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      let S : IntermediateField F M := ((g₁.fieldRange ⊔ g₂.fieldRange).toSubfield.comap (emb σ).toRingHom).toIntermediateField
        fun y => (le_sup_left : g₁.fieldRange ≤ _) ⟨algebraMap F K y, congrArg (emb σ) (i.commutes y)⟩
      have : (⊤ : IntermediateField F M) ≤ S := e ▸ sup_le
        (by rintro _ ⟨y, rfl⟩; exact (le_sup_left : g₁.fieldRange ≤ _) ⟨y, rfl⟩)
        (by rintro _ ⟨y, rfl⟩; exact (le_sup_right : g₂.fieldRange ≤ _) ⟨y, rfl⟩)
      exact this (IntermediateField.mem_top (x := x))
  exact E ▸ J
theorem number_field_class_frame_of_criterion_frame (Y : CuspidalityCriterionFrame 𝒞) : @NumberFieldClassFrame (cl 𝒞) :=
  @NumberFieldClassFrame.mk (cl 𝒞) Y.up Y.cm Q.aCa Q.infAa fun k _ a => let ⟨_, _, h, t⟩ := Y.tp k a; _root_.SolubleTowers.NonUnitaryCyclicLifts.weak_tensor_of_tensor _root_.SolubleTowers.M.I h t
theorem tempered_at_spherical_ofUnitaryCusp (H : _root_.AdmissibleField.Prerequisites₂) {K : Fld} [NumberField K] {σ : UC K} (T : TotallyRealAndCMFunctoriality.Tempered σ) {v} (s : SphI {TotallyRealFunctoriality.ofUnitaryCusp σ} v) :
    CMBaseChange.Tp {TotallyRealFunctoriality.ofUnitaryCusp σ} v := ((H.smf H.Z).2 K (TotallyRealFunctoriality.ofUnitaryCusp σ) v σ.2.2).2.2.2 (s _ (Multiset.mem_singleton_self _)) |>.1 (T.1 v)
theorem second_assembled_auxiliary_statement (H : _root_.AdmissibleField.Prerequisites₂) (Y : CuspidalityCriterionFrame 𝒞) : @AdmissibleClasses.P.SO.SolubleSphericalTemperedness (cl 𝒞) := by
  intro K _ X a uX tX v s
  refine ⟨s, fun α m => ?_⟩
  obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
  have t := tempered_at_spherical_ofUnitaryCusp H (Y.t4 K a ⟨ρ.1, ρ.2, uX ρ mρ⟩ (_root_.SolubleTowers.AlmostEverywhereTempered.tempered_ae_of_mem mρ tX)) (v := v) (isobaric_spherical_singleton_iff.2 (s ρ mρ))
  exact t.2 α (by rw [isobaric_satake_singleton]; exact m)
theorem cuspidalityCriteria_of_models_mem_class (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (Y : CuspidalityCriterionFrame 𝒞) (kd : MainClauseHypotheses 𝒞) :
    AutomorphicRepresentation.Par.CuspidalityCriteriaOverClass fun K _ => AdM 𝒞 K := by
  letI := cl 𝒞
  haveI := number_field_class_frame_of_criterion_frame Y
  have md : Mod AdmissibleFieldClass.IsAdmissible₃ AdmissibleFieldClass.A := fun k _ K _ _ σ a => a k σ
  have H := _root_.AdmissibleField.prerequisites_holds hG
  haveI : ClassCuspidalityHypotheses := ⟨md, fun k g d => _root_.AutomorphicRepComparison.ClausesOverClass.clauses0 k g d md, frame_admissible_of_prime_galois Y, frame_admissible_compositum Y, AdmissibleClasses.P.SO.M.infta⟩
  have e2 := fun (K : Type) [Field K] [NumberField K] => H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K
  have c2 : AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleSecondCondition := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    exact (e2 K).1 ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s).1 (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.r2_fld H (second_assembled_auxiliary_statement H Y) AdmissibleClasses.P.SO.M.infta (a k s) (Y.tensorSpherical k (a k s))))
  have c4 : ∀ (K : Type) [Field K] [NumberField K], AdM 𝒞 K → RamanujanSelberg.SymmetricPowerLifts K := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    refine (e2 K).2.2.1 ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s).2.2.2 (AdmissibleClasses.P.SO.SolubleCaseSeventhAuxiliary.r4_fld H.I H.automorphicTransferInputs_holds H.plD H.c4 AdmissibleClasses.P.SO.M.infta (a k s)
      (NumberFieldClassFrame.tpw k (a k s)) fun f u v sp => ?_))
    exact tempered_at_spherical_ofUnitaryCusp H (kd.c67 k (a k s) ⟨⟨2, f⟩, two_pos, u⟩ (.inl (by show 2 ≤ 6; omega))) (isobaric_spherical_singleton_iff.2 sp)
  have trf : AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleTransfers₂ := ⟨fun F _ _ a => ⟨fun f f' t => by
      obtain ⟨S, h1, h2, h3⟩ := c2 F a f f'
      exact ⟨S, h1, (h3 (.inl t)).1, h2, (h3 (.inl t)).2⟩, c4 F a, fun f n u => by
      have b := (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.endRam H kd md F a f (.inl n)).2.2.2.1
      exact u.mono fun v ⟨c, s⟩ => ⟨c, s, b v c s⟩⟩, fun K K' _ _ _ _ _ g => by
    obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -⟩ := H.model₂ K K'
    obtain ⟨hA, hB⟩ := AdmissibleClasses.P.SO.InfinityTypeLifts.weakBaseChange_infinitesimal_and_satake_pow H.I H.Z H.ws H.syA H.qe H.cmp AdmissibleClasses.P.SO.twF AdmissibleClasses.P.SO.M.arthur_clozel_induction_baseChange AdmissibleClasses.P.SO.M.infinitesimal_character_cyclic_lifts_holds H.inftc ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
      Y.mix hle (g.1 k s) (g.2 k' σ)
    obtain ⟨t1, t6⟩ := H.automorphicTransferInputs_holds.t16 H.automorphicTransferInputs_holds.tr k k' K K' s σ hc
    have e := (e2 K).2.2.2.2.2 K'
    exact ⟨e.1 (t1 (_root_.SolubleTowers.SolubleClosureModels.r1 H.I H.wXa H.plD hle hi hA)), e.2 (t6 (_root_.SolubleTowers.SolubleClosureModels.r6 H.plD hle hi hB))⟩⟩
  have sa : AdmissibleClasses.P.CuspidalityCriteria₃.StrongArtinSolvableImage := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    refine H.ab K k s (fun n r => _root_.SolubleTowers.Sol r) _ (fun N ρ θ Φ r hΦ hr hs => ?_) (fun n r hf hi hs => ?_)
    · have : Group.IsSolvable ρ.range := hs
      exact _root_.SolubleTowers.E5.sol_quot r.ker (ρ.rangeRestrict.comp Φ.toMonoidHom) fun g => by
        rw [MonoidHom.mem_ker, _root_.SolubleTowers.E5.ker_iff ρ Φ r hr g]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · obtain ⟨A, mA⟩ := AdmissibleClasses.P.SO.M.solubleArtinOverTower_holds k n r (a k s) hf hs
      have c : _root_.SolubleTowers.Chf k (WeilDeligneTheory.ch r) := ⟨n, r, hf, fun g => _root_.SolubleTowers.SolubleArtinAutomorphy.e0 _ g⟩
      obtain ⟨π, hπ⟩ := H.v1 k (WeilDeligneTheory.ch r) ⟨n, r, hf, hi, fun g => _root_.SolubleTowers.SolubleArtinAutomorphy.e0 _ g⟩ ((H.vg k).2.2.1 A _ c mA)
      exact ⟨π, hπ, AdmissibleClasses.P.SO.M.infinitesimalCharacter_zero_holds k n r _ hf hπ (.inl ⟨a k s, hs⟩)⟩
  have b : AdmissibleClasses.P.SO.BaseChange := fun K K' _ _ _ _ _ _ => CyclicBaseChange.C.endAny Q.arthur_clozel_induction_baseChange K K'
  have m := AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂.mainOf trf c2 (AdmissibleClasses.P.CuspidalityCriteria₃.tensorProductRepresentative_holds hG) b
  exact AdmissibleClasses.P.CuspidalityCriteria₃.R.mainOf (_root_.AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) kd (LocalCorrespondence.llc_of_GA1 hG) trf b m (AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂.extraOf trf m b sa (ClosedImplications.AuxiliaryAutomorphy.main hG))
theorem mainCusp (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (Y : CuspidalityCriterionFrame 𝒞) (kd : MainClauseHypotheses 𝒞)
    {Ad : ∀ (K : Type) [Field K], Prop} (md : Mod Ad 𝒞) : AutomorphicRepresentation.Par.CuspidalityCriteriaOverClass Ad :=
  have c := cuspidalityCriteria_of_models_mem_class hG Y kd
  have u : ∀ (K : Type) [Field K] [NumberField K], Ad K → AdM 𝒞 K := fun K _ _ a k _ σ => md k K σ a
  ⟨c.1, fun a ε rec h F _ _ => ⟨(c.2 a ε rec h F).1, fun hF =>
    have d := (c.2 a ε rec h F).2 (u F hF)
    ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, fun K _ _ _ hK => d.2.2.2.2.2 K (u K hK)⟩⟩⟩
theorem cuspidalityCriterionFrame_admissible (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (j : ∀ (k k' : Fld) [NumberField k] [NumberField k'], _root_.SolubleTowers.Adm k → _root_.SolubleTowers.Adm k' → _root_.SolubleTowers.Adm (k ⊔ k')) :
    CuspidalityCriterionFrame _root_.SolubleTowers.Adm :=
  have H := _root_.AdmissibleField.prerequisites_holds hG
  ⟨fun k _ => (H.twF.2.2.2.2.2.1 k).1, fun k K _ n a t => (H.twF.1 n k K t).2.2.2.2.2 inferInstance a, j,
    fun K _ ⟨F, L, _, t, a, b, s⟩ => ⟨F, inferInstance, a, H.second_assembled_auxiliary_statement F K a t ⟨a, L, b, s⟩⟩, H.t4A,
    fun K K' _ _ h a a' => H.mx K K' (_root_.AdmissibleField.mixAdm H.twF K K' h a a'),
    fun K _ a => _root_.AdmissibleField.AdmissibleFieldTransfers.tenSp H K a (_root_.AdmissibleField.AdmissibleFieldTransfers.dominance H K a)⟩
end AdmissibleClasses.P.Y

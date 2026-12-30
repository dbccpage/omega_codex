import Gln.Functoriality.AdmissibleClasses.ExactLayer.TensorProducts
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField Filter
open scoped Classical
open AdmissibleField AdmissibleField.FinitePlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open CyclicBaseChange.InfiniteExponentShift (one_unit finiteExponents_ne_zero finiteExponents_eq_unitaryPart_shift)
namespace AdmissibleClasses.P.ExactLifts₂.FinitePlaceExponents
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
variable {k : Fld} [NumberField k]
theorem cuspidalSupport_tensor₃ (H : _root_.AdmissibleField.Prerequisites₂) (T : In.T3A) (ad : SO.Adm k) (v : AutomorphicTensorProduct.Pl k) (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (W : IsWeakTensorProduct₂ X Z B) : SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) =
      SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI (ptV k v) X) (LocalLanglandsCorrespondence.parI (ptV k v) Z)) := by
  have w := congrFun (T k ad X Z B uX uZ W) (ptV k v).P
  have r := H.recS H.Z (ptV k v)
  rw [Pi.mul_apply, weilSystem_apply_place_eq, weilSystem_apply_place_eq, weilSystem_apply_place_eq] at w
  refine ((r.2 _ _).1).1 (w.trans ?_)
  exact ((r.2 _ _).2.1).symm
theorem finiteExponent_weakTensor_eq_add_add_int (H : _root_.AdmissibleField.Prerequisites₂) (T : In.T3A) (ad : SO.Adm k) (v : AutomorphicTensorProduct.Pl k) (π ρ : CF k) (B : Isob k) (uπ : π.f.Unitary)
    (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ CyclicBaseChange.exF v σ) :
    ∃ a ∈ CyclicBaseChange.exF v π, ∃ b ∈ CyclicBaseChange.exF v ρ, ∃ m : ℤ, e = a + b + m := by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  have L := LocalCoefficients.wlf.laws (ptV k v)
  have t := cuspidalSupport_tensor₃ H T ad v {π} {ρ} B (one_unit uπ) (one_unit uρ) W
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [L.supTensor, s1, s2] at t
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k v)) B fun π => π.f.par (ptV k v)
  have m1 : c ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) = _ from e0) ▸ Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [t] at m1
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨b, hb, m3⟩ := Multiset.mem_bind.1 m2
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m3
  exact ⟨a.2, Multiset.mem_map_of_mem _ ha, b.2, Multiset.mem_map_of_mem _ hb, 0, by simp⟩
end AdmissibleClasses.P.ExactLifts₂.FinitePlaceExponents
end
section
open AdmissibleField
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem finiteExponentInvariant_admissible (H : _root_.AdmissibleField.Prerequisites₂) (T : In.T3A) : In.FiniteExponentInvariantAdmissible := fun _ _ ad v =>
  ⟨CyclicBaseChange.InfiniteExponentShift.finiteExponents_ne_zero H.Z v, CyclicBaseChange.InfiniteExponentShift.finiteExponents_eq_unitaryPart_shift H.Z v, fun π ρ B uπ uρ W σ hσ e he =>
    FinitePlaceExponents.finiteExponent_weakTensor_eq_add_add_int H T ad v π ρ B uπ uρ W σ hσ e he⟩
theorem hasGoodPlaces_holds (H : _root_.AdmissibleField.Prerequisites₂) : In.HasGoodPlaces₃ := fun K _ ad => by
  obtain ⟨F, _, h, t⟩ := ftp ad
  exact ⟨_, FinitePlaceExponents.gt_of H.I h t⟩
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField Filter
open scoped Classical
open AdmissibleField AdmissibleField.FinitePlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (ofUnitaryCusp)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open CyclicBaseChange.RamanujanGL6 CyclicBaseChange.RamanujanGL6.CuspFormSystem CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem exists_baseChange_totallyComplex (H : _root_.AdmissibleField.Prerequisites₂) {K : Fld} [NumberField K] (ad : SO.Adm K) : ∃ (L : Fld) (_ : NumberField L) (_ : IsTotallyComplex L) (h : K ≤ L),
    SO.Adm L ∧ ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A' : Isob L, AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
      ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨k, L, _, _, _, -, -, h, aL, -, tc⟩ := fields ad
  exact ⟨L, inferInstance, tc, h, aL, E.AdmissibleFieldClauses.ewB H h (exact_induction_and_baseChange_of_admissible h ad aL).1 (exact_induction_and_baseChange_of_admissible h ad aL).2⟩
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem exists_heckeCharacter_ramified_outside (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {L : Fld} [NumberField L] [IsTotallyComplex L] (S : Finset (AutomorphicTensorProduct.Pl L)) :
    ∃ (η : Hecke L) (p : AutomorphicTensorProduct.Pl L), CyclicBaseChange.SymSquareTwistedExteriorOrders.SymExtSquareOrders η ∧ UH η ∧ p ∉ S ∧ ¬ η.Unr p := by
  obtain ⟨E, _, s, σ, χ, -, C, -, H⟩ := _root_.SolubleTowers.M.qe L (S.image (und (rationals_le L)))
  obtain ⟨n, p, hp, hr⟩ := H L le_rfl
  obtain ⟨_, -⟩ := _root_.SolubleTowers.twF.2.2.2.2.2.2 L E
  obtain ⟨t, τ, -, C'⟩ := (_root_.SolubleTowers.cmp Q0 E 2 s σ χ C Nat.prime_two L (L ⊔ E : Fld) (rationals_le L) rfl).resolve_left n
  exact ⟨_, p, CyclicBaseChange.SymSquareTwistedExteriorOrders.symExtSquareOrders_of_asai (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.SymSquareTwistedExteriorOrders.asF hG) C'
    (AdmissibleClasses.Q.aCa L _ 2 t τ _ C' Nat.prime_two trivial).2.1, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C' Nat.prime_two,
    fun m => hp (Finset.mem_image_of_mem _ m), hr⟩
theorem k67 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (H : _root_.AdmissibleField.Prerequisites₂) : MainClausesAdmissible := fun K _ ad π hyp => by
  obtain ⟨L, _, _, h, aL, bc⟩ := exists_baseChange_totallyComplex H ad
  obtain ⟨g, t⟩ := hasGoodPlaces_holds H L aL
  refine ft4 K ad π (CyclicBaseChange.SymSquareTwistedExteriorOrders.tempered_almost_everywhere H.I CyclicBaseChange.A.dual_cusp_form_properties CyclicBaseChange.RamanujanGL6.c6 CyclicBaseChange.RamanujanGL6.c7 ⟨L, inferInstance, h,
    CyclicBaseChange.SymSquareTwistedExteriorOrders.unitaryPairLiesInSystem_of_symExtSquareOrders H.I (CyclicBaseChange.RamanujanGL6.rankinSelbergRegularity_holds H.I) H.sh0 H.sh t (exists_heckeCharacter_ramified_outside hG), fun A u => ?_⟩ π hyp)
  obtain ⟨A', u', r, -, b⟩ := bc A u
  exact ⟨A', u', r, (SolubleTowers.Tc.eventually_placeBelow₂ h (ev_sph H.I A)).mono fun w s => (b w s).2⟩
theorem tpAll (H : _root_.AdmissibleField.Prerequisites₂) : SphericalTemperedOfAlmostEverywhere := fun K _ ad X uX tX v sX => by
  refine ⟨sX, fun α hα => ?_⟩
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 hα
  have T := ft4 K ad ⟨π.1, π.2, uX π hπ⟩ (WeakLiftExact.temperedAE_singleton_of_mem₂ tX hπ)
  have t : CMBaseChange.Tp {π} v := (((H.smf H.Z).2 K π v (uX π hπ)).2.2.2 (sX π hπ)).1 (T.1 v)
  exact t.2 α (by simpa [satI] using m)
end AdmissibleClasses.P.ExactLifts₂
end
section
open AdmissibleField
open TotallyRealFunctoriality (ofUnitaryCusp)
open CharactersWithLocalConditions AutomorphicTensorProduct
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem temperedOfCongruentExponents_holds (H : _root_.AdmissibleField.Prerequisites₂) (C : In.CongruenceClassTemperedness) (G : In.HasGoodPlaces₃) (F : In.FiniteExponentInvariantAdmissible) (Iv : In.ArchimedeanExponentInvariant) : In.TemperedOfCongruentExponents := fun K _ ad π hyp => by
  rcases hyp with ⟨v, c⟩ | ⟨τ, c⟩
  · obtain ⟨g, t⟩ := G K ad
    exact ft4 K ad π ((C K g t (CyclicBaseChange.exF v) (F K ad v) (ofUnitaryCusp π) π.2.2).1 c)
  · obtain ⟨L, _, _, h, adL, sc⟩ := exists_baseChange_totallyComplex H ad
    have u1 : AutomorphicTensorProduct.Unit ({ofUnitaryCusp π} : Isob K) := CyclicBaseChange.InfiniteExponentShift.one_unit π.2.2
    obtain ⟨A', uA, -, eI, b⟩ := sc _ u1
    have W : WBC h {ofUnitaryCusp π} A' := (SolubleTowers.Tc.eventually_placeBelow₂ h (CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven.ev_sph H.I _)).mono fun w s => (b w s).2
    obtain ⟨φ', e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb h τ
    have sub : ∀ σ ∈ A', ∀ a ∈ CyclicBaseChange.exI φ' σ, a ∈ CyclicBaseChange.exI τ (ofUnitaryCusp π) := fun σ hσ a ha => by
      have E := eI φ'
      rw [e] at E
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
      have m : p ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ' := Multiset.mem_bind.2 ⟨σ, hσ, hp⟩
      rw [E] at m
      have m' : p ∈ (ofUnitaryCusp π).f.inf τ := by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using m
      exact Multiset.mem_map_of_mem _ m'
    obtain ⟨g, t⟩ := G L adL
    exact ft4 K ad π (FinitePlaceExponents.down H.I h W fun σ m =>
      (C L g t (CyclicBaseChange.exI φ') (Iv L φ') σ (uA σ m)).1 fun a ha b hb => c a (sub σ m a ha) b (sub σ m b hb))
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.ComplexSymmetricPowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open TotallyRealFunctoriality.SymmetricPowerRankTwo TotallyRealFunctoriality.CentralCharacterParameters
open AdmissibleField.In
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
section
variable {K : Fld} [NumberField K]
theorem symAll (H : _root_.AdmissibleField.Prerequisites₂) (k67 : MainClausesAdmissible) (E : Exact) (a : SO.Adm K) (f : Cusp K (Fin 2)) (hn : 0 < 2) (u : f.Unitary) :
    ∃ V : ℕ → AutomorphicTensorProduct.Isob K, (∀ j, AutomorphicTensorProduct.Unit (V j)) ∧
      (∀ j, ∀ᶠ v in cofinite, ∀ x y, sat (f.loc v) = {x, y} → satI (V j) v = TensorProductLocalParameters.hsym x y j) ∧
      ∀ j, (∀ v, IsSymPowerFinitePlace (ptV K v) j (f.par (ptV K v)) (LocalLanglandsCorrespondence.parI (ptV K v) (V j))) ∧
        (∀ w, IsSymPowerRealPlace j (f.parR w) (realParameterOfSum (V j) w)) ∧ ∀ w, IsSymC j (f.parC w) (coI (V j) w) := by
  let π : UC K := ⟨⟨2, f⟩, hn, u⟩
  let ω : Hecke K := CMBaseChange.om (cf f two_pos)
  have hω : f.IsCC ω := f.exists_cc.choose_spec
  have uω : ω.cusp.Unitary := TotallyRealAndCMFunctoriality.cc_unitary u hω
  let Ω : UC K := ⟨⟨1, ω.cusp⟩, one_pos, uω⟩
  have tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := temperedAE_of_tempered H (k67 K a π (.inl (by show 2 ≤ 6; omega)))
  have tΩ : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp Ω} := temperedAE_of_tempered H (k67 K a Ω (.inl (by show 1 ≤ 6; omega)))
  have uP : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uW : AutomorphicTensorProduct.Unit {ofUnitaryCusp Ω} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp Ω
  have t := weakTensorProducts_of_admissible H a
  obtain ⟨V, V0, V1, hV⟩ := H.c4 K f t u fun v s => tpAll H K a {ofUnitaryCusp π} uP tπ v (isobaric_spherical_singleton_iff.2 s)
  have uV : ∀ j, AutomorphicTensorProduct.Unit (V j) := fun j => (hV j).1
  have sV : ∀ j v x y, (f.loc v).Sph → sat (f.loc v) = {x, y} → satI (V j) v = TensorProductLocalParameters.hsym x y j :=
    fun j v x y s e => ((hV j).2.2 v x y s e).2
  have AE := TotallyRealFunctoriality.ae_pair H.I u
  have R : ∀ k, (∀ v, tenP (f.par (ptV K v)) (LocalLanglandsCorrespondence.parI (ptV K v) (V (k + 1))) =
      LocalLanglandsCorrespondence.parI (ptV K v) (V (k + 2)) + tenP (LocalLanglandsCorrespondence.parI (ptV K v) (V k)) (ω.cusp.par (ptV K v))) ∧
      (∀ w, TotallyRealAndCMFunctoriality.RealParameterComparison.tn (f.parR w) (realParameterOfSum (V (k + 1)) w) = realParameterOfSum (V (k + 2)) w + TotallyRealAndCMFunctoriality.RealParameterComparison.tn (realParameterOfSum (V k) w) (ω.cusp.parR w)) ∧
      ∀ w, tenC (f.parC w) (coI (V (k + 1)) w) = coI (V (k + 2)) w + tenC (coI (V k) w) (ω.cusp.parC w) := fun k => by
    obtain ⟨B, uB, w⟩ := t {ofUnitaryCusp π} (V (k + 1)) uP (uV _) tπ
    obtain ⟨B', uB', w'⟩ := t {ofUnitaryCusp Ω} (V k) uW (uV _) tΩ
    obtain ⟨-, i⟩ := (E.2 K a _ _ B uP (uV _) w).2 (.inl tπ)
    obtain ⟨-, i'⟩ := (E.2 K a _ _ B' uW (uV _) w').2 (.inl tΩ)
    rw [WeakLiftExact.fam_one] at i i'
    have e : B = V (k + 2) + B' := H.I.smo K _ _ uB (fun ρ m => (Multiset.mem_add.1 m).elim (uV _ ρ) (uB' ρ)) (by
      filter_upwards [AE, w, w'] with v h1 b1 b2
      obtain ⟨s0, x, y, t, hab, -, -, -, -, -, hw⟩ := h1
      rw [b1, show satI (V (k + 2) + B') v = satI (V (k + 2)) v + satI B' v from Multiset.add_bind _ _ _, b2,
        sV k v x y s0 hab, sV (k + 1) v x y s0 hab, sV (k + 2) v x y s0 hab, isobaric_satake_singleton, isobaric_satake_singleton]
      show tens (sat (f.loc v)) _ = _ + tens (sat (ω.cusp.loc v)) _
      rw [hab, hw, CMBaseChange.clebschGordan_tens_hsym]
      simp [tens, mul_comm])
    rw [e] at i
    refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
    · exact (i.1 v).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.1 v).trans (TotallyRealFunctoriality.tensorParameter_comm _ _ _))))
    · exact (i.2.1 w).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.2.1 w).trans (laws_real.tensorComm₂ _ _))))
    · exact (i.2.2 w).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.2.2 w).trans (WeakLiftExact.complexTensor_comm _ _))))
  have B := bas H.Z
  refine ⟨V, uV, fun j => ?_, fun j => ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩⟩
  · filter_upwards [AE] with v h x y e
    exact sV j v x y h.1 e
  · refine TotallyRealAndCMFunctoriality.isSymPowerFinitePlace_of_recurrence (ptV K v) _ _ (fun k => LocalLanglandsCorrespondence.parI (ptV K v) (V k)) ((LocalCoefficients.Det.parOps H.Z _ (ptV K v) f).2.2.2.2.1)
      (cc_det' H.Z (ptV K v) f hω) ?_ ?_ (fun k => (R k).1 v) j
    · show LocalLanglandsCorrespondence.parI (ptV K v) (V 0) = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_par' H.Z (ptV K v))
    · show LocalLanglandsCorrespondence.parI (ptV K v) (V 1) = _
      rw [V1]
      exact TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v π
  · refine TotallyRealAndCMFunctoriality.real_symPower_of_recurrence (f.parR w) (ω.cusp.parR w) (fun k => realParameterOfSum (V k) w) (parR_dim (((B.locInf _ _ f).1 w).1 _ |>.2 rfl))
      (parR_dim (((B.locInf _ _ ω.cusp).1 w).1 _ |>.2 rfl)) ?_ (TotallyRealAndCMFunctoriality.cc_sign B f hω _) ?_ ?_ (fun k => (R k).2.1 w) j
    · have := tw_parR B f.dual ω w
      rw [TotallyRealFunctoriality.dual_tw H.I u, ((B.locInf _ _ f).1 w).2.1] at this
      exact this.symm
    · show realParameterOfSum (V 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_parR B w)
    · show realParameterOfSum (V 1) w = _
      rw [V1]
      exact TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp π w
  · obtain ⟨p, q, e1, e2⟩ := exists_complexParameter_pair_central B.locInf f hω w
    refine ⟨p, q, e1, sym_uniq p q (fun k => coI (V k) w) ?_ ?_ (fun k => ?_) j⟩
    · show coI (V 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (complexParameter_trivial_hecke w)
    · show coI (V 1) w = _
      rw [V1]
      exact (Multiset.singleton_bind _ _).trans e1
    · have := (R k).2.2 w
      rwa [e1, e2] at this
end
theorem exSym (H : _root_.AdmissibleField.Prerequisites₂) (k67 : MainClausesAdmissible) (E : Exact) : ExSym := by
  intro K _ a π j S hπ uS ev
  obtain ⟨⟨n, f⟩, hn, u⟩ := π
  obtain rfl : n = 2 := hπ
  obtain ⟨V, uV, sV, R⟩ := symAll H k67 E a f hn u
  have e : S = V j := H.I.smo K _ _ uS (uV j) (by
    filter_upwards [ev, sV j, TotallyRealFunctoriality.ae_pair H.I u] with v h1 h2 h3
    obtain ⟨-, x, y, -, hab, -⟩ := h3
    rw [h1 x y (by rw [isobaric_satake_singleton]; exact hab), h2 x y hab])
  subst e
  exact R j
theorem symmetricPowerClause_holds (H : _root_.AdmissibleField.Prerequisites₂) (k67 : MainClausesAdmissible) (E : Exact) : SymmetricPowerClause₂ := by
  intro K _ a π hπ j
  obtain ⟨⟨n, f⟩, hn, u⟩ := π
  obtain rfl : n = 2 := hπ
  obtain ⟨V, uV, -, R⟩ := symAll H k67 E a f hn u
  obtain ⟨S, -, us, e⟩ := WeakLiftExact.exists_isobaric_rec_eq_family H (V j)
  refine ⟨S, us (uV j), ?_⟩
  rw [e]
  exact R j
end AdmissibleClasses.P.ExactLifts₂
end

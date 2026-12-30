import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PrescribedNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke incl)
open AutomorphicTensorProduct (sat satI und fd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount RamifiedTwistIsobaric ConjugateSelfDualLift
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section
variable {k : Fld} [NumberField k] {N : ℕ}
theorem sph_tw (I : AutomorphicTensorProduct.In) {π : Cusp k (Fin N)} (hN : 0 < N) (hu : π.Unitary) {v : AutomorphicTensorProduct.Pl k} (hs : (π.loc v).Sph)
    {θ : Hecke k} (hθ : θ.Unr v) : ((π.tw θ).loc v).Sph ∧ sat ((π.tw θ).loc v) = (sat (π.loc v)).map (· * (θ.loc v (SymplecticTransfer.unif v) : ℂ)) := by
  obtain ⟨y, hy⟩ := Ai.unr_nu (v := v) (χ := lch θ v) hθ
  obtain ⟨Z, h1, h2, h3⟩ := BaseChangeAndInduction.UnitarityOfLifts.exists_satake_exponents_lt_half I.glob I.exp π hN hu v hs
  obtain ⟨-, -, -, hdm, -, -, -, h8, -⟩ := I.glob k N π v hN
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := I.glob k N (π.tw θ) v hN
  have hsupp : supp (localComponentClass (π.tw θ) v) = (Z.map (· + y)).map fun z => ch (nu _ z) := by
    rw [(h8 θ).1, hy, supp_tw (nu_cont y) (by rw [hdm]; exact hN), h2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, twist_charClass, ← nu_add, add_comm]
  obtain ⟨hs', -⟩ := h11 _ hsupp (BaseChangeAndInduction.UnitarityOfLifts.spread Z h3 _ fun z z' => Or.inl (by ring_nf))
  exact ⟨hs', BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π hN θ hs hs'⟩
theorem chi_unr (I : AutomorphicTensorProduct.In) {π : Cusp k (Fin N)} (hN : 0 < N) (hu : π.Unitary) {χ : Hecke k} (hd : π.dual.tw χ = π) {v : AutomorphicTensorProduct.Pl k}
    (hs : (π.loc v).Sph) : χ.Unr v ∧ (sat (π.loc v)).map (fun z => (χ.loc v (SymplecticTransfer.unif v) : ℂ) * z⁻¹) = sat (π.loc v) := by
  obtain ⟨Z, h1, h2, h3⟩ := BaseChangeAndInduction.UnitarityOfLifts.exists_satake_exponents_lt_half I.glob I.exp π hN hu v hs
  obtain ⟨-, -, -, hdm, -, h6, -⟩ := I.glob k N π v hN
  obtain ⟨-, -, -, hdm', -, -, -, h8, -⟩ := I.glob k N π.dual v hN
  have e0 : localComponentClass π v = tw (lch χ v) (mirrorClass (localComponentClass π v)) := by
    conv_lhs => rw [← hd, (h8 χ).1, h6]
  have e1 : supp (localComponentClass π v) = (supp (mirrorClass (localComponentClass π v))).map (tw (lch χ v)) := by
    conv_lhs => rw [e0]
    exact supp_tw (continuous_heckeChar_localChar χ v) (by rw [← h6, hdm']; exact hN)
  have hne : Z ≠ 0 := fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.supp_ne I.glob π v hN (by rw [h2, h0]; rfl)
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  rw [support_classDual (by rw [hdm]; exact hN), h2, Multiset.map_map, Multiset.map_map] at e1
  have hm : ((tw (lch χ v)) ∘ (mirrorClass ∘ fun z => ch (nu (ptV k v) z))) z ∈ Z.map fun z => ch (nu (ptV k v) z) := by
    rw [e1]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨z', -, hz'⟩ := Multiset.mem_map.1 hm
  simp only [Function.comp, classDual_character, twist_charClass] at hz'
  have e3 := charClass_injective hz'
  refine ⟨fun x hx => ?_, ?_⟩
  · have a1 := BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z x hx
    have a2 := BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z' x hx
    have t : nu (ptV k v) z' x = lch χ v x * (nu (ptV k v) z x)⁻¹ := congrArg (fun f => f x) e3
    rw [a1, a2, inv_one, mul_one] at t
    exact t.symm
  · obtain ⟨ds, dd⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π hN hu v hs
    have ts := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π.dual hN χ ds (by rw [hd]; exact hs)
    rw [hd, dd, Multiset.map_map] at ts
    exact (Multiset.map_congr rfl fun z _ => mul_comm _ _).trans ts.symm
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] {N : ℕ}
theorem inf_lift (r : TotallyRealFunctoriality.ReRes) (h : k ≤ k') (hN : 0 < N) {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (un : π.Unitary) (un' : π'.Unitary)
    (wb : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (φ : k' →+* ℂ) : π'.inf φ = π.inf (φ.comp (incl h)) := by
  have rv := IsTotallyReal.isReal (K := k) (InfinitePlace.mk (φ.comp (incl h)))
  have cw : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
  have nr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 cw
  have e := (r k k' h {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} (.inr inferInstance) (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un)
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un') wb).2 ⟨_, rv⟩ ⟨_, cw⟩ (InfinitePlace.comap_mk _ _)
  simp only [TotallyRealFunctoriality.coI, TotallyRealFunctoriality.realParameterOfSum, Multiset.singleton_bind] at e
  have e' : π'.parC ⟨_, cw⟩ = restrictRealParameterToComplex (π.parR ⟨_, rv⟩) := e
  rw [Cusp.inf, dif_neg nr, Cusp.inf, dif_pos rv]
  split_ifs
  · rw [e']
  · rw [e', AutomorphicRepresentationsGL.ArchimedeanBaseChange.antiholomorphicExponents_restrict]
theorem exists_baseChange_lift_of_ramified {s σ η} (C : CycExt k k' 2 s σ η) (hN : 0 < N) {P : Cusp k (Fin N)} (un : P.Unitary)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.Unitary ∧ AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} ∧ (∀ φ, P'.inf φ = P.inf (φ.comp (incl C.le))) ∧
      ∀ w, (P.loc (und C.le w)).Sph → (P'.loc w).Sph ∧ sat (P'.loc w) = (sat (P.loc (und C.le w))).map (· ^ fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inl inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  refine ⟨τ, un', W', inf_lift CyclicBaseChange.T.reRes C.le hN un un' W', fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inl inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
theorem th_conj (h : k ≤ k') {χ : Hecke k} {θ : Hecke k'} (hθ : ∀ x, θ.χ x * θ.χ (UnramifiedReciprocity.cI k' x) * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x = 1) :
    ∀ᶠ w in cofinite, (θ.loc w (SymplecticTransfer.unif w) : ℂ) * (θ.loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂ) * ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) = 1 := by
  have inj : Function.Injective (cP : AutomorphicTensorProduct.Pl k' → AutomorphicTensorProduct.Pl k') := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  filter_upwards [inj.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae θ)] with w u
  set y := Units.map (UnitaryLift.cL (rfl : cP w = cP w)).toMonoidHom (SymplecticTransfer.unif w) with hy
  have n1 : ‖(y : Fv k' (cP w))‖ = ‖(SymplecticTransfer.unif w).val‖ := UnitaryLift.norm_cL rfl _
  have nm : ‖(SymplecticTransfer.unif (cP w) * y⁻¹).val‖ = 1 := by
    have q0 : (SymplecticTransfer.qv (cP w) : ℝ) ≠ 0 := (by have := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ (cP w); linarith)
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, n1, SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅]
    rw [UnitaryLift.residueCard_conjPlace₅] at q0
    field_simp
  have e := u _ nm
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  have R := hθ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))
  rw [UnramifiedReciprocity.ideleConj_localIdele, ← Hecke.loc_apply, ← Hecke.loc_apply, ← Hecke.loc_apply, ← e] at R
  have R2 := congrArg Units.val R
  simpa only [Units.val_mul, Units.val_one] using R2
theorem s12 (I : AutomorphicTensorProduct.In) (h : k ≤ k') (hN : 0 < N) {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} (un : P.Unitary) (un' : P'.Unitary)
    (W : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN}) {χ : Hecke k} (h2 : (Gal k').relIndex (Gal k) = 2) (hd : P.dual.tw χ = P)
    (bc : ∀ w, (P.loc (und h w)).Sph → (P'.loc w).Sph ∧ sat (P'.loc w) = (sat (P.loc (und h w))).map (· ^ fd h w)) :
    ∀ᶠ w in cofinite, (P'.loc w).Sph ∧ (P'.loc (cP w)).Sph ∧ sat (P'.loc (cP w)) = sat (P'.loc w) ∧ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).Unr w ∧
      (sat (P'.loc w)).map (fun z => ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) * z⁻¹) = sat (P'.loc w) := by
  have inj : Function.Injective (cP : AutomorphicTensorProduct.Pl k' → AutomorphicTensorProduct.Pl k') := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  obtain ⟨s, σ, η', C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) h h2
  have Wc := ((I.wops k k' h {AutomorphicTensorProduct.cf P hN} 0 {AutomorphicTensorProduct.cf P' hN} 0).2 W).2.2.2.2.1 1 (IsCMField.complexConj k').toRingEquiv
    (fun a => by simpa using conj_fix h a)
  rw [AutomorphicTensorProduct.galoisConj_one] at Wc
  have gP' := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P' hN)
  have gP := BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN))
  filter_upwards [gP, gP', inj.tendsto_cofinite.eventually gP', Wc, W] with w u1 s0 s5 c1 c2
  have hcj := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp P' hN un' (IsCMField.complexConj k').toRingEquiv (cP w) s5
  have eb : AutomorphicTensorProduct.below (IsCMField.complexConj k').toRingEquiv.toRingHom (cP w) = w :=
    (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
  rw [eb] at hcj
  have ch := chi_unr I hN un hd u1
  have nm := TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C χ rfl ch.1
  refine ⟨s0, s5, ?_, nm.1, ?_⟩
  · rw [← hcj.2]
    have := c1.trans c2.symm
    simpa [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.satI] using this
  · have e1 : ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) = (χ.loc (und h w) (SymplecticTransfer.unif _) : ℂ) ^ fd h w := nm.2
    rw [(bc w u1).2, e1, Multiset.map_map]
    conv_rhs => rw [← ch.2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [mul_pow]
theorem twist_unitary_and_conjSelfDual (I : AutomorphicTensorProduct.In) (h : k ≤ k') (hN : 0 < N) {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} (un : P.Unitary) (un' : P'.Unitary)
    (W : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN}) {χ : Hecke k} (h2 : (Gal k').relIndex (Gal k) = 2) (hd : P.dual.tw χ = P)
    (bc : ∀ w, (P.loc (und h w)).Sph → (P'.loc w).Sph ∧ sat (P'.loc w) = (sat (P.loc (und h w))).map (· ^ fd h w))
    {θ : Hecke k'} (uθ : ∀ x, ‖(θ.χ x : ℂ)‖ = 1) (hθ : ∀ x, θ.χ x * θ.χ (UnramifiedReciprocity.cI k' x) * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x = 1) :
    (P'.tw θ).Unitary ∧ (P'.tw θ).cj (IsCMField.complexConj k').toRingEquiv = (P'.tw θ).dual := by
  obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl k') := inferInstance
  have hQ : (P'.tw θ).Unitary := ((I.glob k' N P' v hN).2.2.2.2.2.2.2.1 θ).2 uθ un'
  refine ⟨hQ, ?_⟩
  have inj : Function.Injective (cP : AutomorphicTensorProduct.Pl k' → AutomorphicTensorProduct.Pl k') := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  obtain ⟨s, σ, η', C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) h h2
  have Wc := ((I.wops k k' h {AutomorphicTensorProduct.cf P hN} 0 {AutomorphicTensorProduct.cf P' hN} 0).2 W).2.2.2.2.1 1 (IsCMField.complexConj k').toRingEquiv
    (fun a => by simpa using conj_fix h a)
  rw [AutomorphicTensorProduct.galoisConj_one] at Wc
  have gP' := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P' hN)
  have gQ := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf (P'.tw θ) hN)
  have gP := BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN))
  have sP := TwistInfinitesimalCharacter.sat_Pi I hN P' θ
  have ev : ∀ᶠ w in cofinite, AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf ((P'.tw θ).cj (IsCMField.complexConj k').toRingEquiv) hN} : AutomorphicTensorProduct.Isob k') w =
      AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (P'.tw θ).dual hN} : AutomorphicTensorProduct.Isob k') w := by
    filter_upwards [gP, gQ, inj.tendsto_cofinite.eventually gQ, inj.tendsto_cofinite.eventually gP', sP, inj.tendsto_cofinite.eventually sP,
      th_conj h hθ, Wc, W] with w u1 s3 s4 s5 a1 a2 r c1 c2
    have hcj := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp P' hN un' (IsCMField.complexConj k').toRingEquiv (cP w) s5
    have eb : AutomorphicTensorProduct.below (IsCMField.complexConj k').toRingEquiv.toRingHom (cP w) = w :=
      (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
    rw [eb] at hcj
    have S1 : sat (P'.loc (cP w)) = sat (P'.loc w) := by
      rw [← hcj.2]
      have := c1.trans c2.symm
      simpa [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.satI] using this
    have ch := chi_unr I hN un hd u1
    have nm := TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C χ rfl ch.1
    have S2 : (sat (P'.loc w)).map (fun z => ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) * z⁻¹) = sat (P'.loc w) := by
      have e1 : ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) = (χ.loc (und h w) (SymplecticTransfer.unif _) : ℂ) ^ fd h w := nm.2
      rw [(bc w u1).2, e1, Multiset.map_map]
      conv_rhs => rw [← ch.2, Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp [mul_pow]
    obtain ⟨-, b⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (P'.tw θ) hN hQ (IsCMField.complexConj k').toRingEquiv (cP w) s4
    rw [eb] at b
    have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (P'.tw θ) hN hQ w s3).2
    show (Multiset.bind _ _) = (Multiset.bind _ _)
    rw [Multiset.singleton_bind, Multiset.singleton_bind]
    show sat (((P'.tw θ).cj (IsCMField.complexConj k').toRingEquiv).loc w) = sat ((P'.tw θ).dual.loc w)
    rw [b, d, a1, a2, S1, Multiset.map_map]
    conv_lhs => rw [← S2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    have e2 : ((θ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ = (θ.loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂ) * ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).loc w (SymplecticTransfer.unif w) : ℂ) :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact r)
    rw [mul_inv, e2]
    ring
  have e := I.smo k' {AutomorphicTensorProduct.cf ((P'.tw θ).cj (IsCMField.complexConj k').toRingEquiv) hN} {AutomorphicTensorProduct.cf (P'.tw θ).dual hN}
    (fun p hp => by rw [Multiset.mem_singleton.1 hp]; exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hQ _)
    (fun p hp => by rw [Multiset.mem_singleton.1 hp]; exact hQ.dual) ev
  exact TwistInfinitesimalCharacter.cuspidal_eq_of_cf_eq (Multiset.singleton_inj.1 e)
theorem complexCharacter_neg_zero_apply (e : ℤ) (y : ℂˣ) : AutomorphicRepresentationsGL.chC (-e) 0 y = (UnramifiedReciprocity.sI y ^ e : ℂˣ) := by
  have y0 := y.ne_zero
  have n0 : ‖(y : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 y0
  rw [Units.val_zpow_eq_zpow_val, UnramifiedReciprocity.val_normDivSelf, AutomorphicRepresentationsGL.chC]
  simp only [mul_zero, Complex.cpow_zero, mul_one]
  rw [zpow_neg, ← inv_zpow]
  congr 1
  rw [inv_div]
theorem regularAlgebraic_twist_of_baseChange (h : k ≤ k') {e : ℤ} {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)}
    (hreg : ∀ τ, Multiset.card (P.inf τ) = N ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    (hinf : ∀ φ, P'.inf φ = P.inf (φ.comp (incl h))) {θ : Hecke k'} (hθ : ∀ (i : CP k') (z : ℂˣ), θ.χ (AutomorphicRepresentationsGL.iC i z) = UnramifiedReciprocity.sI z ^ e) :
    (P'.tw θ).IsRegularAlgebraic := by
  have hco : ∀ (w : CP k') (y : ℂˣ), (θ.co w y : ℂ) = AutomorphicRepresentationsGL.chC (-e) 0 y := fun w y => by
    rw [complexCharacter_neg_zero_apply, ← hθ]; rfl
  have T : ∀ τ, Multiset.card ((P'.tw θ).inf τ) = N ∧ ((P'.tw θ).inf τ).Nodup ∧
      ∀ x ∈ (P'.tw θ).inf τ, ∃ n : ℤ, x = n + ((N : ℂ) - 1) / 2 := fun τ => by
    obtain ⟨i, rfl | rfl⟩ := TwistInfinitesimalCharacter.emb_cases' τ
    · rw [(TwistInfinitesimalCharacter.inf_tw P' θ (-e) hco i).1, hinf]
      obtain ⟨a, b, c⟩ := hreg ((AutomorphicRepresentationsGL.coE i).comp (incl h))
      refine ⟨by rw [Multiset.card_map, a], Multiset.Nodup.map (add_left_injective _) b, fun x m' => ?_⟩
      obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
      obtain ⟨n, hn⟩ := c y my
      refine ⟨n - e, ?_⟩
      push_cast
      linear_combination hn
    · rw [(TwistInfinitesimalCharacter.inf_tw P' θ (-e) hco i).2, hinf]
      obtain ⟨a, b, c⟩ := hreg ((ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)).comp (incl h))
      refine ⟨by rw [Multiset.card_map, a], Multiset.Nodup.map (sub_left_injective) b, fun x m' => ?_⟩
      obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
      obtain ⟨n, hn⟩ := c y my
      refine ⟨n, ?_⟩
      push_cast
      linear_combination hn
  choose a ha1 ha2 using fun τ => TwistInfinitesimalCharacter.exists_wt ((P'.tw θ).inf τ) (T τ).1 (T τ).2.1 (T τ).2.2
  exact ⟨a, fun τ => ⟨ha1 τ, ha2 τ⟩⟩
end
end UnitaryTraceFormula.PolarisableRepresentation
end
end
section
open NumberField Filter Polynomial
open scoped Classical
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke incl)
open AutomorphicTensorProduct (sat satI und fd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {l : ℕ} [Fact l.Prime]
def NormalisedFrobeniusPolynomial {k : Fld} [NumberField k] (N : ℕ) (e : ℤ) (w : AutomorphicTensorProduct.Pl k) (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun α => X - C (((√(SymplecticTransfer.qv w) : ℝ) : ℂ) ^ ((N : ℤ) - 1 - e) * α)).prod
theorem frob_m {N : ℕ} {k : Fld} {P : Ideal Zb} (ι : Ql l ≃+* ℂ) (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (M : Multiset ℂ)
    (z : ℂ) (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map (z * ·)))) (hu : ∀ g ∈ Ine P ⊓ Gal k, f g = 1)
    (hz : ∀ φ, IsFrob k P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * z = 1) : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (UnitarySimilitudeShimura.E.tw f r) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M) := by
  refine ⟨UnitarySimilitudeShimura.E.unram_tw f r h.1 hu, fun φ hφ => ?_⟩
  have e := h.2 φ hφ
  rw [UnitarySimilitudeShimura.E.gen_tw, ← Matrix.charpoly_map]
  rw [← Matrix.charpoly_map] at e
  have hs : ((((f φ⁻¹ : Ol l)) : Ql l) • (gen r φ⁻¹).val).map ι.toRingHom =
      ι ((f φ⁻¹ : Ol l) : Ql l) • (gen r φ⁻¹).val.map ι.toRingHom := by
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
  rw [hs, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ e, Multiset.map_map]
  refine congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id _))
  show (z * a) * ι ((f φ⁻¹ : Ol l) : Ql l) = a
  rw [mul_comm, ← mul_assoc, hz φ hφ, one_mul]
theorem nu_ex {k : Fld} [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ) (Ψ : Hecke k) (m m' : CP k → ℤ)
    (h : ∀ (i : CP k) (z : ℂˣ), (Ψ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = z.val ^ m i * star z.val ^ m' i) :
    ∃ f : G → (Ol l)ˣ, IsHom (Gal k) f ∧ ContinuousOn (fun g => ((f g : Ol l) : Ql l)) (Gal k) ∧
      ∀ (w : AutomorphicTensorProduct.Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k l → Ψ.Unr w → (∀ g ∈ Ine v.P ⊓ Gal k, f g = 1) ∧
        ∀ φ, IsFrob k v.P φ → ι ((f φ⁻¹ : Ol l) : Ql l) = Ψ.loc w (SymplecticTransfer.unif w) := by
  let a : (k →+* ℂ) → ℤ := AutomorphicRepresentationsGL.embeddingCases (fun _ => 0) (fun i => -m i) (fun i => -m' i)
  have al : LocalCoefficients.Alg Ψ a := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    have e1 : a w.1.embedding = -m w := AutomorphicRepresentationsGL.embeddingCases_complex _ _ _ w
    have e2 : a (ComplexEmbedding.conjugate w.1.embedding) = -m' w := AutomorphicRepresentationsGL.embeddingCases_conj _ _ _ w
    rw [e1, e2, neg_neg, neg_neg]
    exact h w z
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar Ψ a al ι
  have hc := hν.rc
  refine ⟨ν, fun x hx y hy => Units.ext (Subtype.ext (hc.1.1 x hx y hy)), hc.1.2.2, fun w v hw u => ?_⟩
  obtain ⟨P, hP, ov⟩ := v
  have hl : (l : Zb) ∉ P := fun c => hw (by
    show (l : 𝓞 k) ∈ w.asIdeal
    rw [ov, Ideal.mem_comap]
    simpa using c)
  obtain rfl : w = (AutomorphicRepresentationsGL.ptk k P hP).v := IsDedekindDomain.HeightOneSpectrum.ext (ov.trans (AutomorphicRepresentationsGL.ptk k P hP).ov.symm)
  refine ⟨fun g hg => Units.ext (Subtype.ext (by simpa using PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u hg)), fun φ hφ => ?_⟩
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, ((ν (x * y) : Ol l) : Ql l) = ((ν x : Ol l) : Ql l) * ((ν y : Ol l) : Ql l) := hc.1.1
  have m1 : ((ν 1 : Ol l) : Ql l) = 1 := hc.1.2.1
  have q1 : ((ν φ⁻¹ : Ol l) : Ql l) = ((ν (WeilDeligneTheory.Phi k P) : Ol l) : Ql l) := by
    have a' := PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u p2
    rw [mi _ hφ.1 _ p1] at a'
    have b := mi _ (inv_mem hφ.1) _ hφ.1
    rw [inv_mul_cancel, m1] at b
    calc ((ν φ⁻¹ : Ol l) : Ql l) = ((ν φ⁻¹ : Ol l) : Ql l) * (((ν φ : Ol l) : Ql l) * ((ν (WeilDeligneTheory.Phi k P) : Ol l) : Ql l)) := by
          rw [a', mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  rw [q1]
  exact PolarisedDeformation.quotientKrullDim.rc_phi hc hP hl u
theorem ideleNorm_complexIdele {k : Fld} [NumberField k] [IsCMField k] (w : CP k) (z : ℂˣ) : abI (K := k) ((1, Pi.mulSingle w z), 1) = ‖(z : ℂ)‖ ^ 2 := by
  simp only [abI, Pi.mulSingle_apply, apply_ite]
  simp
theorem half_z {t : ℝ} (ht : 0 < t) (e : ℤ) : (((t ^ 2 : ℝ) : ℂ)) ^ ((e : ℂ) / 2) = (t : ℂ) ^ e := by
  have e1 : (e : ℂ) / 2 = (((e : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have e2 : ((2 : ℕ) : ℝ) * ((e : ℝ) / 2) = (e : ℝ) := by push_cast; ring
  rw [e2, Real.rpow_intCast]
  push_cast
  rfl
theorem half_pow {q : ℝ} (hq : 0 < q) (e : ℤ) (N : ℕ) :
    ((q⁻¹ : ℝ) : ℂ) ^ ((e : ℂ) / 2) * (q : ℂ) ^ (((N : ℂ) - 1) / 2) = ((√q : ℝ) : ℂ) ^ ((N : ℤ) - 1 - e) := by
  have e1 : (e : ℂ) / 2 = (((e : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((N : ℂ) - 1) / 2 = ((((N : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow hq.le, ← Complex.ofReal_mul, ← Complex.ofReal_zpow]
  congr 1
  rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_add hq, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring
end UnitaryTraceFormula.PolarisableRepresentation
end
end

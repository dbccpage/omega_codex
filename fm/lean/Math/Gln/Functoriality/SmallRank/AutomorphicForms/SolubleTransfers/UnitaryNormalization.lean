import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.NonUnitaryCyclicLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.PairsOfFields
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.SupercuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CharacterLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.InductionAdjunction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.UnitaryNormalization
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem abs_lc (x : Pt) (z : ℂ) : (Hecke.abs x.k z).loc x.v = BaseChangeAndInduction.nu x z := by
  ext b
  rw [Hecke.loc_apply]
  show ((abI (localIdeleEmbedding₂ x.v b) : ℝ) : ℂ) ^ z = (x.q : ℂ) ^ (-(WeilDeligneTheory.E.F.od b : ℂ) * z)
  rw [ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ b)]
  rw [AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ _)]
  have q : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) = (x.q : ℂ) := by rw [← ClassFieldsTheory.H.residueCard_cast_eq]; norm_cast
  rw [q]; push_cast; rfl
theorem heckeCharCompNorm_abs (h : k ≤ k') (z : ℂ) : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.abs k z) = Hecke.abs k' z := by
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun w => ?_)
  rw [← show (AutomorphicRepresentationsGL.ptk k' _ (ptV k' w).max).v = w from IsDedekindDomain.HeightOneSpectrum.ext (ptV k' w).ov, LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc]
  have a := abs_lc (AutomorphicRepresentationsGL.ptk k (ptV k' w).P (ptV k' w).max) z
  have b := abs_lc (AutomorphicRepresentationsGL.ptk k' (ptV k' w).P (ptV k' w).max) z
  have c := BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm (LocalCoefficients.BaseChangeRankOne.lePt h _ (ptV k' w).max) z
  have a' : (Hecke.abs k z).loc (AutomorphicRepresentationsGL.ptk k (ptV k' w).P (ptV k' w).max).v = BaseChangeAndInduction.nu (AutomorphicRepresentationsGL.ptk k (ptV k' w).P (ptV k' w).max) z := a
  rw [a']
  exact c.trans b.symm
theorem wS_twA_eq_mul_hq_abs (W : WsA) (y : ℝ) (B : Isob k) : wS (twA y B) = wS B * LocalLanglandsCorrespondence.hq (Hecke.abs k y) :=
  ((W k B B).2.2.2.2.1 (Hecke.abs k y)).1
theorem resSystem_add (a b : PrimeIndexedFunctionSystem) : CharacterSystemRestriction k (a + b) = CharacterSystemRestriction k a + CharacterSystemRestriction k b := by
  funext P g
  by_cases h : g ∈ WW k P <;> simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, h]
theorem weilSystem_zero_eq (W : WsA) : wS (0 : Isob k) = 0 := by
  have := (W k 0 0).2.1
  simpa using this
theorem resSystem_zero : CharacterSystemRestriction k (0 : PrimeIndexedFunctionSystem) = 0 := by
  funext P g
  by_cases h : g ∈ WW k P <;> simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, h]
theorem wS_twA_eq_ResS_singleton (W : WsA) (h : k ≤ k') (ρ : CF k) {B : Isob k'} (e : wS B = CharacterSystemRestriction k' (wS {U ρ})) :
    wS (twA (yy ρ) B) = CharacterSystemRestriction k' (wS {ρ}) := by
  have t : (twA (yy ρ) {U ρ} : Isob k) = {ρ} := by
    rw [twA, Multiset.map_singleton, absTwist_unitaryPart]
  rw [wS_twA_eq_mul_hq_abs W, e, ← heckeCharCompNorm_abs h, ← SystemInvariantPart.resSystem_heckeSystem h, ← SystemInvariantPart.resSystem_mul, ← wS_twA_eq_mul_hq_abs W, t]
theorem wS_cqA_eq_ResS (W : WsA) (h : k ≤ k') (Bρ : CF k → Isob k') (A : Isob k) (e : ∀ ρ ∈ A, wS (Bρ ρ) = CharacterSystemRestriction k' (wS {U ρ})) :
    wS (sumTwistedBaseChange Bρ A) = CharacterSystemRestriction k' (wS A) := by
  induction A using Multiset.induction_on with
  | empty => simp [sumTwistedBaseChange, weilSystem_zero_eq W, resSystem_zero]
  | cons a s ih =>
    have i := ih fun ρ m => e ρ (Multiset.mem_cons_of_mem m)
    have c : sumTwistedBaseChange Bρ (a ::ₘ s) = twA (yy a) (Bρ a) + sumTwistedBaseChange Bρ s := by simp [sumTwistedBaseChange]
    rw [c, (W k' _ _).2.1, i, wS_twA_eq_ResS_singleton W h a (e a (Multiset.mem_cons_self a s)), ← Multiset.singleton_add, (W k _ _).2.1, resSystem_add]
end
end SolubleTowers.UnitaryNormalization
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.UnitaryNormalization
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem lift (I : AutomorphicTensorProduct.In) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (hE : WeakTransferSolubleClosure) (h : K ≤ K') (a : Adm K) (c : HasSolubleGaloisClosure K K') (ρ : CF K) (u : AutomorphicTensorProduct.Unit ({ρ} : Isob K)) :
    ∃ B : Isob K', AutomorphicTensorProduct.Unit B ∧ wS B = CharacterSystemRestriction K' (wS {ρ}) ∧ WBC h {ρ} B ∧
      ∀ w, SphI {ρ} (und h w) → SphI B w ∧ satI B w = (satI {ρ} (und h w)).map (· ^ fd h w) := by
  obtain ⟨B₁, x⟩ := (hX K K' a c).2.1 {ρ} u
  have w₁ := (xw K K' h {ρ} B₁).2.1 u x
  obtain ⟨B₂, u₂, -, -, sp⟩ := (hE K K' h a c).2.2 {ρ} u
  have w₂ : WBC h {ρ} B₂ := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.UnitarityOfLifts.all_sph I.glob ({ρ} : Isob K))] with w s using (sp w s).2
  have e : B₁ = B₂ := I.smo K' _ _ x.1 u₂ (by
    filter_upwards [w₁, w₂] with w a b
    rw [a, b])
  subst e
  exact ⟨B₁, x.1, x.2, w₁, sp⟩
end
theorem bCn (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (hE : WeakTransferSolubleClosure) : BCn := by
  intro K K' _ _ h a c A
  have H := fun ρ : CF K => lift I xw hX hE h a c (U ρ) (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
  choose B uB wB xB sB using H
  refine ⟨sumTwistedBaseChange B A, wS_cqA_eq_ResS W h B A (fun ρ _ => wB ρ), TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange I h (fun ρ _ => xB ρ), fun w hw => ?_⟩
  have X : ∀ ρ ∈ A, SphI (B ρ) w ∧ satI (B ρ) w = (satI {U ρ} (und h w)).map (· ^ fd h w) := fun ρ m =>
    sB ρ w (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m))
  refine ⟨fun π m => ?_, ?_⟩
  · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := AutomorphicTensorProduct.exists_of_mem_sumTwistedBaseChange m
    exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
  · rw [sumTwistedBaseChange, AutomorphicTensorProduct.isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun ρ m => ?_
    have := NonUnitaryCyclicLifts.bc1 I h (U ρ) (yy ρ) w (X ρ m).1 (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
    rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
section
variable {K M : Fld} [NumberField K] [NumberField M]
theorem sig_ex (g : GalOver K M) {s : G} (hs : s ∈ Gal K) : ∃ σ : M ≃+* M, ∀ a : M, (σ a : Qb) = s a := by
  have c : NonSolubleDescent.CjK s⁻¹ M M := fun x => by
    rw [inv_inv]
    refine ⟨fun m => g.2 s hs x m, fun m => ?_⟩
    have := g.2 s⁻¹ (inv_mem hs) _ m
    simpa [mul_assoc] using this
  obtain ⟨σ, e⟩ := NonSolubleDescent.TraceFunctionValues.ex_sig c
  exact ⟨σ, fun a => by rw [e, inv_inv]⟩
theorem res_self (W : WsA) (E : Isob M) : CharacterSystemRestriction M (wS E) = wS E := by
  have iso := (W M E 0).1
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW M P
    · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
    · have := ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt M P hP) _ 0 _ 0).1 (iso.1 P hP)).2.1 g hg
      have e : wS E P g = 0 := this
      rw [e]
      simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · rw [CharacterSystemRestriction, iso.2.1 P hP]
    by_cases hg : g ∈ WW M P <;> simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem conj_sum (W : WsA) (hg : GalOver K M) (b : CF M) : ∃ E : Isob M, CharacterSystemRestriction M (IndS K M (wS {b})) = wS E ∧
    ∀ e ∈ E, ∃ (s : G) (σ : M ≃+* M), s ∈ Gal K ∧ (∀ a : M, (σ a : Qb) = s a) ∧ ({e} : Isob M) = cjI σ {b} := by
  let _ := SolubleTowers.DeepCharacterCliffordTheory.ft K M
  have S : ∀ t : Gal K ⧸ (Gal M).subgroupOf (Gal K), ∃ σ : M ≃+* M, ∀ a : M, (σ a : Qb) = ((t.out : G)⁻¹) a :=
    fun t => sig_ex hg (inv_mem t.out.2)
  choose σ hσ using S
  refine ⟨∑ t, cjI (σ t) {b}, ?_, fun e m => ?_⟩
  · have e : wS (∑ t, cjI (σ t) ({b} : Isob M)) = IndS K M (wS {b}) := by
      funext P g
      rw [SystemsFieldPairs.weilSystem_map_sum W, Finset.sum_apply, Finset.sum_apply, IndS, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(W M {b} 0).2.2.2.2.2.2 _ (σ t) (hσ t) P g, inv_inv]
    rw [← e, res_self W]
  · obtain ⟨t, -, m'⟩ := Multiset.mem_sum.1 m
    refine ⟨_, σ t, inv_mem t.out.2, hσ t, ?_⟩
    have : cjI (σ t) ({b} : Isob M) = {cf (b.f.cj (σ t)) b.2} := by simp [BaseChangeAndInduction.cjI]
    rw [this] at m' ⊢
    rw [Multiset.mem_singleton.1 m']
end
end SolubleTowers.UnitaryNormalization
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.UnitaryNormalization
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open SolubleTowers.N
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {k : Fld} [NumberField k]
theorem exponent_absTwist_unitary (y : ℝ) (ξ : CF k) (u : ξ.f.Unitary) : yy (twF y ξ) = y := by
  have : Nonempty (AutomorphicTensorProduct.Pl k) := inferInstance
  let w₀ : AutomorphicTensorProduct.Pl k := Classical.arbitrary _
  let r : ℝ := y + xu (twF y ξ)
  have e : uu (twF y ξ) = ξ.f.twAbs (r : ℂ) := by
    show (ξ.f.twAbs (y : ℂ)).twAbs (xu (twF y ξ) : ℂ) = _
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw]; simp only [r]; push_cast; rfl
  have p : 0 < dm (localComponentClass ξ.f w₀) := by rw [rank_localComponent]; exact ξ.2
  have e1 := cc_unit (unitaryNormalisation_unitary (twF y ξ)) w₀
  have e2 := ex_tw_nu p (cc_unit u w₀) r
  have e3 : localComponentClass (uu (twF y ξ)) w₀ = tw (nu _ (r : ℂ)) (localComponentClass ξ.f w₀) := by rw [e]; exact localComponent_twAbs _ _ _
  rw [e3] at e1
  have r0 : r = 0 := by
    have := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e1 e2
    linarith
  show -xu (twF y ξ) = y
  simp only [r] at r0
  linarith
theorem card_le_rank (A : Isob k) : A.card ≤ rank A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have p : 0 < a.rk := a.2
    have : rank (a ::ₘ s) = a.rk + rank s := by simp [rank]
    rw [this, Multiset.card_cons]
    omega
end
section
variable {K M : Fld} [NumberField K] [NumberField M]
theorem mem_weakInduction_of_mem_baseChange (I : AutomorphicTensorProduct.In) (h : K ≤ M) {z : CF K} {b : CF M} {B : Isob M} {C : Isob K} (uz : AutomorphicTensorProduct.Unit ({z} : Isob K))
    (ub : AutomorphicTensorProduct.Unit ({b} : Isob M)) (uB : AutomorphicTensorProduct.Unit B) (uC : AutomorphicTensorProduct.Unit C) (w : WBC h {z} B) (wa : IsWeakAutomorphicInduction h {b} C) (m : b ∈ B) : z ∈ C := by
  have e := CyclicBaseChange.adj I BaseChangeAndInduction.Main.poleX K M h {z} C B {b} uz uC uB ub w wa
  by_contra n
  have l : ipI C {z} = 0 := by
    rw [ipI]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 hx
    rw [Multiset.count_singleton]
    exact if_neg fun e : a = z => n (e ▸ ma)
  have r : ipI ({b} : Isob M) B = B.count b := by simp [ipI]
  rw [l, r] at e
  exact (Multiset.count_pos.2 m).ne e
theorem baseChange_members_conj_of_unitary (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (h : K ≤ M) (a : Adm K) (st : SolStep K M) {z : CF K}
    (uz : AutomorphicTensorProduct.Unit ({z} : Isob K)) {B : Isob M} (uB : AutomorphicTensorProduct.Unit B) (w : WBC h {z} B) {b b' : CF M} (m : b ∈ B) (m' : b' ∈ B) :
    ∃ (s : G) (σ : M ≃+* M), s ∈ Gal K ∧ (∀ a : M, (σ a : Qb) = s a) ∧ ({b'} : Isob M) = cjI σ {b} := by
  have sc : HasSolubleGaloisClosure K M := ⟨h, M, le_refl M, st⟩
  have ub : AutomorphicTensorProduct.Unit ({b} : Isob M) := fun π e => by rw [Multiset.mem_singleton.1 e]; exact uB b m
  obtain ⟨C, xa⟩ := (hX K M a sc).1 {b} ub
  have wa := (xw K M h C {b}).1 ub xa
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem (mem_weakInduction_of_mem_baseChange I h uz ub uB xa.1 w wa m)
  have uC' : AutomorphicTensorProduct.Unit C' := fun π e => xa.1 π (Multiset.mem_cons_of_mem e)
  obtain ⟨D, xd⟩ := (hX K M a sc).2.1 _ xa.1
  have wd := (xw K M h _ D).2.1 xa.1 xd
  obtain ⟨D', xd'⟩ := (hX K M a sc).2.1 _ uC'
  have wd' := (xw K M h C' D').2.1 uC' xd'
  have ws : WBC h (z ::ₘ C') (B + D') := by
    rw [← Multiset.singleton_add]
    exact ((I.wops K M h {z} C' B D').2 w).1 wd'
  have eD : D = B + D' := I.smo M _ _ xd.1 (SystemsFieldPairs.unit_add uB xd'.1) (by
    filter_upwards [wd, ws] with x p q
    rw [p, q])
  obtain ⟨E, e1, e2⟩ := conj_sum W (N.SystemCharacterLevels.gal_over st) b
  have eE : D = E := SystemsFieldPairs.isobaric_eq_of_weilSystem_eq I W (xd.2.trans (by rw [xa.2, e1]))
  have : b' ∈ E := by
    rw [← eE, eD]
    exact Multiset.mem_add.2 (Or.inl m')
  exact e2 b' this
end
theorem conjugate_members_finite_descents (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (hE : WeakTransferSolubleClosure) : GaloisOrbitFiniteDescents := by
  intro K M _ _ h a st
  have sc : HasSolubleGaloisClosure K M := ⟨h, M, le_refl M, st⟩
  have L : ∀ ρ : CF K, ∃ B : Isob M, AutomorphicTensorProduct.Unit B ∧ WBC h {U ρ} B := fun ρ => by
    obtain ⟨B, u, -, w, -⟩ := lift I xw hX hE h a sc (U ρ) (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
    exact ⟨B, u, w⟩
  choose Bρ uB wB using L
  have cq : ∀ (X : Isob K) (Y : Isob M), WBC h X Y → Y = sumTwistedBaseChange Bρ X := fun X Y w => AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I M _ _ (by
    filter_upwards [w, AutomorphicTensorProduct.wbc_sumTwistedBaseChange I h wB X] with x p q
    rw [p, q])
  refine ⟨fun z Y w y my y' my' => ?_, fun Y => ?_⟩
  · have e : Y = twA (yy z) (Bρ z) := by
      rw [cq {z} Y w]; simp [sumTwistedBaseChange]
    subst e
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 my
    obtain ⟨b', mb', rfl⟩ := Multiset.mem_map.1 my'
    obtain ⟨s, σ, hs, hσ, e⟩ := baseChange_members_conj_of_unitary I W xw hX h a st (NonUnitaryCyclicLifts.unitary_unitaryNormalization z) (uB z) (wB z) mb' mb
    refine ⟨s, σ, hs, hσ, ?_⟩
    have e' : b = cf (b'.f.cj σ) b'.2 := by simpa [BaseChangeAndInduction.cjI] using e
    rw [BaseChangeAndInduction.cjI, Multiset.map_singleton, e']
    exact congrArg (fun c => ({cf c b'.2} : Isob M)) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_twAbs _ _ _).symm
  · have L' : ∀ ξ : CF M, ∃ C : Isob K, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction h {U ξ} C := fun ξ =>
      let ⟨C, x⟩ := (hX K M a sc).1 {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ); ⟨C, x.1, (xw K M h C {U ξ}).1 (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ) x⟩
    choose Cξ uC wC using L'
    let S : Isob K := Y.bind fun y => twA (yy y) (Cξ y)
    have mS : ∀ X : Isob K, WBC h X Y → ∀ z ∈ X, z ∈ S := fun X w z mz => by
      have e := cq X Y w
      have rk : rank (Bρ z) = rank ({U z} : Isob K) := BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob (wB z)
      have ne : Bρ z ≠ 0 := fun e0 => by
        rw [e0] at rk
        have p : 0 < (U z).rk := (U z).2
        simp [rank] at rk
        omega
      obtain ⟨b, mb⟩ := Multiset.exists_mem_of_ne_zero ne
      have ub : b.f.Unitary := uB z b mb
      have my : twF (yy z) b ∈ Y := by
        rw [e]
        exact Multiset.mem_bind.2 ⟨z, mz, Multiset.mem_map_of_mem _ mb⟩
      have c1 : U (twF (yy z) b) = b := U_twF _ _ ub
      have c2 : yy (twF (yy z) b) = yy z := exponent_absTwist_unitary _ _ ub
      have wc := wC (twF (yy z) b)
      rw [c1] at wc
      have uc := uC (twF (yy z) b)
      have ub1 : AutomorphicTensorProduct.Unit ({b} : Isob M) := fun π e => by rw [Multiset.mem_singleton.1 e]; exact ub
      have mc : U z ∈ Cξ (twF (yy z) b) := mem_weakInduction_of_mem_baseChange I h (NonUnitaryCyclicLifts.unitary_unitaryNormalization z) ub1 (uB z) uc (wB z) wc mb
      refine Multiset.mem_bind.2 ⟨_, my, ?_⟩
      rw [c2, ← absTwist_unitaryPart z]
      rw [absTwist_unitaryPart z]
      have := Multiset.mem_map_of_mem (twF (yy z)) mc
      rwa [absTwist_unitaryPart] at this
    let T : Isob K := rank Y • S
    refine (Multiset.powerset T).toFinset.finite_toSet.subset fun X w => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
    refine Multiset.le_iff_count.2 fun x => ?_
    by_cases mx : x ∈ X
    · have c1 : 1 ≤ S.count x := Multiset.one_le_count_iff_mem.2 (mS X w x mx)
      have c2 : X.count x ≤ rank Y := by
        have r : rank Y = rank X := BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob w
        rw [r]
        exact (Multiset.count_le_card _ _).trans (card_le_rank X)
      simp only [T, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero_of_notMem mx]
      exact Nat.zero_le _
end SolubleTowers.UnitaryNormalization
end
end
section
set_option linter.unusedVariables false
namespace SolubleTowers.N
theorem bCn (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (hE : WeakTransferSolubleClosure) : BCn := UnitaryNormalization.bCn I W xw hX hE
theorem baseChange_conjugate_members_finite_descents (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (hX : ExactTransferSolubleClosure) (hE : WeakTransferSolubleClosure) : GaloisOrbitFiniteDescents := UnitaryNormalization.conjugate_members_finite_descents I W xw hX hE
end SolubleTowers.N
end

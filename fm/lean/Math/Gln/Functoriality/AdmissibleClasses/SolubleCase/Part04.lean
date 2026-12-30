import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part03
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StabilizerField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.DescentFrobeniusTraces
namespace AdmissibleClasses.P.SO.ArtinCharacterKernel
end AdmissibleClasses.P.SO.ArtinCharacterKernel
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MonomialRepresentationOfCocycle MtA MtB VirtualIrreducibleCuspidal VAg MatchesAlmostEverywhere₂ chO RelativeGaloisSubgroup Irr Coc Eig Trs ArtinReciprocityForCharacters PrimeWithFrobenius Sys)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.ArtinCharacterKernel
export _root_.SolubleTowers.InductionConfiguration (orbitChar_eq_char_of_forall_exists_smul unramified_loc_of_trivial_on_inertia val_of)
end AdmissibleClasses.P.SO.ArtinCharacterKernel
namespace AdmissibleClasses.P.SO.Sys
export _root_.SolubleTowers.Sys (sat)
end AdmissibleClasses.P.SO.Sys
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.InductionConfiguration hiding inv_all exists_trivializing_field_and_transitive_and_regular exists_descent_of_transitive_ker adm match₁ rank_lt sol₁ tc₁ gal_over ker_eq kerη satake_eq_twist_of_descents isArtin_eta flη finite_quotient_relativeGaloisSubgroup normal₁ stab
open _root_.AdmissibleClasses.P.SO.ArtinCharacterKernel
theorem axI (hM : MonomialRepresentationOfCocycle) (hAC : ArthurClozelCyclic) (hA : MtA) (hB : MtB) (hV : VirtualIrreducibleCuspidal) (hG : VAg) (hT : TwF) : AxI := by
  intro n ih c hc X _ e he hn
  obtain ⟨hf, hfix, ⟨L, hL, hK⟩, hTr, hR⟩ := finite_fixed_transitive_of_admissibleCocycle he
  obtain ⟨x⟩ := hTr.1
  have hs := stab x hTr hn
  obtain ⟨π₁, m₁, ch₁⟩ := match₁ hM hT hA ih hc hL hK hfix hR x
  obtain ⟨hAI, hBC, -⟩ := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c hT)
  obtain ⟨A, uA, wA, -⟩ := hAI π₁ (m₁.1 π₁ (Multiset.mem_singleton_self _))
  have mA := ((hB c.F c.F₁ c.C.le A {π₁} _).2 ch₁ m₁ uA).1 wA
  have := normal₁ c
  have := finite_gal_quotient c
  have mA' : MatchesAlmostEverywhere₂ A (subgroupExtendByZero₃ e.ch) := (hA c.F A A _ _ mA).1 fun g hg => (ind_eq e x hTr hs g hg).symm
  obtain ⟨hch, n', ρ, fl, -, tr, irr⟩ := hM c.F c.F c.M L X e x le_rfl (c.C.le.trans c.le) (gal_over c) hL hK hfix
  have eO : chO e (RelativeGaloisSubgroup c.F c.F) x = e.ch := orbitChar_eq_char_of_forall_exists_smul e _ x fun y => by
    obtain ⟨h, -, e'⟩ := hTr.2 x y
    exact ⟨h, h.2, e'⟩
  rw [eO] at tr
  have irrθ : Irr c.F (subgroupExtendByZero₃ e.ch) := ⟨n', ρ, fl, irr hR, fun g => by
    rw [← tr g g.2, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ g.2]⟩
  obtain ⟨π, mπ⟩ := hV c.F _ irrθ ((hG c.F).2.2.1 A _ hch mA')
  have uπ := mπ.1
  obtain ⟨A', uA', wA', -⟩ := hBC π (uπ π (Multiset.mem_singleton_self _))
  exact ⟨π, ⟨uπ π (Multiset.mem_singleton_self _), A', wA', ((hB c.F c.F₁ c.C.le {π} A' _).1 mπ uA').1 wA'⟩, mπ⟩
namespace ArtinCharacterKernel
variable {c : Cfg} {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}
theorem exists_descent_of_transitive (hM : MonomialRepresentationOfCocycle) (hAC : ArthurClozelCyclic) (hA : MtA) (hE : Eig) (hT : TwF) {n : ℕ} (ih : SolubleInductionHypothesis n) (hc : c.F.relfinrank c.M ≤ n)
    (he : c.sys.Ok e) (ht : Trs X c.sys.η.ker) : ∃ y, c.sys.Dn y e.ch := by
  obtain ⟨hf, hfix, ⟨L, hL, hK⟩, hTr, hR⟩ := finite_fixed_transitive_of_admissibleCocycle he
  obtain ⟨x⟩ := hTr.1
  rw [ker_eq] at ht
  obtain ⟨π, m₁, -⟩ := match₁ hM hT hA ih hc hL hK hfix hR x
  rw [orbitChar_eq_char_of_forall_exists_smul e _ x (ht.2 x)] at m₁
  have t := (hA c.F₁ {π} {π} _ 0 m₁).2.2.2.2.2.2.2.2.2.1 c.s c.σ c.C.res
  have t' : MatchesAlmostEverywhere₂ (cjI c.σ {π}) (subgroupExtendByZero₃ e.ch) := (hA c.F₁ _ {π} _ _ t).1 fun g hg => by
    have g0 : g ∈ Gal c.F := IntermediateField.fixingSubgroup_le c.C.le hg
    have g1 : c.s * g * c.s⁻¹ ∈ Gal c.F := mul_mem (mul_mem c.C.mem g0) (inv_mem c.C.mem)
    show _ = subgroupExtendByZero₃ e.ch (c.s * g * c.s⁻¹)
    rw [subgroupExtendByZero_of_mem₂ _ g0, subgroupExtendByZero_of_mem₂ _ g1]
    exact ((hE.2 _ X e ⟨g, g0⟩).2.2.1 ⟨c.s, c.C.mem⟩).symm
  have cj : cjI c.σ {π} = {π} := (hA c.F₁ _ {π} _ (subgroupExtendByZero₃ e.ch) t').2.2.1 m₁
  obtain ⟨hAI, -, hFm⟩ := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c hT)
  have uπ := m₁.1
  obtain ⟨A, uA, wA, -⟩ := hAI π (uπ π (Multiset.mem_singleton_self _))
  obtain ⟨a, ua, -, w⟩ := (hFm.2.1 π A uπ uA wA).2 cj
  exact ⟨a, ua a (Multiset.mem_singleton_self _), {π}, w, m₁⟩
theorem satake_descents_differ_by_character_pow (I : AutomorphicTensorProduct.In) (hA : MtA) (hArt : ArtinReciprocityForCharacters) (hR : Ref) (he : c.sys.Ok e) (y y' : CF c.F)
    (d : c.sys.Dn y e.ch) (d' : c.sys.Dn y' e.ch) : ∃ j : ℕ, ∀ w, c.sys.Good e w →
      c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η (c.sys.Fr w) : ℂ) ^ j * ·) := by
  obtain ⟨uy, Y, wY, mY⟩ := id d
  obtain ⟨uy', Y', wY', mY'⟩ := id d'
  obtain rfl : Y = Y' := (hA c.F₁ Y Y' _ 0 mY).2.2.1 mY'
  have u₁ : AutomorphicTensorProduct.Unit ({y} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact uy
  have u₂ : AutomorphicTensorProduct.Unit ({y'} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact uy'
  have orbE : twistOrbitSum c.η c.p {y} = twistOrbitSum c.η c.p {y'} :=
    ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {y} {y'} Y Y u₁ u₂ mY.1 mY.1).1 wY).2.2.2.1 wY'
  have mem : y' ∈ twistOrbitSum c.η c.p {y} := by
    rw [orbE]
    exact Multiset.mem_of_le (AutomorphicTensorProduct.TowerSupportLifts.le_twistOrbit c.pp _) (Multiset.mem_singleton_self _)
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 mem
  have ey : y' = cf (y.f.tw (c.η.pow j)) y.2 := by simpa [twI] using hj
  refine ⟨j, fun (w : PrimeWithFrobenius c.F) hw => ?_⟩
  have s : (y.f.loc w.v).Sph := ((hR c X e he).1 y w d hw).1 y (Multiset.mem_singleton_self _)
  have s' : (y'.f.loc w.v).Sph := ((hR c X e he).1 y' w d' hw).1 y' (Multiset.mem_singleton_self _)
  have hI : ∀ g : Gal c.F, (g : G) ∈ Ine w.P → c.sys.η g = 1 := fun g hg =>
    (kerη c g).2 (IntermediateField.fixingSubgroup_le c.le (hw.1 hg))
  have U := unramified_loc_of_trivial_on_inertia hArt (flη c) (isArtin_eta c) w.hP hI
  have V := val_of hArt (flη c) (isArtin_eta c) w.hP U w.g w.mem
  rw [w.dg, neg_neg, zpow_one] at V
  show satI {y'} w.v = (satI {y} w.v).map _
  subst ey
  have e1 := SupportCharacterSeparation.sat_tw I.glob y.f y.2 (c.η.pow j) s s'
  have e2 : (((c.η.pow j).loc w.v (SymplecticTransfer.unif w.v) : ℂˣ) : ℂ) = (c.sys.η w.g : ℂ) ^ j := by
    have h2 : (c.η.pow j).loc w.v (SymplecticTransfer.unif w.v) = (c.η.loc w.v (SymplecticTransfer.unif w.v)) ^ j :=
      DFunLike.congr_fun (localCharacter_npow c.η j w.v) (SymplecticTransfer.unif w.v)
    rw [V]
    exact (congrArg Units.val h2).trans (Units.val_pow_eq_pow_val _ _)
  simp only [satI, Multiset.singleton_bind, Sys.sat, Cfg.sys] at *
  rw [e1, e2]
  exact Multiset.map_congr rfl fun a _ => mul_comm _ _
theorem inv_all (I : AutomorphicTensorProduct.In) (hA : MtA) (hE : Eig) (hR : Ref) [Finite X] (he : c.sys.Ok e) (y : CF c.F)
    (d : c.sys.Dn y e.ch) : ∃ y', c.sys.Dn y' (e⁻¹).ch ∧ ∀ w, c.sys.Good e w →
      c.sys.sat y' w = (c.sys.sat y w).map (·⁻¹) := by
  obtain ⟨uy, Y, wY, mY⟩ := id d
  have u₁ : AutomorphicTensorProduct.Unit ({y} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact uy
  have m6 := (hA c.F₁ Y Y _ 0 mY).2.2.2.2.2.1
  have m7 : MatchesAlmostEverywhere₂ (dualI Y) (subgroupExtendByZero₃ (e⁻¹).ch) := (hA c.F₁ _ Y _ _ m6).1 fun g hg => by
    have g0 : g ∈ Gal c.F := IntermediateField.fixingSubgroup_le c.C.le hg
    rw [subgroupExtendByZero_of_mem₂ _ g0, subgroupExtendByZero_of_mem₂ _ (inv_mem g0)]
    exact (hE.2 _ X e ⟨g, g0⟩).2.2.2.2.1
  have w7 := ((I.wops c.F c.F₁ c.C.le {y} {y} Y Y).2 wY).2.2.1
  have ed : dualI ({y} : Isob c.F) = {cf y.f.dual y.2} := by simp [dualI]
  rw [ed] at w7
  have uD : AutomorphicTensorProduct.Unit (dualI ({y} : Isob c.F)) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u₁
  rw [ed] at uD
  refine ⟨cf y.f.dual y.2, ⟨uD _ (Multiset.mem_singleton_self _), dualI Y, w7, m7⟩, fun (w : PrimeWithFrobenius c.F) hw => ?_⟩
  have s : (y.f.loc w.v).Sph := ((hR c X e he).1 y w d hw).1 y (Multiset.mem_singleton_self _)
  simp only [satI, Multiset.singleton_bind, Sys.sat, Cfg.sys]
  exact (AutomorphicTensorProduct.sat_dual I.glob I.exp y.2 uy s).2
end ArtinCharacterKernel
theorem axE (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hAC : ArthurClozelCyclic) (hA : MtA) (hE : Eig) (hT : TwF) (hArt : ArtinReciprocityForCharacters) (hR : Ref) (hI : AxI) : AxE := by
  intro n ih c hc
  refine ⟨fun X _ e he => ?_, fun X _ e he y y' d d' => satake_descents_differ_by_character_pow I hA hArt hR he y y' d d', fun X _ e he y d => ?_⟩
  · by_cases ht : Trs X c.sys.η.ker
    · exact exists_descent_of_transitive hM hAC hA hE hT ih hc he ht
    · obtain ⟨y, d, -⟩ := hI n ih c hc X e he ht
      exact ⟨y, d⟩
  · have := (finite_fixed_transitive_of_admissibleCocycle he).1
    exact inv_all I hA hE hR he y d
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.SystemBaseRestriction
export _root_.SolubleTowers.FrobeniusMatching (gal_of_sol gal_sup extendByZero_coe₂)
end AdmissibleClasses.P.SO.SystemBaseRestriction
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (RelativeGaloisSubgroup MtA)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SystemBaseRestriction
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem base (c : Cfg) : c.sys.Base := by
  have hk := c.C.eta.choose_spec.1
  obtain ⟨ξ, hξ, hs⟩ := c.C.hom
  have := Fact.mk c.pp
  have ap : ∀ a : Multiplicative (ZMod c.p), a ^ c.p = 1 := fun a => by
    show Multiplicative.ofAdd (c.p • Multiplicative.toAdd a) = 1
    simp
  have g : GalOver c.F c.M := gal_of_sol c.sol
  refine ⟨c.pp, ?_, ?_, ?_, ?_, ?_, fun w w' h e => h e.symm⟩
  · ext a
    show ((c.C.eta.choose a ^ c.p : ℂˣ) : ℂ) = 1
    rw [← map_pow, (hk _).2 ((hξ _).1 (by rw [map_pow, ap])), Units.val_one]
  · intro h
    have e : ξ ⟨c.s, c.C.mem⟩ = 1 := (hξ _).2 ((hk _).1 (DFunLike.congr_fun h _))
    rw [hs] at e
    have : (1 : ZMod c.p) = 0 := Multiplicative.ofAdd.injective e
    exact one_ne_zero this
  · intro a ha
    exact (hk _).2 (Gal_anti c.le ha)
  · exact ⟨c.M, c.sol.2.1, g, rfl⟩
  · rintro _ ⟨L, fL, gL, rfl⟩
    have := finiteIndex_gal_of_finiteDimensional L
    refine ⟨⟨fun a ha b => gL.2 b b.2 a ha⟩, inferInstance, ?_⟩
    rintro _ ⟨L', fL', gL', rfl⟩
    refine ⟨L ⊔ L', inferInstance, ⟨gL.1.trans le_sup_left, fun a ha b hb => ?_⟩, ?_⟩
    · rw [gal_sup] at hb ⊢
      exact ⟨gL.2 a ha b hb.1, gL'.2 a ha b hb.2⟩
    · ext a
      simp [RelativeGaloisSubgroup, gal_sup, Subgroup.mem_subgroupOf]
theorem res (hA : MtA) (c : Cfg) : c.sys.Res := by
  rintro y θ θ' ⟨u, Y, b, m⟩ h
  refine ⟨u, Y, b, (hA _ Y Y _ _ m).1 fun g hg => ?_⟩
  have hF : g ∈ Gal c.F := Gal_anti c.C.le hg
  have := h ⟨g, hF⟩ ((c.C.eta.choose_spec.1 _).2 hg)
  rw [show g = ((⟨g, hF⟩ : Gal c.F) : G) from rfl, extendByZero_coe₂, extendByZero_coe₂, this]
end SO.SystemBaseRestriction
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (GaloisCharactersWithGivenValues Eig PrimeWithFrobenius)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SystemBaseRestriction
export _root_.SolubleTowers.FrobeniusMatching (mkG gal_of_sol)
end AdmissibleClasses.P.SO.SystemBaseRestriction
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SystemBaseRestriction
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
section
variable {F M : Fld} [NumberField F] [NumberField M] {X : Type} [MulAction (Gal F) X]
variable {K : Fld} [NumberField K] (hFK : F ≤ K) (x₁ : X) (hK : ∀ h : Gal F, (h : G) ∈ Gal K ↔ h • x₁ = x₁)
include hFK hK
end
section
variable {F M L : Fld} [NumberField F] [NumberField M] {X : Type} [MulAction (Gal F) X] [Finite X]
end
theorem mk (hX : GaloisCharactersWithGivenValues) (hE : Eig) (c : Cfg) : c.sys.MarkedCharactersExist := by
  intro X _ fX fix tr N hN w w₀ z z₀ l h1 h2 h3 h4 h5 l0
  obtain ⟨L, fL, gL, rfl⟩ := hN
  have i1 : ∀ w' : PrimeWithFrobenius c.F, c.sys.In w' ≤ c.sys.A → Ine w'.P ⊓ Gal c.F ≤ Gal c.M := fun w' h g hg =>
    h (show (⟨g, hg.2⟩ : Gal c.F) ∈ (Ine w'.P).subgroupOf _ from hg.1)
  obtain ⟨e, ⟨L₂, f₂, g₂, k⟩, k1, k2, v1, v2, r⟩ := mkG (M := c.M) hX hE fL (gal_of_sol c.sol) gL
    (fun a ha x => fix a ha x) tr w w₀ z z₀ l (i1 w h1) (i1 w₀ h2) h3 h4 h5 l0
  have kl : ∀ w' : PrimeWithFrobenius c.F, c.sys.In w' ≤ c.sys.A → (∀ i : Gal c.F, (i : G) ∈ Ine w'.P → ∀ x, e.1 i x = 1) → e.Kill (c.sys.In w') :=
    fun w' h k n hn x => ⟨fix n (h hn) x, k n hn x⟩
  exact ⟨e, ⟨fX, fix, _, ⟨L₂, f₂, g₂, rfl⟩, k⟩, ⟨h1, kl w h1 k1⟩, ⟨h2, kl w₀ h2 k2⟩, v1, v2, r⟩
end SO.SystemBaseRestriction
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (GaloisCharactersWithGivenValues Eig MtA)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
noncomputable section
namespace SO
theorem axB (hX : GaloisCharactersWithGivenValues) (hE : Eig) (hA : MtA) : AxB := fun c => ⟨SystemBaseRestriction.base c, SystemBaseRestriction.res hA c, SystemBaseRestriction.mk hX hE c⟩
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (HasFiniteLevel₅ Coc PrimeWithFrobenius MonomialRepresentationOfCocycle Chf ExU WXb IsEigenvalueMultiset)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.ArtinCharacterPowers
export _root_.SolubleTowers.DescentFrobeniusTraces (extendByZero_of_mem₂ cocycle_character_eq_at_one_of_mem gal_of_sol place_under_place_of_prime sub_data deg_zpow ev_pow)
end AdmissibleClasses.P.SO.ArtinCharacterPowers
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.ArtinCharacterPowers
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]
theorem eta_ker (c : Cfg) (g : Gal c.F) : c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁ := c.C.eta.choose_spec.1 g
theorem isArtin_cyclicCharacter (c : Cfg) : AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec.2
theorem finiteLevel_cyclicCharacter (c : Cfg) : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g h => (eta_ker c g).2 h⟩
theorem eta_pow (c : Cfg) (g : Gal c.F) : c.sys.η g ^ c.p = 1 := by
  obtain ⟨ξ, h1, -⟩ := c.C.hom
  have e : ξ (g ^ c.p) = 1 := by
    have := Fact.mk c.pp
    have n : Nat.card (Multiplicative (ZMod c.p)) = c.p := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
    have t := pow_card_eq_one' (x := ξ g)
    rw [n] at t
    rw [map_pow, t]
  rw [← map_pow]
  exact (eta_ker c _).2 ((h1 _).1 e)
theorem eta_ne (c : Cfg) : ∃ g, c.sys.η g ≠ 1 := by
  obtain ⟨ξ, h1, h2⟩ := c.C.hom
  refine ⟨⟨c.s, c.C.mem⟩, fun h => ?_⟩
  have e := (h1 _).2 ((eta_ker c _).1 h)
  rw [h2] at e
  have := Fact.mk c.pp
  exact one_ne_zero (Multiplicative.ofAdd.injective (e.trans ofAdd_zero.symm))
section
variable (c : Cfg) {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}
theorem inertia_inf_gal_le_of_good {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) : Ine w.P ⊓ Gal c.F ≤ Gal c.F₁ := fun i hi => by
  have a : (⟨i, hi.2⟩ : Gal c.F) ∈ c.sys.In w := Subgroup.mem_subgroupOf.2 hi.1
  have b : i ∈ Gal c.M := Subgroup.mem_subgroupOf.1 (g.1 a)
  exact IntermediateField.fixingSubgroup_le c.le b
theorem extendByZero_inertia_eq_of_good {K : Fld} (hK : c.F ≤ K) {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) :
    ∀ i ∈ LocalInertiaGroup K w.P, subgroupExtendByZero₃ e.ch i = subgroupExtendByZero₃ e.ch 1 := fun i hi => by
  have iF : i ∈ Gal c.F := IntermediateField.fixingSubgroup_le hK hi.2
  rw [extendByZero_of_mem₂ iF, extendByZero_of_mem₂ (one_mem _)]
  have a : (⟨i, iF⟩ : Gal c.F) ∈ c.sys.In w := Subgroup.mem_subgroupOf.2 hi.1
  exact cocycle_character_eq_at_one_of_mem e g.2 a
theorem chf (hM : MonomialRepresentationOfCocycle) (ok : c.sys.Ok e) {K : Fld} (a : c.F ≤ K) (b : K ≤ c.M) : Chf K (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨⟨fin, fix, N, ⟨L, fL, gL, rfl⟩, kill⟩, ⟨⟨x⟩, -⟩, -⟩ := ok
  have := fin
  exact (hM c.F K c.M L X e x a b (gal_of_sol c.sol) fL kill fix).1
theorem core (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (ok : c.sys.Ok e) {y : CF c.F} (hy : c.sys.Dn y e.ch) {w : PrimeWithFrobenius c.F}
    (hg : c.sys.Good e w) : SphI {y} w.v ∧ (c.sys.η w.g = 1 → IsEigenvalueMultiset (c.sys.sat y w) e.ch w.g) ∧
      IsEigenvalueMultiset ((c.sys.sat y w).map (· ^ c.p)) e.ch (w.g ^ c.p) := by
  obtain ⟨hu, Y, wb, mt⟩ := hy
  have uy : AutomorphicTensorProduct.Unit ({y} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact hu
  have cfh := chf c hM ok c.C.le c.le
  obtain ⟨tp, ma⟩ := hU c.F₁ Y (subgroupExtendByZero₃ e.ch) w.P w.hP cfh mt (extendByZero_inertia_eq_of_good c c.C.le hg)
  have ui := inertia_inf_gal_le_of_good c hg
  have gF := AutomorphicTensorProduct.galOver_of_cyc c.C
  have un : UnrIn c.C.le w.v := ((CMBaseChange.f1 c.F c.F₁ gF).2.1 w.P w.hP).2 ui
  have ue : und c.C.le (PolarisedDeformation.pt c.F₁ w.P w.hP).v = w.v := place_under_place_of_prime c.C.le _ _
  have hx := hX c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {y} Y (PolarisedDeformation.pt c.F₁ w.P w.hP).v uy mt.1 wb
  rw [ue] at hx
  have sp : SphI {y} w.v := hx.2 un tp.1
  have es := (hx.1 sp).2
  obtain ⟨f, f0, fe, ww, dg, ri⟩ := sub_data c.C.le w.P w.hP
  rw [fe] at es
  have gen : ∀ u : Gal c.F, (u : G) ∈ WW c.F₁ w.P → deg c.F₁ w.P u = -1 →
      IsEigenvalueMultiset (satI Y (PolarisedDeformation.pt c.F₁ w.P w.hP).v) e.ch u := fun u m d j => by
    have m' : (u : G) ^ j ∈ WW c.F₁ w.P := pow_mem m j
    have t := ma _ m'
    have e1 : subgroupExtendByZero₃ e.ch ((u : G) ^ j) = e.ch (u ^ j) := extendByZero_of_mem₂ (H := Gal c.F) (pow_mem u.2 j)
    have e2 : deg c.F₁ w.P ((u : G) ^ j) = -(j : ℤ) := by
      have := deg_zpow w.P w.hP m (j : ℤ)
      rw [zpow_natCast, d] at this
      rw [this]; ring
    rw [e1, e2, neg_neg] at t
    rw [t]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp)
  by_cases h1 : c.sys.η w.g = 1
  · have gm : (w.g : G) ∈ WW c.F₁ w.P := by rw [ww]; exact ⟨w.mem, (eta_ker c _).1 h1⟩
    have d := dg _ gm
    rw [w.dg] at d
    have f1 : f = 1 := by
      have : (f : ℤ) ∣ 1 := ⟨-deg c.F₁ w.P w.g, by linarith⟩
      exact Nat.dvd_one.1 (by exact_mod_cast this)
    rw [f1] at es d
    have ev := gen w.g gm (by push_cast at d; linarith)
    rw [es] at ev
    simp only [pow_one, Multiset.map_id'] at ev
    exact ⟨sp, fun _ => ev, ev_pow ev _⟩
  · have gm : ((w.g ^ c.p : Gal c.F) : G) ∈ WW c.F₁ w.P := by
      rw [ww]
      exact ⟨pow_mem w.mem _, (eta_ker c _).1 (by rw [map_pow]; exact eta_pow c _)⟩
    have d := dg _ gm
    have e3 : deg c.F w.P ((w.g ^ c.p : Gal c.F) : G) = -(c.p : ℤ) := by
      have := deg_zpow w.P w.hP w.mem (c.p : ℤ)
      rw [zpow_natCast, w.dg] at this
      push_cast
      rw [this]; ring
    rw [e3] at d
    have f1 : f ≠ 1 := fun f1 => h1 <| by
      have i1 : (LocalInertiaGroup c.F₁ w.P).relIndex (LocalInertiaGroup c.F w.P) = 1 := Subgroup.relIndex_eq_one.2 fun i hi => ⟨hi.1, ui hi⟩
      rw [i1, f1, one_mul] at ri
      have m0 := Subgroup.relIndex_eq_one.1 ri w.mem
      have := w.hP
      exact (eta_ker c _).2 (WeilDeligneTheory.weilGroup_le_loc m0).2
    have fp : f = c.p := by
      have : (f : ℤ) ∣ c.p := ⟨-deg c.F₁ w.P ((w.g ^ c.p : Gal c.F) : G), by linarith⟩
      exact ((Nat.dvd_prime c.pp).1 (by exact_mod_cast this)).resolve_left f1
    rw [fp] at es d
    have hp : (c.p : ℤ) ≠ 0 := by exact_mod_cast c.pp.ne_zero
    have dd : deg c.F₁ w.P ((w.g ^ c.p : Gal c.F) : G) = -1 :=
      mul_left_cancel₀ hp (by rw [← d]; ring)
    have ev := gen _ gm dd
    rw [es] at ev
    exact ⟨sp, fun h => absurd h h1, ev⟩
end
end SO.ArtinCharacterPowers
end
end
end AdmissibleClasses.P

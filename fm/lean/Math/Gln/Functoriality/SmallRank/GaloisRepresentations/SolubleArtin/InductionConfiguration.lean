import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.ExactnessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionConfiguration
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem unramified_loc_of_trivial_on_inertia (hA : ArtinReciprocityForCharacters) {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (hχ : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η)
    {P : Ideal Zb} (hP : P.IsMaximal) (hI : ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (PolarisedDeformation.pt k P hP).v) := by
  intro u hu
  obtain ⟨g, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k P hP) u
  have e : ‖((weilReciprocityMap (PolarisedDeformation.pt k P hP) g : (PolarisedDeformation.pt k P hP).Kˣ) : (PolarisedDeformation.pt k P hP).K)‖ = SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v ^ (-(-deg (PolarisedDeformation.pt k P hP).k (PolarisedDeformation.pt k P hP).P g)) := by
    rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k P hP) g)
  have d0 : deg (PolarisedDeformation.pt k P hP).k (PolarisedDeformation.pt k P hP).P g = 0 := by
    rw [hu, neg_neg] at e
    have q1 := SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt k P hP).v
    exact (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 e.symm
  have gi : (g : G) ∈ LocalInertiaGroup (PolarisedDeformation.pt k P hP).k (PolarisedDeformation.pt k P hP).P := (WeilDeligneTheory.weil.ker _ _ g.2).1.1 d0
  have gE : (g : G) ∈ Gal k := (Subgroup.mem_inf.1 gi).2
  have l := ((hA k).2.2 χ η hχ a).2 P hP ⟨g, gE⟩ g rfl
  rw [hI ⟨g, gE⟩ (Subgroup.mem_inf.1 gi).1] at l
  exact l.symm

theorem val_of (hA : ArtinReciprocityForCharacters) {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (hχ : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η)
    {P : Ideal Zb} (hP : P.IsMaximal) (U : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (PolarisedDeformation.pt k P hP).v)) (g : Gal k) (hg : (g : G) ∈ WW k P) :
    (χ g : ℂ) = ((η.loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) ^ (-deg k P g) := by
  have c := LocalLanglandsCorrespondence.ml.chQ_unramified (PolarisedDeformation.pt k P hP) (η.loc _) U hg
  rw [chQ, subgroupExtendByZero_of_mem₂ _ hg] at c
  have e := ((hA k).2.2 χ η hχ a).2 P hP g ⟨g, hg⟩ rfl
  rw [e]
  exact c

section
variable (c : Cfg)
theorem kerη (g : Gal c.F) : c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁ := c.C.eta.choose_spec.1 g
theorem isArtin_eta : AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec.2
theorem ker_eq : c.sys.η.ker = RelativeGaloisSubgroup c.F c.F₁ := by
  ext g
  rw [MonoidHom.mem_ker, kerη]
  rfl
theorem flη : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g h => (kerη c g).2 h⟩
theorem normal₁ : (RelativeGaloisSubgroup c.F c.F₁).Normal := by
  rw [← ker_eq]; exact MonoidHom.normal_ker _
theorem gal_over : GalOver c.F c.M := by
  obtain ⟨le, -, hn, -⟩ := c.sol
  refine ⟨le, fun g hg h hh => ?_⟩
  have : (⟨h, IntermediateField.fixingSubgroup_le le hh⟩ : Gal c.F) ∈ (Gal c.M).subgroupOf (Gal c.F) := hh
  exact hn.conj_mem _ this ⟨g, hg⟩
theorem finite_quotient_relativeGaloisSubgroup : Finite (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.F₁) := by
  obtain ⟨ξ, hξ, -⟩ := c.C.hom
  have : NeZero c.p := ⟨c.pp.ne_zero⟩
  have e : RelativeGaloisSubgroup c.F c.F₁ = ξ.ker := by
    ext g
    rw [MonoidHom.mem_ker, hξ]
    rfl
  rw [e]
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective ξ)
theorem rank_lt : c.F₁.relfinrank c.M < c.F.relfinrank c.M := by
  have e := IntermediateField.relfinrank_mul_relfinrank c.C.le c.le
  have p : c.F.relfinrank c.M ≠ 0 := fun h => by
    have d := IntermediateField.relfinrank_dvd_of_le_left (C := c.M) (bot_le : (⊥ : Fld) ≤ c.F)
    rw [h, zero_dvd_iff, IntermediateField.relfinrank_bot_left] at d
    exact Module.finrank_pos.ne' d
  have o : c.F.relfinrank c.F₁ ≠ 1 := fun h => by
    have l : c.F₁ ≤ c.F := IntermediateField.relfinrank_eq_one_iff.1 h
    obtain ⟨ξ, hξ, h1⟩ := c.C.hom
    have : Fact (1 < c.p) := ⟨c.pp.one_lt⟩
    have m : ξ ⟨c.s, c.C.mem⟩ = 1 := (hξ _).2 (IntermediateField.fixingSubgroup_le l c.C.mem)
    rw [h1] at m
    exact one_ne_zero (Multiplicative.ofAdd.injective m)
  have z : c.F.relfinrank c.F₁ ≠ 0 := fun h => p (by rw [← e, h, zero_mul])
  have t : 2 ≤ c.F.relfinrank c.F₁ := by omega
  have q : 0 < c.F₁.relfinrank c.M := Nat.pos_of_ne_zero fun h => p (by rw [← e, h, mul_zero])
  calc c.F₁.relfinrank c.M < 2 * c.F₁.relfinrank c.M := by omega
    _ ≤ c.F.relfinrank c.F₁ * c.F₁.relfinrank c.M := Nat.mul_le_mul_right _ t
    _ = _ := e
theorem tc₁ : IsTowerOverCMField c.F₁ := by
  obtain ⟨k, nk, m, cm, tw⟩ := c.tc
  exact ⟨k, nk, m + 1, cm, PrimeCyclicTowerLe.step m k c.F c.F₁ c.p c.s c.σ c.η c.C tw c.pp⟩
theorem sol₁ (hT : TwF) : SolStep c.F₁ c.M := by
  have := (hT.2.2.2.1 c.F c.M c.F₁ inferInstance c.C.le c.sol).1
  rwa [sup_eq_left.2 c.le] at this
theorem adm (hT : TwF) : Adm c.F := ((hT.2.2.2.2.2.1 c.F).2.1) (Or.inr c.tc)

variable {c} {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}
theorem exists_trivializing_field_and_transitive_and_regular (he : c.sys.Ok e) : Finite X ∧ Fix X (RelativeGaloisSubgroup c.F c.M) ∧ (∃ L : Fld, FiniteDimensional ℚ L ∧ e.Kill (RelativeGaloisSubgroup c.F L)) ∧
    Trs X (⊤ : Subgroup (Gal c.F)) ∧ e.Reg (RelativeGaloisSubgroup c.F c.M) := by
  obtain ⟨⟨f, x, N, ⟨L, hL, -, rfl⟩, k⟩, t, r⟩ := he
  exact ⟨f, x, ⟨L, hL, k⟩, t, r⟩
theorem stab (x : X) (hT : Trs X (⊤ : Subgroup (Gal c.F))) (hn : ¬ Trs X c.sys.η.ker) :
    MulAction.stabilizer (Gal c.F) x ≤ RelativeGaloisSubgroup c.F c.F₁ := by
  obtain ⟨ξ, hξ, -⟩ := c.C.hom
  rw [ker_eq] at hn
  exact stab_le c.pp ξ _ (fun g => hξ g) x hT hn

theorem match₁ (hM : MonomialRepresentationOfCocycle) (hT : TwF) (hA : MtA) {n : ℕ} (ih : SolubleStepInductionHypothesis n) (hc : c.F.relfinrank c.M ≤ n) [Finite X]
    {L : Fld} (hL : FiniteDimensional ℚ L) (hK : e.Kill (RelativeGaloisSubgroup c.F L)) (hf : Fix X (RelativeGaloisSubgroup c.F c.M)) (hR : e.Reg (RelativeGaloisSubgroup c.F c.M)) (x : X) :
    ∃ π : CF c.F₁, MatchesAlmostEverywhere₂ {π} (subgroupExtendByZero₃ (chO e (RelativeGaloisSubgroup c.F c.F₁) x)) ∧ Chf c.F₁ (subgroupExtendByZero₃ (chO e (RelativeGaloisSubgroup c.F c.F₁) x)) := by
  obtain ⟨-, m, ρ, fl, co, tr, irr⟩ := hM c.F c.F₁ c.M L X e x c.C.le c.le (gal_over c) hL hK hf
  obtain ⟨π, hπ⟩ := ih c.F₁ c.M (tc₁ c) (sol₁ c hT) ((rank_lt c).trans_le hc) m ρ fl (irr hR) co
  refine ⟨π, (hA c.F₁ {π} {π} _ _ hπ).1 fun g hg => (tr g hg).symm, m, ρ, fl, fun g => ?_⟩
  rw [← tr g g.2, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ g.2]
end
end SolubleTowers.InductionConfiguration
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open InductionConfiguration

theorem axI (hM : MonomialRepresentationOfCocycle) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hB : MtB) (hV : VirtualIrreducibleCuspidal) (hG : VAg) (hT : TwF) : AxI := by
  intro n ih c hc X _ e he hn
  obtain ⟨hf, hfix, ⟨L, hL, hK⟩, hTr, hR⟩ := exists_trivializing_field_and_transitive_and_regular he
  obtain ⟨x⟩ := hTr.1
  have hs := stab x hTr hn
  obtain ⟨π₁, m₁, ch₁⟩ := match₁ hM hT hA ih hc hL hK hfix hR x
  obtain ⟨hAI, hBC, -⟩ := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c hT)
  obtain ⟨A, uA, wA, -⟩ := hAI π₁ (m₁.1 π₁ (Multiset.mem_singleton_self _))
  have mA := ((hB c.F c.F₁ c.C.le A {π₁} _).2 ch₁ m₁ uA).1 wA
  have := normal₁ c
  have := finite_quotient_relativeGaloisSubgroup c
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

namespace InductionConfiguration
variable {c : Cfg} {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}

theorem exists_descent_of_transitive_ker (hM : MonomialRepresentationOfCocycle) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hE : Eig) (hT : TwF) {n : ℕ} (ih : SolubleStepInductionHypothesis n) (hc : c.F.relfinrank c.M ≤ n)
    (he : c.sys.Ok e) (ht : Trs X c.sys.η.ker) : ∃ y, c.sys.Dn y e.ch := by
  obtain ⟨hf, hfix, ⟨L, hL, hK⟩, hTr, hR⟩ := exists_trivializing_field_and_transitive_and_regular he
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

theorem satake_eq_twist_of_descents (I : AutomorphicTensorProduct.In) (hA : MtA) (hArt : ArtinReciprocityForCharacters) (hR : Ref) (he : c.sys.Ok e) (y y' : CF c.F)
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
end InductionConfiguration

theorem axE (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hE : Eig) (hT : TwF) (hArt : ArtinReciprocityForCharacters) (hR : Ref) (hI : AxI) : AxE := by
  intro n ih c hc
  refine ⟨fun X _ e he => ?_, fun X _ e he y y' d d' => satake_eq_twist_of_descents I hA hArt hR he y y' d d', fun X _ e he y d => ?_⟩
  · by_cases ht : Trs X c.sys.η.ker
    · exact exists_descent_of_transitive_ker hM hAC hA hE hT ih hc he ht
    · obtain ⟨y, d, -⟩ := hI n ih c hc X e he ht
      exact ⟨y, d⟩
  · have := (exists_trivializing_field_and_transitive_and_regular he).1
    exact inv_all I hA hE hR he y d
end SolubleTowers
end
end

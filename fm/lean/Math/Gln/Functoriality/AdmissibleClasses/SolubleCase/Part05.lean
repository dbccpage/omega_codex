import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part04
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.DescentFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
namespace AdmissibleClasses.P.SO.SystemTensorProducts
export _root_.SolubleTowers.At (it gal_over cocycle_character_eq_of_trivial un1 tt_one)
end AdmissibleClasses.P.SO.SystemTensorProducts
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MonomialRepresentationOfCocycle Coc Chf ExU WXb PrimeWithFrobenius MtE)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.SystemTensorProducts
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
section gen
variable {Γ : Type} [Group Γ] {Z X X' : Type} [MulAction Γ Z] [MulAction Γ X] [MulAction Γ X']
end gen
section isob
variable {k k' : Fld} [NumberField k] [NumberField k']
end isob
section tw
open _root_.BaseChangeAndInduction.TwistActionPoleCount
variable {k : Fld} [NumberField k]
end tw
section cfg
open _root_.BaseChangeAndInduction.TwistActionPoleCount
variable (c : Cfg)
theorem eta_u : c.η.cusp.Unitary := hecke_cusp_unitary_of_norm_eq_one (eta_norm c.pp.pos (eta_pow AutomorphicTensorProduct.places c.C c.pp))
theorem per (a : CF c.F) : (HeckePowerTwist c.η 1)^[c.p] a = a := by
  rw [it, Tt_fix_iff]
  exact PotentialAutomorphyCyclicTowers.tw_one _ fun x => Units.ext (by rw [hecke_val_pow, eta_pow AutomorphicTensorProduct.places c.C c.pp]; rfl)
theorem chf (hM : MonomialRepresentationOfCocycle) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (h : c.sys.Ok e) :
    Chf c.F₁ (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨⟨f, fx, N, ⟨L, hL, hG, rfl⟩, hk⟩, ⟨⟨x⟩, _⟩, _⟩ := h
  haveI := f
  exact (hM c.F c.F₁ c.M L X e x c.C.le c.le (gal_over c.sol) hL hk fx).1
theorem tempered_descent_of_good (hU : ExU) (hXb : WXb) (hR : Ref) (hM : MonomialRepresentationOfCocycle) {X : Type} [MulAction (Gal c.F) X]
    (e : Coc (Gal c.F) X) (h : c.sys.Ok e) (y : CF c.F) (hy : c.sys.Dn y e.ch) (w : PrimeWithFrobenius c.F)
    (g : c.sys.Good e w) : CMBaseChange.Tp {y} w.v := by
  have hS := ((hR c X e h).1 y w hy g).1
  obtain ⟨uy, Y, wb, mt⟩ := hy
  have iner : ∀ a ∈ LocalInertiaGroup c.F₁ w.P, subgroupExtendByZero₃ e.ch a = subgroupExtendByZero₃ e.ch 1 := fun a ha => by
    have a1 : a ∈ Gal c.F := IntermediateField.fixingSubgroup_le c.C.le ha.2
    rw [subgroupExtendByZero_of_mem₂ _ a1, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
    exact cocycle_character_eq_of_trivial e _ (g.2 ⟨a, a1⟩ (Subgroup.mem_subgroupOf.2 ha.1))
  have t := (hU c.F₁ Y (subgroupExtendByZero₃ e.ch) w.P w.hP (chf c hM e h) mt iner).1
  have b := (hXb c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {y} Y (PolarisedDeformation.pt c.F₁ w.P w.hP).v (un1 uy) mt.1 wb).1
  rw [PolarisedDeformation.ke.under_place_point_of_le] at b
  obtain ⟨_, e2⟩ := b hS
  refine ⟨hS, fun α hα => ?_⟩
  have m : α ^ fd c.C.le (PolarisedDeformation.pt c.F₁ w.P w.hP).v ∈ satI Y (PolarisedDeformation.pt c.F₁ w.P w.hP).v := by
    rw [e2]; exact Multiset.mem_map_of_mem (· ^ fd c.C.le (PolarisedDeformation.pt c.F₁ w.P w.hP).v) hα
  have := t.2 _ m
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos _ _).ne').1 this
theorem good_ae (hE : MtE) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (h : c.sys.Adm e) :
    ∀ᶠ v : AutomorphicTensorProduct.Pl c.F in cofinite, ∃ w : PrimeWithFrobenius c.F, w.v = v ∧ c.sys.Good e w := by
  obtain ⟨f, fx, N, ⟨L, hL, hG, rfl⟩, hk⟩ := h
  obtain ⟨h1, h2, -, -⟩ := hE c.F
  obtain ⟨B, hB⟩ := h2 L hL
  obtain ⟨B', hB'⟩ := h2 c.M inferInstance
  filter_upwards [(AutomorphicRepresentationsGL.LB.PrimesOverFinset₂ c.F B).finite_toSet.eventually_cofinite_notMem,
    (AutomorphicRepresentationsGL.LB.PrimesOverFinset₂ c.F B').finite_toSet.eventually_cofinite_notMem] with v a b
  obtain ⟨w, ew⟩ := h1 (ptV c.F v).P (ptV c.F v).max
  have i1 : Ine w.P ≤ Gal L := by rw [ew]; exact hB _ (ptV c.F v).max (AutomorphicRepresentationsGL.LB.not_mem_badPlaces_iff.1 a)
  have i2 : Ine w.P ≤ Gal c.M := by rw [ew]; exact hB' _ (ptV c.F v).max (AutomorphicRepresentationsGL.LB.not_mem_badPlaces_iff.1 b)
  have ev : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q = (ptV c.F v).P → (PolarisedDeformation.pt c.F Q hQ).v = v := by
    rintro _ _ rfl; exact (TotallyRealFunctoriality.ArtinLocalParameters₃.place_eq_place_point v).symm
  exact ⟨w, ev _ _ ew, fun a ha => Subgroup.mem_subgroupOf.2 (i2 (Subgroup.mem_subgroupOf.1 ha)),
    fun n hn => hk n (Subgroup.mem_subgroupOf.2 (i1 (Subgroup.mem_subgroupOf.1 hn)))⟩
theorem tempered_almostEverywhere_descent (hE : MtE) (hU : ExU) (hXb : WXb) (hR : Ref) (hM : MonomialRepresentationOfCocycle) {X : Type} [MulAction (Gal c.F) X]
    (e : Coc (Gal c.F) X) (h : c.sys.Ok e) (y : CF c.F) (hy : c.sys.Dn y e.ch) : CMBaseChange.IsTemperedAlmostEverywhere₃ {y} :=
  (good_ae c hE e h.1).mono fun v ⟨w, ew, g⟩ => ew ▸ tempered_descent_of_good c hU hXb hR hM e h y hy w g
theorem unitary_weakBaseChange_iterate_twist (I : AutomorphicTensorProduct.In) (a : CF c.F) (Y : Isob c.F₁) (u : a.f.Unitary) (uY : AutomorphicTensorProduct.Unit Y)
    (w : WBC c.C.le {a} Y) (j : ℕ) : ((HeckePowerTwist c.η 1)^[j] a).f.Unitary ∧ WBC c.C.le {(HeckePowerTwist c.η 1)^[j] a} Y := by
  rw [it]
  have un : ∀ j, (HeckePowerTwist c.η j a).f.Unitary := fun j => unitary_twist_pow c.η (eta_u c) u j
  refine ⟨un j, ?_⟩
  induction j with
  | zero => rw [Tt_zero]; exact w
  | succ j ih =>
    have := ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {HeckePowerTwist c.η j a} {HeckePowerTwist c.η j a} Y Y (un1 (un j)) (un1 (un j)) uY uY).1 ih).2.1
    rw [Tt_add, tt_one]
    simpa [twI] using this
end cfg
end SO.SystemTensorProducts
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MtA WXb WXt ExU Eig MonomialRepresentationOfCocycle EqualOrbitSums MtE MatchesAlmostEverywhere₂)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SystemTensorProducts
export _root_.SolubleTowers.At (adm_prod admissible_orb un1 exists_unitary_weakBaseChange tens_pow weakBaseChange_finset_sum twistOrbit_eq_sum_iterate sat_sum)
end AdmissibleClasses.P.SO.SystemTensorProducts
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace SystemTensorProducts
open _root_.BaseChangeAndInduction.TwistActionPoleCount
theorem system_tensor_of_hypotheses (I : AutomorphicTensorProduct.In) (hA : MtA) (hAC : ArthurClozelCyclic) (hT : TwF) (hTP : TPu) (hXb : WXb) (hXt : WXt) (hU : ExU) (hEg : Eig)
    (hM : MonomialRepresentationOfCocycle) (hO : EqualOrbitSums) (hE : MtE) (hR : Ref) (hB : AxB) (c : Cfg) (hEx : c.sys.DescentExists) : c.sys.TensorDescent := by
  intro X _ e he X' _ e' he' hreg y y' hy hy'
  have f1 := he.1.1
  have f2 := he'.1.1
  have aE : c.sys.Adm (e.prod e') := adm_prod c.sys (hB c).1 e e' he.1 he'.1
  have horbitsValid : ∀ o : MulAction.orbitRel.Quotient (Gal c.F) (X × X'), c.sys.Ok ((e.prod e').orb o.out) :=
    fun o => admissible_orb _ _ aE hreg _
  letI : Fintype (MulAction.orbitRel.Quotient (Gal c.F) (X × X')) := Fintype.ofFinite _
  have hz : ∀ o : MulAction.orbitRel.Quotient (Gal c.F) (X × X'),
      ∃ y : CF c.F, c.sys.Dn y ((e.prod e').orb o.out).ch := fun o => hEx _ _ (horbitsValid o)
  choose z₀ hz₀ using hz
  have u₀ : ∀ o, (z₀ o).f.Unitary := fun o => (hz₀ o).1
  have hY : ∀ o, ∃ Y, WBC c.C.le {z₀ o} Y ∧ MatchesAlmostEverywhere₂ Y (subgroupExtendByZero₃ ((e.prod e').orb o.out).ch) := fun o => (hz₀ o).2
  choose Yo wYo mYo using hY
  obtain ⟨uy, Y, wY, mY⟩ := id hy
  obtain ⟨uy', Y', wY', mY'⟩ := id hy'
  obtain ⟨Z, uZ, wZ⟩ := hTP c.F (Or.inr c.tc) {y} {y'} (un1 uy) (un1 uy') (tempered_almostEverywhere_descent c hE hU hXb hR hM e he y hy)
  have ad : Adm c.F := (hT.2.2.2.2.2.1 c.F).2.1 (Or.inr c.tc)
  have hac := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp ad
  obtain ⟨Z', uZ', wZ'⟩ := exists_unitary_weakBaseChange (k' := c.F₁) I c.C.le hac.2.1 Z uZ
  have wT : IsWeakTensorProduct₂ Y Y' Z' := by
    have e1 : ∀ᶠ w : AutomorphicTensorProduct.Pl c.F₁ in cofinite, satI Z (und c.C.le w) =
        tens (satI {y} (und c.C.le w)) (satI {y'} (und c.C.le w)) := BaseChangeAndInduction.eventually_placeUnder wZ
    filter_upwards [e1, wZ', wY, wY'] with w a b d f
    rw [b, a, tens_pow, d, f]
    rfl
  have hprod := (hA c.F₁ Y Y' (subgroupExtendByZero₃ e.ch) (subgroupExtendByZero₃ e'.ch) mY).2.2.2.2.2.2.2.1 Z' mY' uZ'
  have gF : ∀ {g : G}, g ∈ Gal c.F₁ → g ∈ Gal c.F := fun hg => IntermediateField.fixingSubgroup_le c.C.le hg
  have mZ : MatchesAlmostEverywhere₂ Z' (subgroupExtendByZero₃ (e.prod e').ch) := (hA c.F₁ Z' 0 _ (subgroupExtendByZero₃ (e.prod e').ch) (hprod.1 wT)).1 fun g hg => by
    rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ (gF hg), subgroupExtendByZero_of_mem₂ _ (gF hg), subgroupExtendByZero_of_mem₂ _ (gF hg)]
    exact ((hEg.2 (Gal c.F) X e ⟨g, gF hg⟩).2.2.2.2.2.1 X' e').1
  have mS : ∀ s : Finset (MulAction.orbitRel.Quotient (Gal c.F) (X × X')),
      MatchesAlmostEverywhere₂ (∑ o ∈ s, Yo o) (∑ o ∈ s, subgroupExtendByZero₃ ((e.prod e').orb o.out).ch) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact (hA c.F₁ Y Y' (subgroupExtendByZero₃ e.ch) (subgroupExtendByZero₃ e'.ch) mY).2.2.2.2.2.2.2.2.2.2.2
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hA c.F₁ _ _ _ _ (mYo a)).2.2.2.1 ih
  have mS' : MatchesAlmostEverywhere₂ (∑ o, Yo o) (subgroupExtendByZero₃ (e.prod e').ch) := (hA c.F₁ _ 0 _ (subgroupExtendByZero₃ (e.prod e').ch) (mS Finset.univ)).1 fun g hg => by
    rw [Finset.sum_apply, subgroupExtendByZero_of_mem₂ _ (gF hg), (hEg.2 (Gal c.F) (X × X') (e.prod e') ⟨g, gF hg⟩).2.2.2.1,
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun o _ => (subgroupExtendByZero_of_mem₂ _ (gF hg)).symm
  have eZ : Z' = ∑ o, Yo o := (hA c.F₁ Z' _ (subgroupExtendByZero₃ (e.prod e').ch) 0 mZ).2.2.1 mS'
  have eZs : (Finset.univ.val.map z₀ : Isob c.F) = ∑ o, ({z₀ o} : Isob c.F) := by
    rw [Finset.sum_eq_multiset_sum]
    have := Multiset.sum_map_singleton (Finset.univ.val.map z₀)
    rw [Multiset.map_map] at this
    exact this.symm
  have wS : WBC c.C.le (Finset.univ.val.map z₀ : Isob c.F) Z' := by
    rw [eZs, eZ]; exact weakBaseChange_finset_sum I c.C.le _ _ _ wYo
  have uS : AutomorphicTensorProduct.Unit (Finset.univ.val.map z₀ : Isob c.F) := fun π hπ => by
    obtain ⟨o, _, rfl⟩ := Multiset.mem_map.1 hπ
    exact u₀ o
  have orb : twistOrbitSum c.η c.p Z = twistOrbitSum c.η c.p (Finset.univ.val.map z₀) :=
    ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp Z _ Z' Z' uZ uS uZ' uZ').1 wZ').2.2.2.1 wS
  rw [twistOrbit_eq_sum_iterate, twistOrbit_eq_sum_iterate] at orb
  obtain ⟨ee, hee⟩ := hO (CF c.F) _ (HeckePowerTwist c.η 1) c.p Z z₀ c.pp.pos (per c) orb
  refine ⟨fun o => (HeckePowerTwist c.η 1)^[ee o] (z₀ o), fun o => ?_, fun w g g' => ?_⟩
  · obtain ⟨a, b⟩ := unitary_weakBaseChange_iterate_twist c I (z₀ o) (Yo o) (u₀ o) (mYo o).1 (wYo o) (ee o)
    exact ⟨a, Yo o, b, mYo o⟩
  · obtain ⟨_, sE⟩ := hXt c.F {y} {y'} Z w.v (un1 uy) (un1 uy') uZ wZ (tempered_descent_of_good c hU hXb hR hM e he y hy w g)
      ((hR c X' e' he').1 y' w hy' g').1
    show ∑ᶠ o, satI ({(HeckePowerTwist c.η 1)^[ee o] (z₀ o)} : Isob c.F) w.v = tens (satI {y} w.v) (satI {y'} w.v)
    rw [← sE, finsum_eq_sum_of_fintype, sat_sum, hee]
end SystemTensorProducts
theorem axT (I : AutomorphicTensorProduct.In) (hA : MtA) (hAC : ArthurClozelCyclic) (hT : TwF) (hTP : TPu) (hXb : WXb) (hXt : WXt) (hU : ExU) (hEg : Eig)
    (hM : MonomialRepresentationOfCocycle) (hO : EqualOrbitSums) (hE : MtE) (hR : Ref) (hB : AxB) : SystemTensorProperty :=
  fun _ _ c _ hEx => SystemTensorProducts.system_tensor_of_hypotheses I hA hAC hT hTP hXb hXt hU hEg hM hO hE hR hB c hEx
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (Coc MonomialRepresentationOfCocycle ExU WXb ArtinReciprocityForCharacters PrimeWithFrobenius MtE Trs RelativeGaloisSubgroup)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.ArtinCharacterPowers
export _root_.SolubleTowers.DescentFrobeniusTraces (unitary_of_artin_character unramified_loc_of_artin_trivial_on_inertia val_unif ex_stab ex_nz gal_of_sol gal_over_sup deg_zpow cocycle_character_mul_left_of_kill)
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
variable {k : Fld} [NumberField k]
section
variable (c : Cfg) {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}
theorem tw_step (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hA : ArtinReciprocityForCharacters) (ok : c.sys.Ok e) {y : CF c.F} (hy : c.sys.Dn y e.ch) :
    ∃ y', c.sys.Dn y' e.ch ∧ ∀ w, c.sys.Good e w → c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η w.g : ℂ) * ·) := by
  have core0 := fun (w : PrimeWithFrobenius c.F) (g : c.sys.Good e w) => (core c hM hU hX ok hy g).1
  obtain ⟨hu, Y, wb, mt⟩ := hy
  have uH : UH c.η := unitary_of_artin_character hA (finiteLevel_cyclicCharacter c) (isArtin_cyclicCharacter c)
  have uy : AutomorphicTensorProduct.Unit ({y} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact hu
  have p := ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {y} {y} Y Y uy uy mt.1 mt.1).1 wb).2.1
  refine ⟨cf (y.f.tw c.η) y.2, ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ uH hu, Y, p, mt⟩, fun w g => ?_⟩
  have s : (y.f.loc w.v).Sph := core0 w g y (Multiset.mem_singleton_self y)
  have hI : ∀ i : Gal c.F, (i : G) ∈ Ine w.P → c.sys.η i = 1 := fun i hi =>
    (eta_ker c i).2 (inertia_inf_gal_le_of_good c g ⟨hi, i.2⟩)
  obtain ⟨z, hz⟩ := BaseChangeAndInduction.Ai.unr_nu (unramified_loc_of_artin_trivial_on_inertia hA (finiteLevel_cyclicCharacter c) (isArtin_cyclicCharacter c) w.P w.hP hI)
  have s' := (CMBaseChange.sph_tw I y hu c.η hz s).1
  have e1 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob y.f y.2 c.η s s'
  have e2 := val_unif hA (finiteLevel_cyclicCharacter c) (isArtin_cyclicCharacter c) w hI
  show satI {cf (y.f.tw c.η) y.2} w.v = (satI {y} w.v).map _
  simp only [satI, Multiset.singleton_bind]
  refine e1.trans (Multiset.map_congr rfl fun a _ => ?_)
  rw [e2]
  exact mul_comm _ _
theorem tw_iter (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hA : ArtinReciprocityForCharacters) (ok : c.sys.Ok e) {y : CF c.F} (hy : c.sys.Dn y e.ch) (j : ℕ) :
    ∃ y', c.sys.Dn y' e.ch ∧ ∀ w, c.sys.Good e w → c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η w.g : ℂ) ^ j * ·) := by
  induction j with
  | zero => exact ⟨y, hy, fun w _ => by simp⟩
  | succ j ih =>
    obtain ⟨y₁, d₁, h₁⟩ := ih
    obtain ⟨y₂, d₂, h₂⟩ := tw_step c I hM hU hX hA ok d₁
    refine ⟨y₂, d₂, fun w g => ?_⟩
    rw [h₂ w g, h₁ w g, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp]; ring
theorem inert (hE : MtE) (ok : c.sys.Ok e) (hk : Trs X c.sys.η.ker) (L : Fld) (T : Finset (AutomorphicTensorProduct.Pl c.F)) (fL : FiniteDimensional ℚ L)
    (gL : GalOver c.F L) : ∃ w : PrimeWithFrobenius c.F, w.v ∉ T ∧ Ine w.P ⊓ Gal c.F ≤ Gal L ∧ c.sys.Good e w ∧ c.sys.η w.g ≠ 1 ∧ e.ch w.g ≠ 0 := by
  obtain ⟨⟨fin, fix, N, ⟨L₀, fL₀, gL₀, rfl⟩, kill⟩, tr, reg⟩ := ok
  have := fin
  obtain ⟨g₀, h₀⟩ := eta_ne c
  obtain ⟨h, x₀, hh, fx⟩ := ex_stab hk h₀
  obtain ⟨a, aA, nz⟩ := ex_nz e fix reg fx
  have gM := gal_of_sol c.sol
  have ηa : c.sys.η a = 1 := (eta_ker c a).2 (IntermediateField.fixingSubgroup_le c.le (Subgroup.mem_subgroupOf.1 aA))
  have ηg : c.sys.η (h * a) ≠ 1 := by rwa [map_mul, ηa, mul_one]
  obtain ⟨B, hB⟩ := (hE c.F).2.2.1 T
  have fN : FiniteDimensional ℚ ((L ⊔ L₀ ⊔ c.M : Fld)) := by
    have : FiniteDimensional ℚ ((L ⊔ L₀ : Fld)) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  have gN : GalOver c.F (L ⊔ L₀ ⊔ c.M) := gal_over_sup (gal_over_sup gL gL₀) gM
  obtain ⟨P, hP, off, ine, φ, fr, m⟩ := (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) c.F (L ⊔ L₀ ⊔ c.M) fN gN ((h * a)⁻¹ : Gal c.F).1 (Subtype.prop _)
    (B.filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  have le1 : Gal (L ⊔ L₀ ⊔ c.M) ≤ Gal L := IntermediateField.fixingSubgroup_le (le_sup_left.trans le_sup_left)
  have le2 : Gal (L ⊔ L₀ ⊔ c.M) ≤ Gal L₀ := IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have le3 : Gal (L ⊔ L₀ ⊔ c.M) ≤ Gal c.M := IntermediateField.fixingSubgroup_le le_sup_right
  have φW : φ ∈ WW c.F P := Subgroup.subset_closure fr
  have φF : φ ∈ Gal c.F := fr.1
  have d1 : deg c.F P φ = 1 := ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt c.F P hP) φ φW).2).2 fr
  have dφ : deg c.F P φ⁻¹ = -1 := by
    have := deg_zpow P hP φW (-1)
    rw [zpow_neg_one, d1] at this
    simpa using this
  let w : PrimeWithFrobenius c.F := ⟨P, hP, ⟨φ⁻¹, inv_mem φF⟩, inv_mem φW, dφ⟩
  let n : Gal c.F := ⟨φ⁻¹, inv_mem φF⟩ * (h * a)⁻¹
  have nN : (n : G) ∈ Gal (L ⊔ L₀ ⊔ c.M) := m
  have wg : w.g = n * (h * a) := (inv_mul_cancel_right _ _).symm
  have hn : c.sys.η n = 1 := (eta_ker c n).2 (IntermediateField.fixingSubgroup_le (c.le) (le3 nN))
  have k0 : n ∈ RelativeGaloisSubgroup c.F L₀ := Subgroup.mem_subgroupOf.2 (le2 nN)
  refine ⟨w, hB P hP fun p hm hp => off p (Finset.mem_filter.2 ⟨hm, hp⟩), ine.trans le1,
    ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · exact Subgroup.mem_subgroupOf.2 (le3 (ine ⟨Subgroup.mem_subgroupOf.1 hi, i.2⟩))
  · exact kill i (Subgroup.mem_subgroupOf.2 (le2 (ine ⟨Subgroup.mem_subgroupOf.1 hi, i.2⟩)))
  · rw [wg, map_mul, hn, one_mul]; exact ηg
  · rw [wg, cocycle_character_mul_left_of_kill e kill k0]; exact nz
end
end SO.ArtinCharacterPowers
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.ArtinCharacterPowers
end AdmissibleClasses.P.SO.ArtinCharacterPowers
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MonomialRepresentationOfCocycle ExU WXb ArtinReciprocityForCharacters MtE)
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.DescentFrobeniusTraces hiding eta_pow eta_ker extendByZero_character_inertia_of_good chf core inertia_le_of_good inert eta_ne tw_iter tw_step config_character_isArtin config_character_hasFiniteLevel
open _root_.AdmissibleClasses.P.SO.ArtinCharacterPowers
theorem ref (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hA : ArtinReciprocityForCharacters) (hE : MtE) : Ref := by
  intro c X _ e ok
  exact ⟨fun y w hy hg => ⟨(core c hM hU hX ok hy hg).1, (core c hM hU hX ok hy hg).2.1⟩,
    fun y j hy => tw_iter c I hM hU hX hA ok hy j,
    fun hk L T fL gL => inert c hE ok hk L T fL gL⟩
theorem axP (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hE : MtE) : SystemPropertyOfUniqueness := by
  intro c hq hi X _ e ok y hy w hg
  have cr := core c hM hU hX ok hy hg
  refine ⟨cr.2.2, fun hn i => ?_⟩
  obtain ⟨y₀, d₀, m₀⟩ := hi X e ok hn
  obtain ⟨j, hj⟩ := hq X e ok y₀ y d₀ hy
  have cfh := chf c hM ok le_rfl (c.C.le.trans c.le)
  obtain ⟨-, ma⟩ := hU c.F {y₀} (subgroupExtendByZero₃ e.ch) w.P w.hP cfh m₀ (extendByZero_inertia_eq_of_good c le_rfl hg)
  have ev := ((hE c.F).2.2.2 {y₀} e.ch cfh).1 w ma i
  have e1 : ((c.sys.sat y w).map (· ^ i)).sum = (c.sys.η (w.g ^ i) : ℂ) ^ j * e.ch (w.g ^ i) := by
    rw [hj w hg, Multiset.map_map, ← ev]
    show _ = _ * ((satI {y₀} w.v).map (· ^ i)).sum
    rw [← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp, mul_pow, map_pow, Units.val_pow_eq_pow_val]
    show _ = _
    rw [← pow_mul, ← pow_mul, mul_comm j i]
    rfl
  have e2 : (c.sys.η (w.g ^ i) : ℂ) ^ j * e.ch (w.g ^ i) = e.ch (w.g ^ i) := by
    by_cases h : c.sys.η (w.g ^ i) = 1
    · rw [h, Units.val_one, one_pow, one_mul]
    · rw [cocycle_character_eq_zero_of_no_fixed e (no_fix c.pp (eta_pow c) ok.2.1 hn h), mul_zero]
  exact e1.trans e2
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
end AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
namespace AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
export _root_.SolubleTowers.In (BaseChangePreservesInfChar tc isTotallyComplex_of_le₄)
end AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (PrimeCyclicTowerLe Cmp InfCharTensorTotallyComplex SplitImaginaryQuadraticExists₂)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.TwN
export _root_.SolubleTowers.PrimeCyclicTowerLe (step refl)
end AdmissibleClasses.P.SO.TwN
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.AdmissibleCyclicExtensions
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.CharactersWithLocalConditions
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.BaseChangeAndInduction.Ar
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllUnitaryCuspFormsHaveBaseChange WeakBaseChangeInfinitesimalCharacter)
variable {k k' K : Fld} [NumberField k] [NumberField k'] [NumberField K] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem extension_property_of_prime_cyclic (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ArthurClozelTotallyComplex₂) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : Adm k)
    (c : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) : BaseChangePreservesInfChar C.le :=
  ⟨fun A u => by
    obtain ⟨A', u', w, -⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp I.wops C.le (h k k' d s σ η C hd ad c).2.1 A u
    exact ⟨A', u', w⟩, fun A A' u u' w => (O k k' d s σ η C hd c A A' u u').1 w⟩
theorem adm_up (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : Adm k) : Adm k' :=
  (T.1 1 k k' (TwN.step 0 k k k' d s σ η C (TwN.refl 0 k) hd)).2.2.2.2.2 inferInstance ad
theorem extension_property_of_quadratic_compositum (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ArthurClozelTotallyComplex₂) (cm : Cmp) (T : TwF) {E : Fld} [NumberField E] [IsCMField E] {s σ χ}
    (CE : CycExt Q0 E 2 s σ χ) (nE : ¬ E ≤ k) (ad : Adm k) (e : K = k ⊔ E) :
    ∃ l : k ≤ K, BaseChangePreservesInfChar l ∧ IsTotallyComplex K ∧ Adm K := by
  obtain ⟨t, τ, -, C⟩ := (cm Q0 E 2 s σ χ CE Nat.prime_two k K (rationals_le k) e).resolve_left nE
  have tc : IsTotallyComplex K := isTotallyComplex_of_le₄ (k := E) (e ▸ le_sup_right)
  exact ⟨C.le, extension_property_of_prime_cyclic I O h C Nat.prime_two ad (.inr ⟨rfl, tc⟩), tc, adm_up T C Nat.prime_two ad⟩
end SO.AdmissibleCyclicExtensions
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.CharactersWithLocalConditions
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.In hiding baseChangePreservesInfChar_sup_quadratic adm_up baseChangePreservesInfChar_of_cyclic
open _root_.AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
theorem infTa (I : AutomorphicTensorProduct.In) (tc : InfCharTensorTotallyComplex) (O : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter) (h : ArthurClozelTotallyComplex₂) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) : InfCharTensorAdmissible := by
  intro k _ X Z A ad uX uZ uA W φ
  obtain ⟨E, _, s₀, σ₀, χ, _, CE, -, hE⟩ := q k ∅
  obtain ⟨n1, -⟩ := T.2.2.2.2.2.2 k E
  obtain ⟨l, g, t1, -⟩ := extension_property_of_quadratic_compositum I O h cm T CE (hE k le_rfl).1 ad (K := k ⊔ E) rfl
  obtain ⟨X', uX', wX⟩ := g.1 X uX
  obtain ⟨Z', uZ', wZ⟩ := g.1 Z uZ
  obtain ⟨A', uA', wA⟩ := g.1 A uA
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext l φ
  rw [← g.2 X X' uX uX' wX, ← g.2 Z Z' uZ uZ' wZ, ← g.2 A A' uA uA' wA]
  refine tc _ X' Z' A' uX' uZ' uA' ?_ ψ
  filter_upwards [wX, wZ, wA, BaseChangeAndInduction.eventually_placeUnder (h := l) W] with w a b c e
  rw [a, b, c, e]
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_pow]
end SO
end
end
end AdmissibleClasses.P

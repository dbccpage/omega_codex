import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.At
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section gen
variable {Γ : Type} [Group Γ] {Z X X' : Type} [MulAction Γ Z] [MulAction Γ X] [MulAction Γ X']
theorem admissible_orb (S : Sys Γ) (E : Coc Γ Z) (a : S.Adm E) (r : E.Reg S.A) (x : Z) : S.Ok (E.orb x) := by
  obtain ⟨f, fx, N, hN, hk⟩ := a
  haveI := f
  refine ⟨⟨inferInstance, fun b hb y => Subtype.ext (fx b hb y.1), N, hN,
    fun n hn y => ⟨Subtype.ext (hk n hn y.1).1, (hk n hn y.1).2⟩⟩, ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩
    refine ⟨g' * g⁻¹, trivial, Subtype.ext ?_⟩
    show (g' * g⁻¹) • (g • x) = g' • x
    simp [mul_smul]
  · intro y y' h
    exact Subtype.ext (r _ _ h)
theorem adm_prod (S : Sys Γ) (b : S.Base) (e : Coc Γ X) (e' : Coc Γ X') (a : S.Adm e) (a' : S.Adm e') :
    S.Adm (e.prod e') := by
  obtain ⟨f, fx, N, hN, hk⟩ := a
  obtain ⟨f', fx', N', hN', hk'⟩ := a'
  haveI := f
  haveI := f'
  refine ⟨inferInstance, fun g hg y => Prod.ext (fx g hg y.1) (fx' g hg y.2), N ⊓ N',
    (b.2.2.2.2.2.1 N hN).2.2 N' hN', fun n hn y => ⟨Prod.ext (hk n hn.1 y.1).1 (hk' n hn.2 y.2).1, ?_⟩⟩
  show e.1 n y.1 * e'.1 n y.2 = 1
  rw [(hk n hn.1 y.1).2, (hk' n hn.2 y.2).2, one_mul]
theorem cocycle_character_eq_of_trivial (c : Coc Γ X) (g : Γ) (h : ∀ x, g • x = x ∧ c.1 g x = 1) : c.ch g = c.ch 1 := by
  have one : ∀ x, c.1 1 x = 1 := fun x => by
    have := c.cocycle_mul₂ 1 1 x
    rw [mul_one, one_smul] at this
    exact mul_left_cancel (a := c.1 1 x) (by rw [mul_one]; exact this.symm)
  unfold Coc.ch
  exact finsum_congr fun x => by simp [h x, one x]
end gen
theorem gal_over {k K : Fld} (h : SolStep k K) : GalOver k K := by
  obtain ⟨le, _, nrm, _⟩ := h
  refine ⟨le, fun g hg a ha => ?_⟩
  have a' : a ∈ Gal k := IntermediateField.fixingSubgroup_le le ha
  have := nrm.conj_mem ⟨a, a'⟩ (Subgroup.mem_subgroupOf.2 ha) ⟨g, hg⟩
  exact Subgroup.mem_subgroupOf.1 this
section isob
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem un1 {a : CF k} (u : a.f.Unitary) : AutomorphicTensorProduct.Unit ({a} : Isob k) := fun π h => by
  rw [Multiset.mem_singleton.1 h]; exact u
theorem weakBaseChange_zero (h : k ≤ k') : WBC h (0 : Isob k) (0 : Isob k') :=
  Filter.Eventually.of_forall fun w => by simp [satI]
theorem weakBaseChange_finset_sum (I : AutomorphicTensorProduct.In) (h : k ≤ k') {ι : Type} (s : Finset ι) (A : ι → Isob k) (A' : ι → Isob k')
    (H : ∀ i, WBC h (A i) (A' i)) : WBC h (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using weakBaseChange_zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((I.wops _ _ h _ _ _ _).2 (H a)).1 ih
theorem exists_unitary_weakBaseChange (I : AutomorphicTensorProduct.In) (h : k ≤ k') (hb : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange h) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) :
    ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun π hπ => by simp at hπ, weakBaseChange_zero h⟩
  | cons a s ih =>
    obtain ⟨A', uA', w⟩ := ih fun π hπ => u π (Multiset.mem_cons_of_mem hπ)
    obtain ⟨B, uB, wB, _⟩ := hb a (u a (Multiset.mem_cons_self _ _))
    refine ⟨B + A', fun π hπ => (Multiset.mem_add.1 hπ).elim (uB π) (uA' π), ?_⟩
    rw [← Multiset.singleton_add]
    exact ((I.wops _ _ h _ _ _ _).2 wB).1 w
theorem tens_pow (s t : Multiset ℂ) (f : ℕ) : (tens s t).map (· ^ f) = tens (s.map (· ^ f)) (t.map (· ^ f)) := by
  simp [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, mul_pow, Function.comp_def]
end isob
section tw
open BaseChangeAndInduction.TwistActionPoleCount
variable {k : Fld} [NumberField k]
theorem it (η : Hecke k) (j : ℕ) (a : CF k) : (HeckePowerTwist η 1)^[j] a = HeckePowerTwist η j a := by
  induction j with
  | zero => exact (Tt_zero η a).symm
  | succ j ih => rw [Function.iterate_succ_apply', ih]; exact (Tt_add η j 1 a).symm
theorem tt_one (η : Hecke k) (a : CF k) : HeckePowerTwist η 1 a = cf (a.f.tw η) a.2 := by
  show cf (a.f.tw (η.pow ((1 : ℕ) : ℤ))) a.2 = _
  rw [pow_one']
theorem twistOrbit_eq_sum_iterate (η : Hecke k) (p : ℕ) (A : Isob k) :
    twistOrbitSum η p A = ∑ j ∈ Finset.range p, A.map (HeckePowerTwist η 1)^[j] :=
  Finset.sum_congr rfl fun j _ => Multiset.map_congr rfl fun a _ => (it η j a).symm
end tw
section cfg
open BaseChangeAndInduction.TwistActionPoleCount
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
theorem tempered_descent_at_good_place (hU : ExU) (hXb : WXb) (hR : Ref) (hM : MonomialRepresentationOfCocycle) {X : Type} [MulAction (Gal c.F) X]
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
theorem tempered_ae_descent (hE : MtE) (hU : ExU) (hXb : WXb) (hR : Ref) (hM : MonomialRepresentationOfCocycle) {X : Type} [MulAction (Gal c.F) X]
    (e : Coc (Gal c.F) X) (h : c.sys.Ok e) (y : CF c.F) (hy : c.sys.Dn y e.ch) : CMBaseChange.IsTemperedAlmostEverywhere₃ {y} :=
  (good_ae c hE e h.1).mono fun v ⟨w, ew, g⟩ => ew ▸ tempered_descent_at_good_place c hU hXb hR hM e h y hy w g
theorem unitary_and_weakBaseChange_iterate_twist (I : AutomorphicTensorProduct.In) (a : CF c.F) (Y : Isob c.F₁) (u : a.f.Unitary) (uY : AutomorphicTensorProduct.Unit Y)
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
end SolubleTowers.At
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace At
open BaseChangeAndInduction.TwistActionPoleCount
theorem sat_sum {k : Fld} [NumberField k] {J : Type} [Fintype J] (z : J → CF k) (v : AutomorphicTensorProduct.Pl k) :
    ∑ o, satI ({z o} : Isob k) v = satI (Finset.univ.val.map z) v := by
  have e : ∀ o, satI ({z o} : Isob k) v = sat ((z o).f.loc v) := fun o => by simp [satI]
  simp only [e]
  rw [Finset.sum_eq_multiset_sum]
  simp only [satI, Multiset.bind, Multiset.map_map, Multiset.join]
  rfl
theorem system_tensor_of_exists (I : AutomorphicTensorProduct.In) (hA : MtA) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hTP : TPu) (hXb : WXb) (hXt : WXt) (hU : ExU) (hEg : Eig)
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
  obtain ⟨Z, uZ, wZ⟩ := hTP c.F (Or.inr c.tc) {y} {y'} (un1 uy) (un1 uy') (tempered_ae_descent c hE hU hXb hR hM e he y hy)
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
  · obtain ⟨a, b⟩ := unitary_and_weakBaseChange_iterate_twist c I (z₀ o) (Yo o) (u₀ o) (mYo o).1 (wYo o) (ee o)
    exact ⟨a, Yo o, b, mYo o⟩
  · obtain ⟨_, sE⟩ := hXt c.F {y} {y'} Z w.v (un1 uy) (un1 uy') uZ wZ (tempered_descent_at_good_place c hU hXb hR hM e he y hy w g)
      ((hR c X' e' he').1 y' w hy' g').1
    show ∑ᶠ o, satI ({(HeckePowerTwist c.η 1)^[ee o] (z₀ o)} : Isob c.F) w.v = tens (satI {y} w.v) (satI {y'} w.v)
    rw [← sE, finsum_eq_sum_of_fintype, sat_sum, hee]
end At
theorem axT (I : AutomorphicTensorProduct.In) (hA : MtA) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hTP : TPu) (hXb : WXb) (hXt : WXt) (hU : ExU) (hEg : Eig)
    (hM : MonomialRepresentationOfCocycle) (hO : EqualOrbitSums) (hE : MtE) (hR : Ref) (hB : AxB) : TensorDescentOfExists :=
  fun _ _ c _ hEx => At.system_tensor_of_exists I hA hAC hT hTP hXb hXt hU hEg hM hO hE hR hB c hEx
end SolubleTowers
end
end

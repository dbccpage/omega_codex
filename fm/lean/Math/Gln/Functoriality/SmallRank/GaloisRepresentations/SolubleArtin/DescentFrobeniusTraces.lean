import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PointCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.DescentFrobeniusTraces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

theorem deg_zpow (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (ha : a ∈ WW k P) (n : ℤ) :
    deg k P (a ^ n) = n * deg k P a := by
  have e := map_zpow (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ (PolarisedDeformation.pt k P hP)) (⟨a, ha⟩ : (PolarisedDeformation.pt k P hP).W) n
  have e2 := congrArg Multiplicative.toAdd e
  rw [toAdd_zpow] at e2
  have e3 : deg k P (a ^ n) = n • deg k P a := e2
  rwa [smul_eq_mul] at e3
theorem place_under_place_of_prime (h : k ≤ K) (P hP) : und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt k P hP).v :=
  ((CMBaseChange.f1 k k ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.1 k K h P hP).1
theorem sub_data (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : ∃ f : ℕ, 0 < f ∧ fd h (PolarisedDeformation.pt K P hP).v = f ∧
    WW K P = WW k P ⊓ Gal K ∧ (∀ g ∈ WW K P, deg k P g = f * deg K P g) ∧
    (WW K P).relIndex (WW k P) = (LocalInertiaGroup K P).relIndex (LocalInertiaGroup k P) * f := by
  obtain ⟨e, f, f0, q, d, -, r⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩
  refine ⟨f, f0, ?_, e, d, r⟩
  have p1 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)).2.2
  have p2 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K P hP)).2.2
  rw [fd, place_under_place_of_prime h P hP]
  exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
theorem gal_of_sol {k K : Fld} (h : SolStep k K) : GalOver k K := by
  obtain ⟨l, -, n, -⟩ := h
  refine ⟨l, fun g hg x hx => ?_⟩
  have le : Gal K ≤ Gal k := IntermediateField.fixingSubgroup_le l
  have := n.conj_mem (⟨x, le hx⟩ : Gal k) (Subgroup.mem_subgroupOf.2 hx) ⟨g, hg⟩
  exact Subgroup.mem_subgroupOf.1 this
theorem extendByZero_of_mem₂ {H : Subgroup G} {f : H → ℂ} {g : G} (h : g ∈ H) : subgroupExtendByZero₃ f g = f ⟨g, h⟩ := dif_pos h

theorem eta_ker (c : Cfg) (g : Gal c.F) : c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁ := c.C.eta.choose_spec.1 g
theorem config_character_isArtin (c : Cfg) : AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec.2
theorem config_character_hasFiniteLevel (c : Cfg) : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g h => (eta_ker c g).2 h⟩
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

theorem inertia_le_of_good {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) : Ine w.P ⊓ Gal c.F ≤ Gal c.F₁ := fun i hi => by
  have a : (⟨i, hi.2⟩ : Gal c.F) ∈ c.sys.In w := Subgroup.mem_subgroupOf.2 hi.1
  have b : i ∈ Gal c.M := Subgroup.mem_subgroupOf.1 (g.1 a)
  exact IntermediateField.fixingSubgroup_le c.le b

theorem extendByZero_character_inertia_of_good {K : Fld} (hK : c.F ≤ K) {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) :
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
  obtain ⟨tp, ma⟩ := hU c.F₁ Y (subgroupExtendByZero₃ e.ch) w.P w.hP cfh mt (extendByZero_character_inertia_of_good c c.C.le hg)
  have ui := inertia_le_of_good c hg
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
end SolubleTowers.DescentFrobeniusTraces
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
namespace SolubleTowers.DescentFrobeniusTraces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k]

theorem unitary_of_artin_character (h : ArtinReciprocityForCharacters) {χ : Gal k →* ℂˣ} {η : Hecke k} (hχ : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) : UH η := by
  obtain ⟨η', a', f⟩ := (h k).1 χ hχ
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  intro x
  have e : η.χ x = η'.χ x := (a x).trans (a' x).symm
  have e1 : (η'.χ x) ^ n = 1 := by
    have := DFunLike.congr_fun hn x
    simpa using this
  rw [e]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, e1, Units.val_one]) n0.ne'

theorem unramified_loc_of_artin_trivial_on_inertia (hA : ArtinReciprocityForCharacters) {χ : Gal k →* ℂˣ} {η : Hecke k} (fl : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) (P : Ideal Zb) (hP : P.IsMaximal)
    (hI : ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (PolarisedDeformation.pt k P hP).v) := by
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
  have l := ((hA k).2.2 χ η fl a).2 P hP ⟨g, gE⟩ g rfl
  rw [show χ ⟨g, gE⟩ = 1 from hI ⟨g, gE⟩ (Subgroup.mem_inf.1 gi).1] at l
  exact l.symm

theorem val_unif (hA : ArtinReciprocityForCharacters) {χ : Gal k →* ℂˣ} {η : Hecke k} (fl : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) (w : PrimeWithFrobenius k)
    (hI : ∀ g : Gal k, (g : G) ∈ Ine w.P → χ g = 1) : χ w.g = η.loc w.v (SymplecticTransfer.unif w.v) := by
  have u := unramified_loc_of_artin_trivial_on_inertia hA fl a w.P w.hP hI
  have l := ((hA k).2.2 χ η fl a).2 w.P w.hP w.g ⟨w.g, w.mem⟩ rfl
  rw [l]
  have e : ‖((weilReciprocityMap (PolarisedDeformation.pt k w.P w.hP) ⟨w.g, w.mem⟩ : (PolarisedDeformation.pt k w.P w.hP).Kˣ) : (PolarisedDeformation.pt k w.P w.hP).K)‖ = SymplecticTransfer.qv w.v ^ (-(1 : ℤ)) := by
    have := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k w.P w.hP) ⟨w.g, w.mem⟩)
    rw [this]
    exact congrArg _ w.dg
  simpa using u.val e

section
variable (c : Cfg) {X : Type} [MulAction (Gal c.F) X] {e : Coc (Gal c.F) X}

theorem tw_step (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hA : ArtinReciprocityForCharacters) (ok : c.sys.Ok e) {y : CF c.F} (hy : c.sys.Dn y e.ch) :
    ∃ y', c.sys.Dn y' e.ch ∧ ∀ w, c.sys.Good e w → c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η w.g : ℂ) * ·) := by
  have core0 := fun (w : PrimeWithFrobenius c.F) (g : c.sys.Good e w) => (core c hM hU hX ok hy g).1
  obtain ⟨hu, Y, wb, mt⟩ := hy
  have uH : UH c.η := unitary_of_artin_character hA (config_character_hasFiniteLevel c) (config_character_isArtin c)
  have uy : AutomorphicTensorProduct.Unit ({y} : Isob c.F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact hu
  have p := ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp {y} {y} Y Y uy uy mt.1 mt.1).1 wb).2.1
  refine ⟨cf (y.f.tw c.η) y.2, ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ uH hu, Y, p, mt⟩, fun w g => ?_⟩
  have s : (y.f.loc w.v).Sph := core0 w g y (Multiset.mem_singleton_self y)
  have hI : ∀ i : Gal c.F, (i : G) ∈ Ine w.P → c.sys.η i = 1 := fun i hi =>
    (eta_ker c i).2 (inertia_le_of_good c g ⟨hi, i.2⟩)
  obtain ⟨z, hz⟩ := BaseChangeAndInduction.Ai.unr_nu (unramified_loc_of_artin_trivial_on_inertia hA (config_character_hasFiniteLevel c) (config_character_isArtin c) w.P w.hP hI)
  have s' := (CMBaseChange.sph_tw I y hu c.η hz s).1
  have e1 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob y.f y.2 c.η s s'
  have e2 := val_unif hA (config_character_hasFiniteLevel c) (config_character_isArtin c) w hI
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

theorem gal_sup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup

theorem gal_over_sup {F A B : Fld} (a : GalOver F A) (b : GalOver F B) : GalOver F (A ⊔ B) :=
  ⟨a.1.trans le_sup_left, fun g hg h hh => by
    rw [gal_sup] at hh ⊢
    exact ⟨a.2 g hg h hh.1, b.2 g hg h hh.2⟩⟩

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
end SolubleTowers.DescentFrobeniusTraces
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
open SolubleTowers.DescentFrobeniusTraces

theorem ref (I : AutomorphicTensorProduct.In) (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hA : ArtinReciprocityForCharacters) (hE : MtE) : Ref := by
  intro c X _ e ok
  exact ⟨fun y w hy hg => ⟨(core c hM hU hX ok hy hg).1, (core c hM hU hX ok hy hg).2.1⟩,
    fun y j hy => tw_iter c I hM hU hX hA ok hy j,
    fun hk L T fL gL => inert c hE ok hk L T fL gL⟩

theorem axP (hM : MonomialRepresentationOfCocycle) (hU : ExU) (hX : WXb) (hE : MtE) : AxP := by
  intro c hq hi X _ e ok y hy w hg
  have cr := core c hM hU hX ok hy hg
  refine ⟨cr.2.2, fun hn i => ?_⟩
  obtain ⟨y₀, d₀, m₀⟩ := hi X e ok hn
  obtain ⟨j, hj⟩ := hq X e ok y₀ y d₀ hy
  have cfh := chf c hM ok le_rfl (c.C.le.trans c.le)
  obtain ⟨-, ma⟩ := hU c.F {y₀} (subgroupExtendByZero₃ e.ch) w.P w.hP cfh m₀ (extendByZero_character_inertia_of_good c le_rfl hg)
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
end SolubleTowers
end
end

import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StabilizerField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.KillingTameCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
import Gln.Functoriality.SmallRank.Curves.MoretBailly.CongruentUnits
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.Statements.BaseChange.GL2FiniteExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SatakeForm
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
structure IsExactBaseChange₄ {K N : Fld} [NumberField K] [NumberField N] (h : K ≤ N) (a : CF K) (b : CF N) : Prop where
  unit : b.f.Unitary
  rk : b.rk = a.rk
  wbc : WBC h {a} {b}
  up : ∀ w, SphI {a} (und h w) → SphI {b} w ∧ satI {b} w = (satI {a} (und h w)).map (· ^ fd h w)
  inf : ∀ φ, isobaricInfinitesimalCharacter {b} φ = isobaricInfinitesimalCharacter {a} (φ.comp (incl h))
  dn : ∀ w, SplitIn h (und h w) → fd h w = 1 ∧ (SphI {b} w → SphI {a} (und h w))
theorem le_of_map {α β : Type} (f : α → β) (X : Multiset α) : ∀ A : Multiset β, A ≤ X.map f → ∃ U, U ≤ X ∧ U.map f = A := by
  induction X using Multiset.induction_on with
  | empty =>
    intro A h
    exact ⟨0, le_rfl, by simpa using (Multiset.le_zero.1 (by simpa using h)).symm⟩
  | cons a X ih =>
    intro A h
    rw [Multiset.map_cons] at h
    by_cases m : f a ∈ A
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem m
      obtain ⟨U, u, e⟩ := ih A' ((Multiset.cons_le_cons_iff _).1 h)
      exact ⟨a ::ₘ U, (Multiset.cons_le_cons_iff _).2 u, by simp [e]⟩
    · obtain ⟨U, u, e⟩ := ih A ((Multiset.le_cons_of_notMem m).1 h)
      exact ⟨U, u.trans (Multiset.le_cons_self _ _), e⟩
section cyc
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem cyc_card (C : CycExt k k' d s σ η) (dp : d.Prime) (v : AutomorphicTensorProduct.Pl k) : (ov C.le v).card ≤ k.relfinrank k' := by
  rw [relfinrank_cyc C dp]
  by_cases hs : SplitIn C.le v
  · unfold SplitIn at hs; rw [ncard_places_above_eq_card_ov, relfinrank_cyc C dp] at hs; exact hs.le
  · obtain ⟨w', e⟩ := (AutomorphicTensorProduct.places k k' d s σ η C dp v).2.2.1.1 hs
    rw [e, Finset.card_singleton]; exact dp.one_lt.le
theorem unr_of_split (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn C.le v) : UnrIn C.le v := by
  have e : {w | und C.le w = v} = (↑(ov C.le v) : Set (AutomorphicTensorProduct.Pl k')) := Set.ext fun _ => BaseChangeAndInduction.mem_placesOver₆.symm
  unfold UnrIn
  rw [e, finsum_mem_coe_finset, Finset.sum_congr rfl fun w hw => CMBaseChange.inertiaDeg_eq_one_of_splitIn C dp (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hs)]
  unfold SplitIn at hs
  rw [ncard_places_above_eq_card_ov] at hs
  simpa using hs
end cyc
theorem IsExactBaseChange₄.rfl' {K : Fld} [NumberField K] (h : K ≤ K) {a : CF K} (u : a.f.Unitary) : IsExactBaseChange₄ h a a := by
  have e : ∀ w, und h w = w := fun w => AutomorphicTensorProduct.placeUnder_refl₃ w
  have f : ∀ w, fd h w = 1 := fun w => AutomorphicTensorProduct.fd_refl h w
  refine ⟨u, rfl, Eventually.of_forall fun w => ?_, fun w s => ?_, fun φ => ?_, fun w _ => ?_⟩
  · simp [e, f]
  · rw [e] at s; simp [s, e, f]
  · congr 1
  · rw [e]; exact ⟨f w, id⟩
theorem IsExactBaseChange₄.trans (I : AutomorphicTensorProduct.In) {K N P : Fld} [NumberField K] [NumberField N] [NumberField P] {h : K ≤ N} {h' : N ≤ P}
    (hb : ∀ v, (ov h v).card ≤ K.relfinrank N) (hb' : ∀ w, (ov h' w).card ≤ N.relfinrank P) (hp : 0 < N.relfinrank P)
    {a : CF K} {b : CF N} {c : CF P} (x : IsExactBaseChange₄ h a b) (y : IsExactBaseChange₄ h' b c) : IsExactBaseChange₄ (h.trans h') a c := by
  refine ⟨y.unit, y.rk.trans x.rk, ((I.wops K N h {a} {a} {b} {b}).2 x.wbc).2.2.2.2.2 P h' {c} y.wbc, fun w s => ?_, fun φ => ?_, fun w hs => ?_⟩
  · rw [AutomorphicTensorProduct.placeUnder_trans h h'] at s ⊢
    obtain ⟨s1, e1⟩ := x.up _ s
    obtain ⟨s2, e2⟩ := y.up w s1
    refine ⟨s2, ?_⟩
    rw [e2, e1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h h' w]
    exact Multiset.map_congr rfl fun z _ => (pow_mul z _ _).symm
  · rw [y.inf, x.inf]; rfl
  · obtain ⟨-, sp1, sp2⟩ := (fun q => And.intro q.1 q.2) (AutomorphicTensorProduct.split_down h h' hb hb' hp (und (h.trans h') w))|>.imp_right (· hs) |> fun q => (⟨q.1, q.2.1, q.2.2⟩ : _ ∧ _ ∧ _)
    have e : und h (und h' w) = und (h.trans h') w := (AutomorphicTensorProduct.placeUnder_trans h h' w).symm
    obtain ⟨f1, d1⟩ := x.dn (und h' w) (by rw [e]; exact sp1)
    obtain ⟨f2, d2⟩ := y.dn w (sp2 _ e)
    refine ⟨by rw [AutomorphicTensorProduct.fd_trans h h' w, f1, f2], fun s => ?_⟩
    rw [← e]; exact d1 (d2 s)
section step
variable {k' k'' : Fld} [NumberField k'] [NumberField k''] {d : ℕ} {s : G} {σ : k'' ≃+* k''} {η : Hecke k'}
theorem exists_cuspidal_baseChange_of_ramified_step (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (C : CycExt k' k'' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx k') {a : CF k'} (u : a.f.Unitary) {p : AutomorphicTensorProduct.Pl k'} (sp : SphI {a} p) (np : ¬ η.Unr p) : ∃ b, IsExactBaseChange₄ C.le a b := by
  obtain ⟨-, BC, Fm⟩ := AC k' k'' d s σ η C dp tc
  obtain ⟨A', uA', wA', -⟩ := BC a u
  have ua : AutomorphicTensorProduct.Unit ({a} : Isob k') := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u
  have ne : twI η {a} ≠ {a} := fun e => by
    have e1 : (cf (a.f.tw η) a.2 : CF k') = a := by
      simpa [twI] using e
    have s0 : (a.f.loc p).Sph := sp a (Multiset.mem_singleton_self a)
    have s1 : SphI {cf (a.f.tw η) a.2} p := by rw [e1]; exact sp
    exact np (SolubleTowers.S1.sph_unr I.glob a.f a.2 η s0 (s1 _ (Multiset.mem_singleton_self _)))
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 ((Fm.1 a A' ua uA' wA').1 ne)
  have rk := ((I.wops k' k'' C.le {a} {a} {b} {b}).2 wA').2.1
  have rb : b.rk = a.rk := by simpa [rank] using rk
  have W := fun w => WB k' k'' d s σ η C dp {a} {b} w ua uA' wA'
  refine ⟨b, ⟨uA' b (Multiset.mem_singleton_self b), rb, wA', fun w s => (W w).1 s, (IA k' k'' d s σ η C dp tc {a} {b} ua uA').1 wA', fun w hs => ⟨CMBaseChange.inertiaDeg_eq_one_of_splitIn C dp hs, (W w).2 (unr_of_split C dp hs)⟩⟩⟩
end step
theorem tw_le {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : K ≤ N := by
  induction t with
  | refl => exact le_rfl
  | step k' k'' d s σ η C t dp hp ih => exact ih.trans C.le
theorem exists_cuspidal_baseChange_along_tower (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) :
    ∀ [NumberField K] [NumberField N] (h : K ≤ N), CyclicBaseChange.C.TCx K → (∀ v, (ov h v).card ≤ K.relfinrank N) ∧
      ∀ a : CF K, a.f.Unitary → (∀ v, und (rationals_le K) v ∉ Z → SphI {a} v) → ∃ b, IsExactBaseChange₄ h a b ∧ ∀ w, und (rationals_le N) w ∉ Z → SphI {b} w := by
  induction t with
  | refl =>
    intro _ _ h tc
    refine ⟨fun v => ?_, fun a u sa => ⟨a, IsExactBaseChange₄.rfl' h u, sa⟩⟩
    have := AutomorphicTensorProduct.splitIn_refl v
    unfold SplitIn at this
    rw [ncard_places_above_eq_card_ov] at this
    exact this.le
  | step k' k'' d s σ η C t dp hp ih =>
    intro _ _ h tc
    have h1 := tw_le t
    obtain ⟨cd, ia⟩ := ih h1 tc
    have tc' : CyclicBaseChange.C.TCx k' := fun φ r => tc _ (r.comp (incl h1))
    have hb' := cyc_card C dp
    have hpos : 0 < k'.relfinrank k'' := by rw [relfinrank_cyc C dp]; exact dp.pos
    have hd := fun v => (AutomorphicTensorProduct.split_down h1 C.le cd hb' hpos v).1
    refine ⟨hd, fun a u sa => ?_⟩
    obtain ⟨b, cb, sb⟩ := ia a u sa
    obtain ⟨p, pz, np⟩ := hp
    obtain ⟨c, cc⟩ := exists_cuspidal_baseChange_of_ramified_step I WB AC IA C dp tc' cb.unit (sb p pz) np
    refine ⟨c, IsExactBaseChange₄.trans I cd hb' hpos cb cc, fun w hw => ?_⟩
    have e : und (rationals_le k') (und C.le w) = und (rationals_le k'') w := (AutomorphicTensorProduct.placeUnder_trans (rationals_le k') C.le w).symm
    exact (cc.up w (sb _ (by rw [e]; exact hw))).1
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
section key
variable {K K' M : Fld} [NumberField K] [NumberField K'] [NumberField M] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem satake_induction_eq_sum_twists (I : AutomorphicTensorProduct.In) (C : CycExt K K' d s σ η) (dp : d.Prime) {X : Isob K} {A₁ : Isob K'} (a : AutomorphicTensorProduct.Pl K → Multiset ℂ)
    (wX : IsWeakAutomorphicInduction C.le A₁ X) (s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0)
    (s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w)) :
    ∀ᶠ v in cofinite, satI X v = ∑ j ∈ Finset.range d, (a v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  have W0 : IsWeakAutomorphicInduction C.le {LocalBaseChange₃.trivialCuspForm K'} (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) :=
    ((I.p1 K K' d s σ _ C dp _ _ _ _ LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm).1 (LocalBaseChange₃.weakBaseChange_one₃ C.le)).2.2.2.2
  have wX' := wX
  rw [PolarisedDeformation.da.isWeakInduction_iff] at W0 wX'
  filter_upwards [wX', W0, s0, s1, ae_card I.glob X, ae_card I.glob (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}), CMBaseChange.ae_orbT I η d {LocalBaseChange₃.trivialCuspForm K}] with v e1 e0 n0 e2 c c0 a0
  have E := LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov C.le v) (fd C.le) (satI (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) v) (fun _ => {1}) (a v)
    (by rw [e0]; exact Finset.prod_congr rfl fun x _ => by rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm])
  simp only [CMBaseChange.tensor_singleton_one_left] at E
  have E4 : tens (satI (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) v) (a v) = ∑ j ∈ Finset.range d, (a v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
    rw [a0, CMBaseChange.tensor_finset_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm]
    simp only [tens, Multiset.map_singleton, Multiset.singleton_bind]
    exact Multiset.map_congr rfl fun z _ => by ring
  rw [← E4]
  refine eq_of_eulerPoly_eq c.2 ?_ ?_
  · intro b hb
    obtain ⟨p, hp, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hb
    exact mul_ne_zero (c0.2 p hp) (n0 q hq)
  · rw [e1, E]
    exact Finset.prod_congr rfl fun x hx => by rw [e2 x (BaseChangeAndInduction.mem_placesOver₆.1 hx)]
theorem key (I : AutomorphicTensorProduct.In) (h : K ≤ M) (C : CycExt K K' d s σ η) (dp : d.Prime) {X : Isob K} {A₁ : Isob K'} {A : Isob M}
    (a : AutomorphicTensorProduct.Pl K → Multiset ℂ) (wX : IsWeakAutomorphicInduction C.le A₁ X) (s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0)
    (s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w))
    (s2 : ∀ᶠ u in cofinite, satI A u = (a (und h u)).map (· ^ fd h u)) : WBC h X (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d A) := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (satake_induction_eq_sum_twists I C dp a wX s0 s1), s2, CMBaseChange.ae_orbT I (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d A,
    BaseChangeAndInduction.eventually_placeUnder (h := h) (LocalCoefficients.BaseChangeRankOne.unr_ae η)] with u e1 e2 e3 ur
  rw [e3, e1, BaseChangeAndInduction.multiset_map_finset_sum₇, e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BaseChangeAndInduction.tw_const rfl η ur, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring
end key
section fam
variable {F : Fld} [NumberField F]
theorem isBaseChangeExactAbove_cast {M M' : Fld} [NumberField M] [NumberField M'] (e : M = M') {h : F ≤ M} (h' : F ≤ M') {π : CF F} {G : AutomorphicTensorProduct.Pl F → Prop}
    {A : Isob M} (i : IsBaseChangeExactAbove h π G A) : ∃ A', IsBaseChangeExactAbove h' π G A' := by
  subst e; exact ⟨A, i⟩
variable {K K' : Fld} [NumberField K] [NumberField K'] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem exists_isBaseChangeExactAbove_trans (I : AutomorphicTensorProduct.In) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (C : CycExt K K' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx K) {h : F ≤ K} {π : CF F} {Gp : AutomorphicTensorProduct.Pl F → Prop} {A : Isob K} (i : IsBaseChangeExactAbove h π Gp A) : ∃ A', IsBaseChangeExactAbove (h.trans C.le) π Gp A' := by
  obtain ⟨-, BC, -⟩ := AC K K' d s σ η C dp tc
  obtain ⟨A', r, u, e⟩ := SolubleTowers.NonUnitaryCyclicLifts.one hN C dp BC A
  obtain ⟨u1, r1, e1, i1⟩ := i
  have uA' := (u u1).1
  have W : WBC C.le A A' := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C.le) (UnitarityOfLifts.all_sph I.glob A)] with w s using (e w s).2
  refine ⟨A', uA', r.trans r1, fun w g => ?_, fun φ => ?_⟩
  · rw [AutomorphicTensorProduct.placeUnder_trans h C.le w] at g ⊢
    obtain ⟨s1, t1⟩ := e1 _ g
    obtain ⟨s2, t2⟩ := e w s1
    refine ⟨s2, ?_⟩
    rw [t2, t1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h C.le w]
    exact Multiset.map_congr rfl fun z _ => (pow_mul z _ _).symm
  · rw [(IA K K' d s σ η C dp tc A A' u1 uA').1 W φ, i1]; rfl
theorem totallyComplex_of_le {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (tc : CyclicBaseChange.C.TCx k) : CyclicBaseChange.C.TCx k' :=
  fun φ r => tc _ (r.comp (incl h))
theorem nf_sup (T : SolubleTowers.TwF) (a b : Fld) [NumberField a] [NumberField b] : NumberField (a ⊔ b : Fld) := by
  obtain ⟨n, -⟩ := T.2.2.2.2.2.2 a b
  exact n
theorem fam_up (I : AutomorphicTensorProduct.In) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (C : CycExt K K' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx K) {h : F ≤ K} {π : CF F} (fam : HasBaseChangeTowerFamily₂ h π) : HasBaseChangeTowerFamily₂ (h.trans C.le) π := by
  intro B Z gB
  obtain ⟨k, nk, nKk, h', A, tw, sp, iB⟩ := fam B Z gB
  have n1 : NumberField (K' ⊔ k : Fld) := nf_sup T K' k
  have n2 : NumberField ((K ⊔ k) ⊔ K' : Fld) := nf_sup T _ K'
  have e : (K ⊔ k) ⊔ K' = K' ⊔ k := by
    apply le_antisymm
    · exact sup_le (sup_le (C.le.trans le_sup_left) le_sup_right) le_sup_left
    · exact sup_le le_sup_right ((le_sup_right : k ≤ K ⊔ k).trans le_sup_left)
  have tc' : CyclicBaseChange.C.TCx (K ⊔ k : Fld) := totallyComplex_of_le le_sup_left tc
  rcases cmp K K' d s σ η C dp (K ⊔ k) ((K ⊔ k) ⊔ K') le_sup_left rfl with c | ⟨t, τ, -, D⟩
  · have e2 : (K ⊔ k : Fld) = K' ⊔ k := by rw [← e]; exact (sup_eq_left.2 c).symm
    obtain ⟨A', iA'⟩ := isBaseChangeExactAbove_cast e2 ((h.trans C.le).trans le_sup_left) iB
    exact ⟨k, nk, n1, h', A', tw, sp, iA'⟩
  · obtain ⟨A₂, i₂⟩ := exists_isBaseChangeExactAbove_trans I hN AC IA D dp tc' iB
    obtain ⟨A', iA'⟩ := isBaseChangeExactAbove_cast e ((h.trans C.le).trans le_sup_left) i₂
    exact ⟨k, nk, n1, h', A', tw, sp, iA'⟩
end fam
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
theorem eventually_isUnramifiedAtConjugates (I : AutomorphicTensorProduct.In) {F : Fld} [NumberField F] (π : CF F) : ∀ᶠ v in cofinite, IsUnramifiedAtConjugates π v := by
  have s := UnitarityOfLifts.all_sph I.glob ({π} : Isob F)
  by_cases c : IsCMField F
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) := Function.LeftInverse.injective fun v =>
      ((AutomorphicTensorProduct.splitF F F F le_rfl le_rfl).2.2.2.2.1 v).1
    have s2 := inj.tendsto_cofinite.eventually s
    filter_upwards [s, s2] with v a b
    exact ⟨a, by intro _; exact b⟩
  · exact s.mono fun v a => ⟨a, by intro i; exact absurd i c⟩
theorem wbc_map_of_forall_singleton (I : AutomorphicTensorProduct.In) {K N : Fld} [NumberField K] [NumberField N] {h : K ≤ N} {X : Isob K} {f : CF K → CF N}
    (H : ∀ a ∈ X, WBC h {a} {f a}) : WBC h X (X.map f) := by
  induction X using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun v => by simp [satI]
  | cons a X ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]
    exact ((I.wops K N h {a} X {f a} (X.map f)).2 (H a (Multiset.mem_cons_self _ _))).1 (ih fun b m => H b (Multiset.mem_cons_of_mem m))
theorem le_twistOrbit₂ {K : Fld} [NumberField K] {d : ℕ} (hd : 0 < d) (η : Hecke K) (A : Isob K) : A ≤ twistOrbitSum η d A := by
  have e : twI (η.pow ((0 : ℕ) : ℤ)) A = A := by
    unfold twI
    conv_rhs => rw [← Multiset.map_id A]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [id]
    rw [TwistActionPoleCount.tw_pow_zero]
    rfl
  unfold twistOrbitSum
  calc A = twI (η.pow ((0 : ℕ) : ℤ)) A := e.symm
    _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ => twI (η.pow (j : ℤ)) A) (fun _ _ => zero_le) (Finset.mem_range.2 hd)
theorem bind_map' {α β γ : Type} (U : Multiset α) (f : α → β) (g : β → Multiset γ) (h : α → Multiset γ)
    (H : ∀ a ∈ U, g (f a) = h a) : (U.map f).bind g = U.bind h := by
  simp only [Multiset.bind, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl H
theorem tw_pos {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : 0 < K.relfinrank N := by
  induction t with
  | refl => rw [IntermediateField.relfinrank_self]; exact one_pos
  | step k' k'' d s σ η C t dp hp ih =>
    rw [← IntermediateField.relfinrank_mul_relfinrank (tw_le t) C.le, relfinrank_cyc C dp]
    exact Nat.mul_pos ih dp.pos
theorem exists_length_of_ramifiedPrimeCyclicTower {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : ∃ n, SolubleTowers.PrimeCyclicTowerLe n K N := by
  induction t with
  | refl => exact ⟨0, .refl 0 _⟩
  | step k' k'' d s σ η C t dp hp ih =>
    obtain ⟨n, q⟩ := ih
    exact ⟨n + 1, .step n _ k' k'' d s σ η C q dp⟩
section desc
variable {F K K' : Fld} [NumberField F] [NumberField K] [NumberField K'] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem exists_baseChange_satake_eq_map_pow (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (t : TowerTranslation)
    (hK : F ≤ K) (tc : CyclicBaseChange.C.TCx K) (C : CycExt K K' d s σ η) (dp : d.Prime) {π : CF F} (fam : HasBaseChangeTowerFamily₂ hK π) {A₁ : Isob K'}
    (iA : IsBaseChangeExactAbove (hK.trans C.le) π (IsUnramifiedAtConjugates π) A₁) {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) (wX : IsWeakAutomorphicInduction C.le A₁ X) (Z : Finset (AutomorphicTensorProduct.Pl Q0))
    (z1 : ∀ p ∉ Z, UnrIn (rationals_le K) p) (z2 : ∀ p ∉ Z, UnrIn (rationals_le K') p) (z3 : ∀ v, und (rationals_le K) v ∉ Z → SphI X v)
    (B : Finset (AutomorphicTensorProduct.Pl F)) (gB : ∀ v ∈ B, IsUnramifiedAtConjugates π v) : ∃ U, U ≤ X ∧ AutomorphicTensorProduct.Unit U ∧ rank U = 2 ∧ (∀ φ, isobaricInfinitesimalCharacter U φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl hK))) ∧
      ∀ w, und hK w ∈ B → SphI U w ∧ satI U w = (satI {π} (und hK w)).map (· ^ fd hK w) := by
  obtain ⟨k, nk, nKk, h', A, tw, sp, iB⟩ := fam B Z gB
  obtain ⟨h'', nn, tK, -, sK, dK⟩ := t F k K hK Z z1 tw
  have hKM : K ≤ K ⊔ k := le_sup_left
  obtain ⟨cd, ia⟩ := exists_cuspidal_baseChange_along_tower I WB AC IA tK hKM tc
  have n2 : NumberField ((K ⊔ k) ⊔ K' : Fld) := nf_sup T _ K'
  have n3 : NumberField (K' ⊔ k : Fld) := nf_sup T K' k
  have ne : ¬ K' ≤ K ⊔ k := fun c => by
    have e : K' ⊔ k = K ⊔ k := le_antisymm (sup_le c le_sup_right) (sup_le_sup_right C.le k)
    have d1 := dK K' C.le z2
    rw [e] at d1
    have m := IntermediateField.relfinrank_mul_relfinrank C.le c
    rw [d1, relfinrank_cyc C dp] at m
    have pos := tw_pos tK
    have := dp.two_le
    nlinarith
  rcases cmp K K' d s σ η C dp (K ⊔ k) ((K ⊔ k) ⊔ K') hKM rfl with c | ⟨t', τ, -, D⟩
  · exact absurd c ne
  let a : AutomorphicTensorProduct.Pl K → Multiset ℂ := fun v => (satI {π} (und hK v)).map (· ^ fd hK v)
  have s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0 := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK) (ae_card I.glob ({π} : Isob F))] with v c z hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    exact pow_ne_zero _ (c.2 b hb)
  have s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w) := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK) (eventually_isUnramifiedAtConjugates I π)] with v g w e
    have e' : und (hK.trans C.le) w = und hK v := by rw [AutomorphicTensorProduct.placeUnder_trans hK C.le w, e]
    have q := (iA.2.2.1 w (by rw [e']; exact g)).2
    rw [q, e', AutomorphicTensorProduct.fd_trans hK C.le w, e]
    simp only [a, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pow_mul z _ _
  have s2 : ∀ᶠ u in cofinite, satI A u = (a (und hKM u)).map (· ^ fd hKM u) := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK.trans hKM) (UnitarityOfLifts.all_sph I.glob ({π} : Isob F))] with u g
    have q := (iB.2.2.1 u g).2
    rw [q]
    have e1 : und (hK.trans le_sup_left : F ≤ K ⊔ k) u = und hK (und hKM u) := AutomorphicTensorProduct.placeUnder_trans hK hKM u
    have e2 : fd (hK.trans le_sup_left : F ≤ K ⊔ k) u = fd hK (und hKM u) * fd hKM u := AutomorphicTensorProduct.fd_trans hK hKM u
    rw [e1, e2]
    simp only [a, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pow_mul z _ _
  have wkey := key I hKM C dp a wX s0 s1 s2
  have ex : ∀ a : CF K, a ∈ X → ∃ b, IsExactBaseChange₄ hKM a b := fun a ma => by
    obtain ⟨b, c, -⟩ := ia a (uX a ma) (fun v hv x hx => by rw [Multiset.mem_singleton.1 hx]; exact z3 v hv a ma)
    exact ⟨b, c⟩
  have ne' : Nonempty (CF (K ⊔ k : Fld)) := ⟨LocalBaseChange₃.trivialCuspForm _⟩
  choose! f hf using ex
  have wM : WBC hKM X (X.map f) := wbc_map_of_forall_singleton I fun a m => (hf a m).wbc
  have uM : AutomorphicTensorProduct.Unit (X.map f) := fun b hb => by
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
    exact (hf a m).unit
  have uO : AutomorphicTensorProduct.Unit (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hKM η) d A) := LocalBaseChange₃.unitary_twistOrbit₂ I.glob (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime D dp) d iB.1
  have eM := CMBaseChange.weakBaseChange_unique₂ I uM uO wM wkey
  obtain ⟨U, hU, eU⟩ := le_of_map f X A (by rw [eM]; exact le_twistOrbit₂ dp.pos _ _)
  subst eU
  have hU' : ∀ a ∈ U, IsExactBaseChange₄ hKM a (f a) := fun a m => hf a (Multiset.mem_of_le hU m)
  have hr : rank U = 2 := by
    have e : rank (U.map f) = rank U := by
      unfold rank
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a m => (hU' a m).rk
    rw [← e]; exact iB.2.1
  have hz : U ≠ 0 := fun h0 => by simp [h0, rank] at hr
  obtain ⟨a0, m0⟩ := Multiset.exists_mem_of_ne_zero hz
  refine ⟨U, hU, fun x hx => uX x (Multiset.mem_of_le hU hx), hr, fun φ => ?_, fun w m => ?_⟩
  · obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext hKM φ
    have e : isobaricInfinitesimalCharacter (U.map f) ψ = isobaricInfinitesimalCharacter U (ψ.comp (incl hKM)) := by
      unfold isobaricInfinitesimalCharacter
      refine bind_map' _ _ _ _ fun a m => ?_
      simpa [isobaricInfinitesimalCharacter] using (hU' a m).inf ψ
    rw [← e, iB.2.2.2 ψ]
    rfl
  · obtain ⟨x, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ hKM w
    have e1 : und (hK.trans le_sup_left : F ≤ K ⊔ k) x = und hK (und hKM x) := AutomorphicTensorProduct.placeUnder_trans hK hKM x
    have e2 : fd (hK.trans le_sup_left : F ≤ K ⊔ k) x = fd hK (und hKM x) * fd hKM x := AutomorphicTensorProduct.fd_trans hK hKM x
    have hs : SplitIn hKM (und hKM x) := sK _ (sp _ m)
    obtain ⟨sA, eA⟩ := iB.2.2.1 x (by rw [e1]; exact (gB _ m).1)
    have mA : ∀ a ∈ U, SphI {f a} x := fun a ma y hy => by
      rw [Multiset.mem_singleton.1 hy]
      exact sA _ (Multiset.mem_map_of_mem f ma)
    have f1 : fd hKM x = 1 := ((hU' a0 m0).dn x hs).1
    have sU : SphI U (und hKM x) := fun a ma => ((hU' a ma).dn x hs).2 (mA a ma) a (Multiset.mem_singleton_self a)
    have e3 : satI (U.map f) x = satI U (und hKM x) := by
      unfold satI
      refine bind_map' _ _ _ _ fun a ma => ?_
      have := ((hU' a ma).up x (fun y hy => by rw [Multiset.mem_singleton.1 hy]; exact sU a ma)).2
      simpa [satI, f1] using this
    refine ⟨sU, ?_⟩
    rw [← e3, eA, e1, e2, f1, mul_one]
theorem desc (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (t : TowerTranslation)
    (hK : F ≤ K) (tc : CyclicBaseChange.C.TCx K) (C : CycExt K K' d s σ η) (dp : d.Prime) {π : CF F} (fam : HasBaseChangeTowerFamily₂ hK π) {A₁ : Isob K'}
    (iA : IsBaseChangeExactAbove (hK.trans C.le) π (IsUnramifiedAtConjugates π) A₁) : ∃ A, IsBaseChangeExactAbove hK π (IsUnramifiedAtConjugates π) A := by
  obtain ⟨AI, -, -⟩ := AC K K' d s σ η C dp tc
  obtain ⟨X, uX, wX, -⟩ := SolubleTowers.InductionAlongTowers.hasAutomorphicInduction_of_unitary C.le AI A₁ iA.1
  have f1 := Filter.eventually_cofinite.1 (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae (rationals_le K))
  have f2 := Filter.eventually_cofinite.1 (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae (rationals_le K'))
  have f3 : {v : AutomorphicTensorProduct.Pl K | ¬ SphI X v}.Finite := Filter.eventually_cofinite.1 (UnitarityOfLifts.all_sph I.glob X)
  let Z : Finset (AutomorphicTensorProduct.Pl Q0) := f1.toFinset ∪ f2.toFinset ∪ (f3.image (und (rationals_le K))).toFinset
  have z1 : ∀ p ∉ Z, UnrIn (rationals_le K) p := fun p hp => by
    by_contra n
    exact hp (Finset.mem_union_left _ (Finset.mem_union_left _ (f1.mem_toFinset.2 n)))
  have z2 : ∀ p ∉ Z, UnrIn (rationals_le K') p := fun p hp => by
    by_contra n
    exact hp (Finset.mem_union_left _ (Finset.mem_union_right _ (f2.mem_toFinset.2 n)))
  have z3 : ∀ v, und (rationals_le K) v ∉ Z → SphI X v := fun v hv => by
    by_contra n
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨v, n, rfl⟩))
  by_contra hne
  let good : Isob K → Prop := fun U => U ≤ X ∧ AutomorphicTensorProduct.Unit U ∧ rank U = 2 ∧ ∀ φ, isobaricInfinitesimalCharacter U φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl hK))
  have bad : ∀ U, good U → ∃ w, IsUnramifiedAtConjugates π (und hK w) ∧ ¬ (SphI U w ∧ satI U w = (satI {π} (und hK w)).map (· ^ fd hK w)) := by
    rintro U ⟨a, b, c, e⟩
    by_contra hh
    refine hne ⟨U, b, c, fun w g => ?_, e⟩
    by_contra q
    exact hh ⟨w, g, q⟩
  let B : Finset (AutomorphicTensorProduct.Pl F) := (Multiset.powerset X).toFinset.biUnion fun U =>
    if hU : good U then {und hK (bad U hU).choose} else ∅
  have gB : ∀ v ∈ B, IsUnramifiedAtConjugates π v := fun v hv => by
    obtain ⟨U, -, m⟩ := Finset.mem_biUnion.1 hv
    by_cases hU : good U
    · rw [dif_pos hU, Finset.mem_singleton] at m
      rw [m]; exact (bad U hU).choose_spec.1
    · rw [dif_neg hU] at m; simp at m
  obtain ⟨U, a, b, c, e, f⟩ := exists_baseChange_satake_eq_map_pow I WB AC IA cmp T t hK tc C dp fam iA uX wX Z z1 z2 z3 B gB
  have hU : good U := ⟨a, b, c, e⟩
  refine (bad U hU).choose_spec.2 (f _ ?_)
  refine Finset.mem_biUnion.2 ⟨U, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 a), ?_⟩
  rw [dif_pos hU]
  exact Finset.mem_singleton_self _
end desc
theorem tower (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (tr : TowerTranslation)
    {n : ℕ} {F k : Fld} (t : SolubleTowers.PrimeCyclicTowerLe n F k) : ∀ [NumberField F] (L : Fld) [NumberField L] (h : F ≤ L) (π : CF F), CyclicBaseChange.C.TCx L → HasBaseChangeTowerFamily₂ h π →
      ∀ (M : Fld) [NumberField M] (hM : F ≤ M), M = L ⊔ k → HasBaseChangeTowerFamily₂ hM π ∧ ((∃ A, IsBaseChangeExactAbove hM π (IsUnramifiedAtConjugates π) A) → ∃ A, IsBaseChangeExactAbove h π (IsUnramifiedAtConjugates π) A) := by
  induction t with
  | refl n k =>
    intro _ L _ h π tc fam M _ hM e
    have e' : M = L := e.trans (sup_eq_left.2 h)
    subst e'
    exact ⟨fam, id⟩
  | step n k k' k'' d s σ η C t dp ih =>
    intro _ L _ h π tc fam M _ hM e
    have hkk := (T.1 n k k' t).1
    have n0 : NumberField (L ⊔ k' : Fld) := nf_sup T L k'
    have hM0 : k ≤ L ⊔ k' := hkk.trans le_sup_right
    obtain ⟨fam0, down⟩ := ih L h π tc fam (L ⊔ k') hM0 rfl
    have tc0 : CyclicBaseChange.C.TCx (L ⊔ k' : Fld) := totallyComplex_of_le le_sup_left tc
    have eM : M = (L ⊔ k') ⊔ k'' := by rw [e, sup_assoc, sup_eq_right.2 C.le]
    rcases cmp k' k'' d s σ η C dp (L ⊔ k') M le_sup_right eM with c | ⟨t', τ, -, D⟩
    · have e' : M = L ⊔ k' := eM.trans (sup_eq_left.2 c)
      subst e'
      exact ⟨fam0, down⟩
    · exact ⟨fam_up I hN AC IA cmp T D dp tc0 fam0, fun ⟨A₁, iA⟩ => down (desc I WB AC IA cmp T tr hM0 tc0 D dp fam0 iA)⟩
theorem patch_of (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (tr : TowerTranslation) : TotallyComplexPatching₂ := by
  intro F L _ _ h π _ r u tL fam
  have tc : CyclicBaseChange.C.TCx L := fun φ => InfinitePlace.isComplex_mk_iff.1 (tL.isComplex (InfinitePlace.mk φ))
  obtain ⟨k₁, n1, n2, h', A₁, tw, -, iA⟩ := fam ∅ ∅ (by simp)
  obtain ⟨n, tn⟩ := exists_length_of_ramifiedPrimeCyclicTower tw
  obtain ⟨-, down⟩ := tower I WB hN AC IA cmp T tr tn L h π tc fam (L ⊔ k₁) (h.trans le_sup_left) rfl
  exact down ⟨A₁, iA.1, iA.2.1, fun w g => iA.2.2.1 w g.1, iA.2.2.2⟩
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k M : Fld} [NumberField k] [NumberField M]
theorem satake_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (w : AutomorphicTensorProduct.Pl M) (s : (χ.cusp.loc (und h w)).Sph) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w).Sph ∧
      sat ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w) = (sat (χ.cusp.loc (und h w))).map (· ^ fd h w) := by
  have G := BaseChangeAndInduction.Main.glob
  obtain ⟨-, Z, hZ, hp⟩ := (G k 1 χ.cusp (und h w) one_pos).2.2.2.2.2.2.2.2.2.1 s
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke] at hp
  obtain ⟨z, rfl, e⟩ := Multiset.map_eq_singleton.1 hp.symm
  have e1 : lch χ (und h w) = nu _ z := (BaseChangeAndInduction.charClass_injective e).symm
  have e2 : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = nu _ z := by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, e1]; exact BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow rfl z
  obtain ⟨a, b⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G _ w e2
  refine ⟨a, b.trans ?_⟩
  rw [hZ]
  simp only [Multiset.map_singleton]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w]
theorem infinityType_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (φ : M →+* ℂ) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.inf φ = χ.cusp.inf (φ.comp (incl h)) := by
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param]
  let _ := (incl h).toAlgebra
  exact congrArg _ (Hecke.hecke_norm_embeddingParam LocalCoefficients.locInf χ φ)
theorem key_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (w : AutomorphicTensorProduct.Pl M) (s : (a.f.loc (und h w)).Sph) :
    ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w).Sph ∧
      sat ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := by
  subst e; exact satake_heckeCharCompNorm h χ w s
theorem inf_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (φ : M →+* ℂ) :
    (cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.inf φ = a.f.inf (φ.comp (incl h)) := by
  subst e; exact infinityType_heckeCharCompNorm h χ φ
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
theorem GL2BaseChangeComposition.characterBaseChange_holds : CharacterBaseChange₂ := fun k M _ _ h A uA r1 => by
  have ex : ∀ a : CF k, ∃ χ : Hecke k, a ∈ A → a = cf χ.cusp one_pos := fun a => by
    by_cases m : a ∈ A
    · obtain ⟨⟨n, f⟩, hn⟩ := a
      obtain rfl : n = 1 := r1 _ m
      obtain ⟨χ, rfl⟩ := exists_hecke f
      exact ⟨χ, fun _ => rfl⟩
    · exact ⟨Hecke.one k, fun c => absurd c m⟩
  choose c hc using ex
  let g : CF k → CF M := fun a => cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (c a)).cusp one_pos
  refine ⟨A.map g, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
    have u : (c a).cusp.Unitary := by
      have := uA a m
      rw [hc a m] at this; exact this
    exact LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u
  · unfold rank
    rw [Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a m => (r1 a m).symm)
  · intro w s
    have key : ∀ a ∈ A, ((g a).f.loc w).Sph ∧ sat ((g a).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := fun a m =>
      key_of h a (c a) (hc a m) w (s a m)
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
      exact (key a m).1
    · unfold satI
      rw [Multiset.bind_map, Multiset.map_bind]
      exact Multiset.bind_congr fun a m => (key a m).2
  · intro φ
    unfold isobaricInfinitesimalCharacter
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun a m => inf_of h a (c a) (hc a m) φ
end CyclicBaseChange.E
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem ramifiedPrimeCyclicTower_mono {Z Z' : Finset (AutomorphicTensorProduct.Pl Q0)} (s : Z ⊆ Z') {k K : Fld} (t : RamifiedPrimeCyclicTower Z' k K) : RamifiedPrimeCyclicTower Z k K := by
  induction t with
  | refl => exact .refl _
  | step k' k'' d s' σ η C t hd hr ih =>
    obtain ⟨p, a, b⟩ := hr
    exact .step _ k' k'' d s' σ η C ih hd ⟨p, fun m => a (s m), b⟩
theorem exZ (L : Fld) [NumberField L] (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ Z' : Finset (AutomorphicTensorProduct.Pl Q0), Z ⊆ Z' ∧ ∀ p ∉ Z', UnrIn (rationals_le L) p := by
  have f : {p : AutomorphicTensorProduct.Pl Q0 | ¬ UnrIn (rationals_le L) p}.Finite := Filter.eventually_cofinite.1 (CMBaseChange.eventually_unramifiedIn (rationals_le L))
  refine ⟨Z ∪ f.toFinset, Finset.subset_union_left, fun p hp => ?_⟩
  by_contra c
  exact hp (Finset.mem_union_right _ (f.mem_toFinset.2 c))
theorem isBaseChangeExactAbove_sup {F L k : Fld} [NumberField F] [NumberField L] [NumberField k] [NumberField (L ⊔ k : Fld)]
    (h : F ≤ L) (h' : F ≤ k) {π : CF F} {A : Isob k} (hA : IsBaseChangeExactAbove h' π (SphI {π}) A) {A' : Isob (L ⊔ k : Fld)}
    (u : AutomorphicTensorProduct.Unit A') (r : rank A' = 2) (G : AutomorphicTensorProduct.Pl k → Prop) (hG : ∀ v, SphI {π} (und h' v) → G v)
    (e : ∀ w : AutomorphicTensorProduct.Pl (L ⊔ k : Fld), G (und le_sup_right w) → SphI A (und le_sup_right w) →
      SphI A' w ∧ satI A' w = (satI A (und le_sup_right w)).map (· ^ fd le_sup_right w))
    (ei : ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl (le_sup_right : k ≤ L ⊔ k)))) :
    IsBaseChangeExactAbove (h.trans le_sup_left) π (SphI {π}) A' := by
  refine ⟨u, r, fun w s => ?_, fun φ => ?_⟩
  · have e1 : und (h.trans le_sup_left : F ≤ L ⊔ k) w = und h' (und (le_sup_right : k ≤ L ⊔ k) w) :=
      BaseChangeAndInduction.placeUnder_trans₂ h' le_sup_right w
    have e2 : fd (h.trans le_sup_left : F ≤ L ⊔ k) w = fd h' (und (le_sup_right : k ≤ L ⊔ k) w) * fd (le_sup_right : k ≤ L ⊔ k) w :=
      BaseChangeAndInduction.fd_trans h' le_sup_right w
    rw [e1] at s
    obtain ⟨a, b⟩ := hA.2.2.1 _ s
    obtain ⟨c, d⟩ := e w (hG _ s) a
    refine ⟨c, d.trans ?_⟩
    rw [b, Multiset.map_map, e1, e2]
    exact Multiset.map_congr rfl fun x _ => (pow_mul _ _ _).symm
  · rw [ei, hA.2.2.2]; rfl
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := by
  intro F L _ _ h π tr rk un B Z hB
  obtain ⟨N, _, R, gN, hR, H⟩ := d F L h π tr rk un
  obtain ⟨Z', sZ, uZ⟩ := exZ L Z
  obtain ⟨k, _, _, h', bk, tw, sp, via, dec⟩ := f F N R B Z' tr gN fun v hv =>
    ⟨fun m => (hR v).1 m (hB v hv).1, fun m => (hR _).1 m ((hB v hv).2)⟩
  obtain ⟨h'', _, twL, ⟨n, tn⟩, -, -⟩ := t F k L h Z' uZ tw
  refine ⟨k, inferInstance, inferInstance, h', ?_⟩
  obtain ⟨A, iA, hA⟩ := H k h' n bk tn via dec
  have uA := iA.1
  rcases hA with ⟨D, rfl, hS⟩ | r1
  · obtain ⟨A', u', r', e', i'⟩ := c k bk D (L ⊔ k) le_sup_right (fun v hv => (hS v hv).2)
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' r' (· ∉ D.Sig)
      (fun v s m => (hR _).1 (hS v m).1 s) (fun w g _ => e' w g) i'⟩
  · obtain ⟨A', u', r', e', i'⟩ := characterBaseChange_holds k (L ⊔ k) le_sup_right A uA r1
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' (r'.trans iA.2.1) (fun _ => True) (fun _ _ => trivial)
      (fun w _ s => e' w s) i'⟩
theorem GL2BaseChangeComposition.baseChange_totallyComplex_of_patching (p : TotallyComplexPatching₂) (f : BaseChangeFamilyExists) : BaseChangeTotallyComplex := fun F L _ _ h π tr rk un tc =>
  p F L h π tr rk un tc (f F L h π tr rk un)
end CyclicBaseChange.E
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unr_iff {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) : η.Unr v ↔ AutomorphicTensorProduct.UnrIn C.le v := by
  rw [(AutomorphicTensorProduct.places k k' d s σ η C hd v).2.2.2.1, ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)]
  refine ⟨fun h => BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_of_hecke h), fun h x hx => ?_⟩
  exact h x (F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k v) (k := 0) (by rw [neg_zero, zpow_zero]; exact hx)))

theorem ex_pt (v : AutomorphicTensorProduct.Pl k) : ∃ P hP, (PolarisedDeformation.pt k P hP).v = v :=
  ⟨(ptV k v).P, (ptV k v).max, HeightOneSpectrum.ext (ptV k v).ov⟩

theorem under_place_of_prime_eq (h : k ≤ k') (P hP) : und h (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl

theorem not_unramified_heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) (P hP) (H : Ine P ⊓ Gal k ≤ Gal k') (r : ¬ χ.Unr (PolarisedDeformation.pt k P hP).v) :
    ¬ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).Unr (PolarisedDeformation.pt k' P hP).v := fun c => r fun u hu => by
  obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k P hP) u
  have o : F.od (weilReciprocityMap (PolarisedDeformation.pt k P hP) w) = 0 := LocalCoefficients.Loc.od_eq_of_norm_eq₂ (k := 0) (by rw [neg_zero, zpow_zero]; exact hu)
  rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, neg_eq_zero] at o
  have m := (WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k P hP) w w.2).1.1 o
  have m' : (w : G) ∈ LocalInertiaGroup k' P := ⟨m.1, H m⟩
  have mw := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt k' P hP)).1 m'
  have o' := (WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k' P hP) w mw).1.2 m'
  have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  have n1 : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk k P hP) (AutomorphicRepresentationsGL.ptk k' P hP) h (weilReciprocityMap _ ⟨w, mw⟩) = weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) w :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).trans (LocalCoefficients.wlf.rc.norm _ _ l w ⟨w, mw⟩ rfl).symm)
  have := c (weilReciprocityMap (PolarisedDeformation.pt k' P hP) ⟨w, mw⟩) (by
    refine (LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := PolarisedDeformation.pt k' P hP) _).trans ?_
    rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, neg_neg]
    exact (congrArg _ o').trans (zpow_zero _))
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h χ P hP, MonoidHom.comp_apply] at this
  exact (congrArg _ n1.symm).trans this
end

theorem twN {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : ∃ n, SolubleTowers.PrimeCyclicTowerLe n F k := by
  induction t with
  | refl => exact ⟨0, .refl _ _⟩
  | step k' k'' d s σ η C t hd r ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .step n _ _ _ d s σ η C h hd⟩

theorem le_of_ramifiedPrimeCyclicTower {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : F ≤ k := by
  obtain ⟨n, h⟩ := twN t
  exact (SolubleTowers.twF.1 n F k h).1

theorem ramifiedPrimeCyclicTower_trans {Z F k k'} (t : RamifiedPrimeCyclicTower Z F k) (t' : RamifiedPrimeCyclicTower Z k k') : RamifiedPrimeCyclicTower Z F k' := by
  induction t' with
  | refl => exact t
  | step k' k'' d s σ η C _ hd r ih => exact .step _ _ _ d s σ η C ih hd r

theorem tr {Z F k} (L : Fld) [NumberField L] (h : F ≤ L) (u : ∀ p ∉ Z, UnrIn (rationals_le L) p) (t : RamifiedPrimeCyclicTower Z F k) :
    RamifiedPrimeCyclicTower Z L (L ⊔ k) ∧ L.relfinrank (L ⊔ k) = F.relfinrank k := by
  induction t with
  | refl => rw [sup_eq_left.2 h]; exact ⟨.refl _, by simp⟩
  | step k' k'' d s σ η C t hd r ih =>
    obtain ⟨p, hp, r⟩ := r
    obtain ⟨P, hP, rfl⟩ := ex_pt p
    rw [under_place_of_prime_eq] at hp
    haveI := hP
    haveI : NumberField (L ⊔ k' : Fld) := { to_finiteDimensional := inferInstance }
    haveI : NumberField (L ⊔ k'' : Fld) := { to_finiteDimensional := inferInstance }
    have I : Ine P ⊓ Gal k' ≤ Gal (L ⊔ k') := fun g hg =>
      mem_Gal_sup.2 ⟨BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn (rationals_le L) (u _ hp) rfl ⟨hg.1, SolubleTowers.ImaginaryQuadraticFields.gal_q0 g⟩, hg.2⟩
    have e : L ⊔ k'' = (L ⊔ k') ⊔ k'' := by rw [sup_assoc, sup_eq_right.2 C.le]
    rcases SolubleTowers.cmp k' k'' d s σ η C hd (L ⊔ k') (L ⊔ k'') le_sup_right e with c | ⟨t', τ, -, D⟩
    · exact (r ((unr_iff C hd _).2 ((CMBaseChange.unramifiedIn_iff_inertia_inf_le (AutomorphicTensorProduct.galOver_of_cyc C) C.le P hP _ rfl).2 (I.trans (Gal_anti c))))).elim
    refine ⟨.step _ _ _ d t' τ _ D ih.1 hd ⟨(PolarisedDeformation.pt _ P hP).v, by rwa [under_place_of_prime_eq], not_unramified_heckeCharCompNorm _ η P hP I r⟩, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank le_sup_left D.le, ih.2, AutomorphicTensorProduct.relfinrank_cyc D hd,
      ← IntermediateField.relfinrank_mul_relfinrank (le_of_ramifiedPrimeCyclicTower t) C.le, AutomorphicTensorProduct.relfinrank_cyc C hd]

theorem towerTranslation_holds : TowerTranslation := by
  intro F k L _ _ _ h Z u t
  haveI i : NumberField (L ⊔ k : Fld) := { to_finiteDimensional := inferInstance }
  refine ⟨le_of_ramifiedPrimeCyclicTower t, i, (tr L h u t).1, twN t, fun w hw => ?_, fun M _ l u' => ?_⟩
  · rw [BaseChangeAndInduction.Q.splitIn_iff] at hw ⊢
    intro P hP e g hg
    exact mem_Gal_sup.2 ⟨hg.2, hw P hP (AutomorphicTensorProduct.under_eq_placeUnder_of_under e) ⟨hg.1, Gal_anti h hg.2⟩⟩
  · rw [(tr M (h.trans l) u' t).2, (tr L h u t).2]
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
theorem ex_aux (k : Fld) [NumberField k] [IsCMField k] {d : ℕ} (hd : d.Prime) (S : Finset (AutomorphicTensorProduct.Pl k)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ (p : AutomorphicTensorProduct.Pl k) (η : Chr (ptV k p)), Split p ∧ p ∉ S ∧ und (rationals_le k) p ∉ Z ∧ Continuous η ∧ η ^ d = 1 ∧
      ∃ u : (ptV k p).Kˣ, ‖(u : (ptV k p).K)‖ = 1 ∧ η u ≠ 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  have fc := fd_cyc hd.pos
  obtain ⟨B, hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B S (m := 1) one_ne_zero
  obtain ⟨B', hC, -, hC'⟩ := WeilDeligneTheory.B.exists_B Z (m := 1) one_ne_zero
  obtain ⟨Q, hQ, o, sp, -⟩ := exists_t (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := Q0) (N := k ⊔ cyc d) bot_le (B ∪ B' ∪ d.primeFactors)
    (fun p hp => by
      simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | h
      exacts [hB p h, hC p h, Nat.prime_of_mem_primeFactors h]) 0
  have sp' : ∀ g ∈ Dec Q, g ∈ Gal k ∧ g ∈ Gal (cyc d) := fun g hg => mem_Gal_sup.1 (sp ⟨hg, SolubleTowers.ImaginaryQuadraticFields.gal_q0 g⟩)
  have dv := SolubleTowers.FrobeniusMatching.norm_mod (K := k) hQ d hd.pos (fun p hp => o p (by simp [Finset.mem_union, hp, -Nat.mem_primeFactors]))
    fun g hg => (sp' g hg.1).2
  obtain ⟨χ, -, hχ⟩ := PolarisedDeformation.b1b.ex_chi (ptV k (PolarisedDeformation.pt k Q hQ).v) dv
  obtain ⟨u, u0, u1⟩ := hχ (Multiplicative.ofAdd 1)
  refine ⟨(PolarisedDeformation.pt k Q hQ).v, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d).comp χ, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff k Q).2 fun g hg => (sp' g hg.1).1,
    (hB' Q fun p hp => o p (by simp [hp])).1, ?_, ?_, ?_, u, ?_, fun e => ?_⟩
  · rw [under_place_of_prime_eq]; exact (hC' Q fun p hp => o p (by simp [hp])).1
  · refine continuous_of_continuousAt_one _ (continuousAt_const.congr (f := fun _ => 1) ?_)
    filter_upwards [WeilDeligneTheory.pow_nhds (PolarisedDeformation.pt k Q hQ).v hd.ne_zero] with a ⟨y, e⟩
    show 1 = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)
    rw [e, map_pow, WeilDeligneTheory.pow_r, map_one]
  · ext a
    show ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)) ^ d : ℂˣ).1 = 1
    rw [← map_pow, WeilDeligneTheory.pow_r, map_one]; rfl
  · rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, u0, neg_zero, zpow_zero]
  · have e' : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ u) = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d 1 := e.trans (map_one _).symm
    have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective d e'
    rw [u1] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm))

theorem step0 {F N k : Fld} [NumberField N] [NumberField k] [IsCMField k] (g : GalOver F N) (hk : F ≤ k) (hU : IsUnramifiedCMField k)
    (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (T U : Finset (AutomorphicTensorProduct.Pl k)) (hT : ∀ v ∈ T, Split v ∧ AutomorphicTensorProduct.cv v ∉ T ∧ v ∉ U ∧ AutomorphicTensorProduct.cv v ∉ U)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' d s σ ξ), Ok C.le ∧
      (∃ p, und (rationals_le k) p ∉ Z ∧ ¬ ξ.Unr p) ∧ (∀ v ∈ U, SplitIn C.le v) ∧
      ∀ Q hQ, (PolarisedDeformation.pt k Q hQ).v ∈ T → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q := by
  have cvv : ∀ v : AutomorphicTensorProduct.Pl k, AutomorphicTensorProduct.cv (AutomorphicTensorProduct.cv v) = v := fun v => by
    have h := (AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2
    exact (h.1 v).1
  obtain ⟨p, τ, ps, pS, pZ, τc, τd, u, un, τu⟩ := ex_aux k hd (T ∪ U ∪ (T ∪ U).image AutomorphicTensorProduct.cv) Z
  have p1 : p ∉ T ∪ U := fun h => pS (Finset.mem_union_left _ h)
  have p2 : AutomorphicTensorProduct.cv p ∉ T ∪ U := fun h => pS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, cvv p⟩))
  have hex : ∀ v : AutomorphicTensorProduct.Pl k, ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ (η ≠ 1 → v ∈ T ∨ v = p) ∧
      (v = p → ∃ u : (ptV k v).Kˣ, ‖(u : (ptV k v).K)‖ = 1 ∧ η u ≠ 1) ∧ (v ∈ T →
      ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ), ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal →
        Q.under (𝓞 k) = v.asIdeal → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q) := fun v => by
    by_cases e : v = p
    · subst e
      exact ⟨τ, τc, τd, fun _ => .inr rfl, fun _ => ⟨u, un, τu⟩, fun h => (p1 (Finset.mem_union_left _ h)).elim⟩
    by_cases hv : v ∈ T ∧ ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 k) = v.asIdeal ∧ relDecompGroup N k Q = H₀
    · obtain ⟨m, Q, hQ, ho, e'⟩ := hv
      obtain ⟨η, a, b, c'⟩ := CMBaseChange.not_le_relDecompGroup_of_eq g hk hd φ hφ hg v Q hQ ho e'
      exact ⟨η, a, b, fun _ => .inl m, fun h => (e h).elim, fun _ => c'⟩
    · exact ⟨1, continuous_const, MonoidHom.ext fun a => by simp, fun h => (h rfl).elim, fun h => (e h).elim,
        fun m _ _ _ _ _ _ _ Q hQ ho e' => (hv ⟨m, Q, hQ, ho, e'⟩).elim⟩
  choose η h1 h2 h3 h4 h5 using hex
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, hOk, -, hloc⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds k d k (insert p (T ∪ U)) η hU hd inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ fun v _ => ⟨h1 v, h2 v, fun n => by
      rcases h3 v n with m | rfl
      · obtain ⟨a, b, -, c⟩ := hT v m
        refine ⟨a, fun h => ?_⟩
        rcases Finset.mem_insert.1 h with e | h
        · exact p2 (by rw [← e, cvv]; exact Finset.mem_union_left _ m)
        · exact (Finset.mem_union.1 h).elim b c
      · exact ⟨ps, fun h => (Finset.mem_insert.1 h).elim ps p2⟩⟩
  refine ⟨k', i₁, i₂, s, σ, ξ, C, hOk, ⟨p, pZ, fun c => ?_⟩, fun v hv => ?_, fun Q hQ m => ?_⟩
  · obtain ⟨u, a, b⟩ := h4 p rfl
    exact b (by rw [← hloc p (Finset.mem_insert_self _ _)]; exact c u a)
  · refine ((AutomorphicTensorProduct.places k k' d s σ ξ C hd v).2.1).2 ((hloc v (by simp [hv])).trans ?_)
    by_contra n
    rcases h3 v n with m | rfl
    · exact (hT v m).2.2.1 hv
    · exact p1 (Finset.mem_union_right _ hv)
  · exact h5 _ m k' s σ ξ C (hloc _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))) Q hQ rfl
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
structure TowerBaseChangeData₂ {F : Fld} [NumberField F] (R B : Finset (AutomorphicTensorProduct.Pl F)) where
  k : Fld
  [nf : NumberField k]
  [cm : IsCMField k]
  h : F ≤ k
  unr : IsUnramifiedCMField k
  sp : ∀ w, und h w ∈ R → Split w
  spl : ∀ v ∈ B, SplitIn h v
attribute [instance] TowerBaseChangeData₂.nf TowerBaseChangeData₂.cm
variable {F N : Fld} [NumberField F] [NumberField N] {R B : Finset (AutomorphicTensorProduct.Pl F)} (Z : Finset (AutomorphicTensorProduct.Pl Q0))
def Rel (a b : TowerBaseChangeData₂ R B) : Prop := Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl F))) a.k b.k ∧ RamifiedPrimeCyclicTower Z a.k b.k
variable {Z}
theorem Rel.trans {a b c : TowerBaseChangeData₂ R B} (h : Rel Z a b) (h' : Rel Z b c) : Rel Z a c :=
  ⟨(AutomorphicTensorProduct.towerF _ _ _ h.1).2.1 _ h'.1, ramifiedPrimeCyclicTower_trans h.2 h'.2⟩
theorem Rel.le {a b : TowerBaseChangeData₂ R B} (h : Rel Z a b) : a.k ≤ b.k := le_of_ramifiedPrimeCyclicTower h.2

theorem mem_ovr_iff_und_mem {k : Fld} [NumberField k] (h : F ≤ k) (P hP) : P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)) ↔ und h (PolarisedDeformation.pt k P hP).v ∈ R := by
  rw [under_place_of_prime_eq]
  refine ⟨fun ⟨_, v, hv, e⟩ => ?_, fun m => ⟨hP, _, m, rfl⟩⟩
  rwa [show (PolarisedDeformation.pt F P hP).v = v from HeightOneSpectrum.ext e]

variable (Z)
theorem step1 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    (T : Finset (AutomorphicTensorProduct.Pl a.k)) (hT : ∀ v ∈ T, und a.h v ∈ R ∧ AutomorphicTensorProduct.cv v ∉ T)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ b, Rel Z a b ∧ ∀ Q hQ, (PolarisedDeformation.pt a.k Q hQ).v ∈ T → relDecompGroup N a.k Q = H₀ → ¬ H₀ ≤ relDecompGroup N b.k Q := by
  have mU : ∀ w, w ∈ B.biUnion (ov a.h) ↔ und a.h w ∈ B := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, ok, r, sU, key⟩ := step0 g a.h a.unr Z T (B.biUnion (ov a.h)) (fun v hv => by
    obtain ⟨m, c⟩ := hT v hv
    refine ⟨a.sp v m, c, fun h => (hB _ ((mU v).1 h)).1 m, fun h => ?_⟩
    rw [mU] at h
    rcases tc with t | t
    · rw [SolubleTowers.Tc.placeBelow_conjPlace₂ a.h t] at h
      exact (hB _ h).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace] at h
      have := (hB _ h).2
      have e := (AutomorphicTensorProduct.splitF F F F le_rfl le_rfl).2.2.2.2
      rw [(e.1 _).1] at this
      exact this m) hd φ hφ hg
  have sf := AutomorphicTensorProduct.splitF F a.k k' a.h C.le
  refine ⟨⟨k', a.h.trans C.le, ok.1, fun w hw => ?_, fun v hv => ?_⟩, ⟨.step _ _ _ d s σ ξ C (.refl _) hd ok.1 fun v => ?_,
    .step _ _ _ d s σ ξ C (.refl _) hd r⟩, key⟩
  · rw [(sf.1 w).1] at hw
    have e := (AutomorphicTensorProduct.splitF a.k k' k' C.le le_rfl).2.2.2.2
    exact e.2.2 w (a.sp _ hw)
  · exact (sf.2.1 v).2.2 (a.spl v hv) fun w hw => sU w ((mU w).2 (hw ▸ hv))
  · by_cases c : Split v
    · exact .inl c
    refine .inr (.inr ⟨(ok.2 v).resolve_left c, Set.disjoint_left.2 fun P ⟨hP, w, hw, e⟩ m => c (a.sp v ?_)⟩)
    obtain rfl : w = v := hw
    have := (mem_ovr_iff_und_mem a.h P hP).1 m
    rwa [show (PolarisedDeformation.pt a.k P hP).v = w from HeightOneSpectrum.ext e] at this

theorem step2 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    {P₀ : Ideal Zb} (h₀ : P₀.IsMaximal) (ne : relDecompGroup N a.k P₀ ≠ Gal N)
    (mx : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), relDecompGroup N a.k P₀ ≤ relDecompGroup N a.k P → relDecompGroup N a.k P = relDecompGroup N a.k P₀) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), ¬ relDecompGroup N a.k P₀ ≤ relDecompGroup N b.k P := by
  obtain ⟨d, hd, φ, hφ, hg⟩ := CMBaseChange.exists_prime_order_character_relDecompGroup g a.h P₀ h₀ ne
  have mS : ∀ w, w ∈ R.biUnion (ov a.h) ↔ und a.h w ∈ R := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  have e := (AutomorphicTensorProduct.splitF a.k a.k a.k le_rfl le_rfl).2.2.2.2
  obtain ⟨T, t1, t2, t3⟩ := CMBaseChange.exists_half_of_involution AutomorphicTensorProduct.cv (fun v => (e.1 v).1) (R.biUnion (ov a.h)) fun v hv => a.sp v ((mS v).1 hv)
  obtain ⟨b, ab, kb⟩ := step1 Z g tc hB a T (fun v hv => ⟨(mS v).1 (t1 hv), t2 v hv⟩) hd φ hφ hg
  have mT : ∀ w, w ∈ (R.biUnion (ov a.h) \ T).biUnion (ov ab.le) ↔ und ab.le w ∈ R.biUnion (ov a.h) ∧ und ab.le w ∉ T :=
    fun w => by rw [← Finset.mem_sdiff]; simp only [Finset.mem_biUnion (t := ov ab.le), BaseChangeAndInduction.mem_placesOver₆, exists_eq_right']
  obtain ⟨c, bc, kc⟩ := step1 Z g tc hB b ((R.biUnion (ov a.h) \ T).biUnion (ov ab.le)) (fun w hw => by
    obtain ⟨m, n⟩ := (mT w).1 hw
    refine ⟨?_, fun h => ((mT _).1 h).2 ?_⟩
    · rw [show und b.h w = und a.h (und ab.le w) from BaseChangeAndInduction.placeUnder_trans₂ a.h ab.le w]; exact (mS _).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace]; exact (t3 _ m).resolve_left n) hd φ hφ hg
  refine ⟨c, ab.trans bc, fun P hP l => ?_⟩
  have l1 := l.trans (CMBaseChange.relDecompGroup_anti N bc.le P)
  have l2 := CMBaseChange.relDecompGroup_anti N ab.le P
  have e0 := mx P hP (l1.trans l2)
  by_cases m : (PolarisedDeformation.pt a.k P hP.1).v ∈ T
  · exact kb P hP.1 m e0 l1
  · refine kc P hP.1 ((mT _).2 ?_) (le_antisymm (l2.trans e0.le) l1) l
    rw [under_place_of_prime_eq]
    exact ⟨(mS _).2 ((mem_ovr_iff_und_mem a.h P hP.1).1 hP), m⟩

theorem ind (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal b.k ≤ Gal N := by
  induction hm : {H : Subgroup G | Gal N ≤ H ∧ ∃ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), H ≤ relDecompGroup N a.k P}.ncard
    using Nat.strong_induction_on generalizing a with | _ m ih => ?_
  by_cases hall : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal a.k ≤ Gal N
  · exact ⟨a, ⟨.refl _, .refl _⟩, hall⟩
  push Not at hall
  obtain ⟨P₁, h₁, hne⟩ := hall
  obtain ⟨P₀, h₀, ne, mx⟩ := CMBaseChange.exists_maximal_relDecompGroup h₁ hne
  obtain ⟨b, ab, key⟩ := step2 Z g tc hB a h₀.1 ne mx
  have : (Gal N).FiniteIndex := gal_fi inferInstance
  obtain ⟨c, bc, h⟩ := ih _ (hm ▸ Set.ncard_lt_ncard ⟨fun H ⟨h1, P, hP, h2⟩ => ⟨h1, P, hP, h2.trans (CMBaseChange.relDecompGroup_anti N ab.le P)⟩,
    fun hsub => by
      obtain ⟨-, P, hP, h⟩ := hsub ⟨CMBaseChange.gal_le_relDecompGroup N a.k P₀, P₀, h₀, le_rfl⟩
      exact key P hP h⟩ ((CMBaseChange.finite_subgroups_ge_of_finiteIndex (Gal N)).subset fun H h => h.1)) b rfl
  exact ⟨c, ab.trans bc, h⟩

theorem fld : PrescribedDecompositionFields := by
  intro F N _ _ R B Z tc g hB
  obtain ⟨Q, sp, -, -, p₁, n₁, p₂, n₂, r₁, -, u₂, r₂⟩ := TotallyRealFunctoriality.v4 F (R ∪ B ∪ Z.biUnion (ov (rationals_le F))) tc
  have nz : ∀ p ∉ R ∪ B ∪ Z.biUnion (ov (rationals_le F)), und (rationals_le F) p ∉ Z := fun p h m =>
    h (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩))
  have sR : Q.Spl R := fun v hv => sp v (by simp [hv])
  have t0 : RamifiedPrimeCyclicTower Z F Q.k := by
    obtain ⟨P, hP, rfl⟩ := ex_pt p₂
    haveI := hP
    refine .step _ _ _ 2 _ _ _ Q.C₂ (.step _ _ _ 2 _ _ _ Q.C₁ (.refl _) Nat.prime_two ⟨p₁, nz _ n₁, r₁⟩) Nat.prime_two
      ⟨(PolarisedDeformation.pt Q.E P hP).v, ?_, not_unramified_heckeCharCompNorm _ _ P hP (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn Q.C₁.le ((unr_iff Q.C₁ Nat.prime_two _).1 u₂) rfl) r₂⟩
    have := nz _ n₂
    rwa [under_place_of_prime_eq] at this ⊢
  let a : TowerBaseChangeData₂ R B := ⟨Q.k, Q.le, Q.base.1, fun w hw => (sR _ hw).2.2 w rfl, fun v hv =>
    ((AutomorphicTensorProduct.splitF F Q.E Q.k Q.C₁.le Q.C₂.le).2.1 v).2.2 (sp v (by simp [hv])).1 (sp v (by simp [hv])).2.1⟩
  obtain ⟨b, ab, h⟩ := ind Z g tc hB a
  exact ⟨b.k, b.nf, b.cm, b.h, (AutomorphicTensorProduct.towerF _ _ _ ab.1).2.2.2.2 Q.base, ramifiedPrimeCyclicTower_trans t0 ab.2, b.spl, ⟨Q, sR, ab.1⟩,
    fun P hP m => h P ⟨hP, _, m, rfl⟩⟩
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
namespace CyclicBaseChange.E
theorem fld : PrescribedDecompositionFields := PrescribedDecompositionChoice.fld
theorem towerTranslation_proof : TowerTranslation := PrescribedDecompositionChoice.towerTranslation_holds
end CyclicBaseChange.E
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.UnramifiedSupportDatum
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence
open LocalLanglandsCorrespondence.ga (chi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section loc
variable {x : Pt}
theorem chi_nu {p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ} (u : IsUnramifiedIrreducible p.1) : ∃ z : ℂ, chi x p = chQ x (nu x z) := by
  obtain ⟨z, -, e⟩ := SolubleTowers.UnramifiedConstituents.chi_nu (x := x) (p := (p.1, 0)) u rfl
  refine ⟨z + p.2, ?_⟩
  rw [nu_add, E.character_mul_normQuasicharacter ga.rc, ← e]
  simp [chi]
theorem unramified_of_inertia_character_eq (Z : SupercuspidalCorrespondenceExists) {S : Multiset (Cl x)} (c : AllCuspidal S) (u : ∀ g ∈ LocalInertiaGroup x.k x.P, continuous_galois_character_reciprocity.SupportCharacterSum x S g = continuous_galois_character_reciprocity.SupportCharacterSum x S 1) : UnrS S := by
  obtain ⟨s, hs⟩ := Z x
  have u := SolubleTowers.UnramifiedConstituents.unr_all (continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs c) u
  have : Nonempty (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) := ⟨(trivialIrreducibleWeilCharacter _ _, 0)⟩
  choose! f hf using fun a (m : a ∈ S) => ga.exists_eq_chi_of_isIrredWeilChar (continuous_galois_character_reciprocity.irC_wc Z hs (c a m))
  rw [ga.dec_eq (continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs c) (M := S.map f) (by
    rw [Multiset.map_map]; exact congrArg _ (Multiset.map_congr rfl fun a m => (hf a m).symm))] at u
  intro a m
  obtain ⟨z, e⟩ := chi_nu (u _ (Multiset.mem_map_of_mem f m))
  have e' := (hf a m).trans e
  have d : dm a = 1 := by
    have a1 := ga.isWeilChar_apply_one (ga.ic_of_irC (continuous_galois_character_reciprocity.irC_wc Z hs (c a m)))
    rw [e', ga.isWeilChar_apply_one (ga.isCharacter_chQ (nu_cont z))] at a1
    exact_mod_cast a1.symm
  obtain ⟨χ, kχ, rfl⟩ := exists_charClass_of_dim_eq_one d
  exact ⟨z, congrArg _ (SolubleTowers.UnramifiedConstituents.localCharacter_injective ((continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs kχ).symm.trans e'))⟩
theorem card_rk {S : Multiset (Cl x)} (u : UnrS S) : rk S = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨z, rfl⟩ := u a (by simp)
    rw [rk_cons, ih fun b m => u b (by simp [m]), dim_charClass (nu_cont z), Multiset.card_cons, add_comm]
theorem two_cases {α : Type*} (M : Multiset α) (f : α → ℕ) (p : ∀ a ∈ M, 0 < f a) (h : (M.map f).sum = 2) :
    (∃ a, M = {a} ∧ f a = 2) ∨ ∃ a b, M = {a, b} ∧ f a = 1 ∧ f b = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a M _ =>
    induction M using Multiset.induction_on with
    | empty => exact .inl ⟨a, rfl, by simpa using h⟩
    | cons b M _ =>
      have pa := p a (by simp)
      have pb := p b (by simp)
      induction M using Multiset.induction_on with
      | empty =>
        simp at h
        exact .inr ⟨a, b, rfl, by omega, by omega⟩
      | cons c M _ =>
        have pc := p c (by simp)
        simp at h
        omega
theorem shape {a : Cl x} {M} (hM : IsUnlinkedSegmentProduct a M) (t : ∀ p ∈ M, Ex p.1 0) (u : UnrS (supp a)) (d : dm a = 2) :
    (∃ z₁ z₂ : ℂ, z₁.re = 0 ∧ z₂.re = 0 ∧ supp a = {ch (nu x z₁), ch (nu x z₂)}) ∨
    ∃ z : ℂ, z.re = 0 ∧ supp a = {ch (nu x (z + 1 / 2)), ch (nu x (z - 1 / 2))} := by
  have c : (M.map fun p => p.2 + 1).sum = 2 := by
    rw [← d, ← rk_supp (by omega), card_rk u, hM.supp, Multiset.card_bind]
    exact congrArg _ (Multiset.map_congr rfl fun p _ => by simp [str])
  have cu := AutomorphicTensorProduct.TowerSupportLifts.centre_unr hM u
  rcases two_cases M _ (fun _ _ => Nat.succ_pos _) c with ⟨⟨p, j⟩, rfl, e⟩ | ⟨⟨p, j⟩, ⟨p', j'⟩, rfl, e, e'⟩
  · obtain rfl : j = 1 := by simpa using e
    obtain ⟨z, rfl⟩ : ∃ z, p = ch (nu x z) := cu _ (Multiset.mem_singleton_self _)
    refine .inr ⟨z, TensorLocalData.re_eq_of_hasCentralExponent_character (x := x) (w := z) (t (BaseChangeAndInduction.ch (nu x z), 1) (Multiset.mem_singleton_self _)), ?_⟩
    rw [hM.supp, Multiset.singleton_bind, str]
    show Multiset.map _ (Finset.range (1 + 1)).val = _
    rw [show (Finset.range (1 + 1)).val = {1, 0} by decide]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, twist_charClass, ← nu_add]
    rw [show z + 1 / 2 = ((1 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) / 2 + z by push_cast; ring,
      show z - 1 / 2 = ((0 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) / 2 + z by push_cast; ring]
  · obtain rfl : j = 0 := by simpa using e
    obtain rfl : j' = 0 := by simpa using e'
    obtain ⟨z, rfl⟩ : ∃ z, p = ch (nu x z) := cu (p, 0) (by simp)
    obtain ⟨z', rfl⟩ : ∃ z, p' = ch (nu x z) := cu (p', 0) (by simp)
    refine .inl ⟨z, z', TensorLocalData.re_eq_of_hasCentralExponent_character (x := x) (w := z) (t (BaseChangeAndInduction.ch (nu x z), 0) (by simp)), TensorLocalData.re_eq_of_hasCentralExponent_character (x := x) (w := z') (t (BaseChangeAndInduction.ch (nu x z'), 0) (by simp)), ?_⟩
    rw [hM.supp]
    simp [str, twist_charClass, ← nu_add]
end loc
variable {k : Fld} [NumberField k]
def HasUnitaryLocalExponents (π : CF k) (v : AutomorphicTensorProduct.Pl k) (z₁ z₂ : ℂ) : Prop := z₁.re = 0 ∧ z₂.re = 0 ∧ cc (localComponentClass π.f v) = nu _ z₁ * nu _ z₂ ∧
  (SphI {π} v → satI {π} v = {(SymplecticTransfer.qv v : ℂ) ^ (-z₁), (SymplecticTransfer.qv v : ℂ) ^ (-z₂)}) ∧
  (¬ SphI {π} v → z₁ = z₂ ∧ isobaricSupport {π} v = {ch (nu _ (z₁ + 1 / 2)), ch (nu _ (z₁ - 1 / 2))})
theorem lc (I : In) (S : SupercuspidalCorrespondenceExists) (π : CF k) (r : π.rk = 2) (un : π.f.Unitary) (v : AutomorphicTensorProduct.Pl k)
    (t : SymmetricPowerDeduction.Loc.IsTemperedParameter₂ (π.f.par (ptV k v))) (u : UnrS (isobaricSupport {π} v)) : ∃ z₁ z₂, HasUnitaryLocalExponents π v z₁ z₂ := by
  obtain ⟨-, t1, -, t2⟩ := (TotallyRealFunctoriality.smf I S).2 k π v un
  obtain ⟨M, hM, tM⟩ := t1.2 t
  have e1 : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
  have e2 : satI {π} v = sat (π.f.loc v) := by simp [satI]
  have e3 : SphI {π} v ↔ (π.f.loc v).Sph := by simp [SphI]
  obtain ⟨-, -, -, d, -, -, -, -, -, -, g, -⟩ := I.glob k _ π.f v π.2
  have d2 : dm (localComponentClass π.f v) = 2 := d.trans r
  have c := multisetCentralChar_support (a := localComponentClass π.f v) (by omega)
  rw [e1] at u
  unfold HasUnitaryLocalExponents
  rw [e1, e2, e3]
  rcases shape hM tM u d2 with ⟨z₁, z₂, a, b, e⟩ | ⟨z, a, e⟩
  · have := g {z₁, z₂} (by simpa using e) (by simp [a, b])
    refine ⟨z₁, z₂, a, b, ?_, fun _ => by simpa using this.2, fun n => (n this.1).elim⟩
    rw [← c, e]
    simp [centralChar_charClass (nu_cont _)]
  · refine ⟨z, z, a, a, ?_, fun s => ?_, fun _ => ⟨rfl, e⟩⟩
    · rw [← c, e]
      simp only [Multiset.insert_eq_cons, multisetCentralChar_cons, multisetCentralChar_singleton, centralChar_charClass (nu_cont _), ← nu_add]
      congr 1; ring
    · obtain ⟨χ, kχ, nχ, q⟩ := unitarySupport_of_satake_norm_one I.glob π.2 s (e2 ▸ ((t2 s).1 t).2) (ch (nu _ (z + 1 / 2))) (by rw [e]; simp)
      have := TensorLocalData.re_eq_of_hasCentralExponent_character (q ▸ (hasCentralExponent_char_zero_iff kχ).2 nχ : Ex (ch (nu (ptV k v) (z + 1 / 2))) 0)
      simp [a] at this
theorem exists_dual_datum_of_inputs (I : In) : DualDatumExists := fun k _ D => by
  have iv : ∀ (l : ℤ) (t : ℝ) (x : ℂˣ), (chC l (t * Complex.I) x)⁻¹ = chC (-l) (((-t : ℝ) : ℂ) * Complex.I) x := fun l t x =>
    inv_eq_of_mul_eq_one_right (by rw [Loc.chC_mul _ _ _ _ x.ne_zero]; simp [chC])
  have e : ({cf D.π.f.dual D.π.2} : Isob k) = dualI {D.π} := by simp [dualI]
  refine ⟨{ π := cf D.π.f.dual D.π.2, two := D.two, uni := D.uni.dual, C := D.C.dual, Sig := D.Sig, sph := fun v hv => ?_, st := fun v hv => ?_, l := fun i w => -D.l i.rev w, t := fun i w => -D.t i.rev w, par := fun w => ?_, arch := fun x => ?_ }, rfl, rfl, e⟩
  · obtain ⟨s, t⟩ := D.sph v hv
    obtain ⟨a, b⟩ := AutomorphicTensorProduct.sat_dual I.glob I.exp D.π.2 D.uni (s _ (Multiset.mem_singleton_self _))
    refine ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact a, ?_⟩
    simp only [satI, Multiset.singleton_bind] at t ⊢
    refine b.trans ?_
    rw [t, Multiset.pair_comm]
    simp [UnitaryIdeleCharacterPair.dual]
  · obtain ⟨a, z, z0, b, c⟩ := D.st v hv
    refine ⟨by simp [UnitaryIdeleCharacterPair.dual, a], -z, by simp [z0], ?_, ?_⟩
    · rw [Complex.cpow_neg, b]
      simp [UnitaryIdeleCharacterPair.dual, a]
    · rw [e, pg.isobaricSupport_dual I, c, Multiset.pair_comm]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, classDual_character, ← nu_neg]
      congr 4 <;> ring
  · refine (((LocalCoefficients.locInf k _ D.π.f).2 w).2.1).trans ?_
    rw [D.par w, Multiset.pair_comm]
    simp
  · obtain ⟨a, b⟩ := D.arch x
    simp only [UnitaryIdeleCharacterPair.dual, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, a, b, ← Finset.prod_inv_distrib, iv]
    exact ⟨rfl, rfl⟩
end CyclicBaseChange.E.UnramifiedSupportDatum
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.UnramifiedSupportDatum
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open MoretBaillyTheory.HeckeCharacterFromIdealChar (cF continuous_auxIdeleCharacter cF_jI_eq_zpow cF_eq_finprod cF_eq_one_of_mem_units order_eq_of_norm_eq b_fin)
variable {k : Fld} [NumberField k]
theorem norm_complexCharacter_imaginary (l : ℤ) (t : ℝ) (x : ℂˣ) : ‖chC l (t * Complex.I) x‖ = 1 := by
  simp [chC, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 x.ne_zero)]
def cI (l : CP k → ℤ) (t : CP k → ℝ) : IdeleGroup₃ k →* ℂˣ :=
  MonoidHom.mk' (fun x => ∏ w, Units.map (Loc.complexCharHom (l w) (t w * Complex.I)) (x.1.2 w)) fun x y => by
    simp [Finset.prod_mul_distrib]
theorem archimedeanCharacter_eq_prod (l : CP k → ℤ) (t : CP k → ℝ) (x : IdeleGroup₃ k) : (cI l t x : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x.1.2 w) := by
  simp [cI, Loc.complexCharHom]
theorem continuous_archimedeanCharacter (l : CP k → ℤ) (t : CP k → ℝ) : Continuous (cI l t) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  refine (continuous_finsetProd Finset.univ fun w _ => ?_ :
    Continuous fun x : IdeleGroup₃ k => ∏ w, chC (l w) (t w * Complex.I) (x.1.2 w)).congr fun x => (archimedeanCharacter_eq_prod l t x).symm
  have c : Continuous fun x : IdeleGroup₃ k => ((x.1.2 w : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  have c' : Continuous fun x : IdeleGroup₃ k => ((‖((x.1.2 w : ℂˣ) : ℂ)‖ : ℝ) : ℂ) := Complex.continuous_ofReal.comp c.norm
  exact ((c.div c' fun x => by simp).zpow₀ _ fun x => .inl (by simp)).mul
    (c'.cpow continuous_const fun x => by simp)
theorem norm_cF_eq_one (b : AutomorphicTensorProduct.Pl k → ℂˣ) (h : ∀ v, ‖(b v : ℂ)‖ = 1) (a : IdeleGroup₃ k) : ‖(cF b a : ℂ)‖ = 1 := by
  rw [cF_eq_finprod]
  exact finprod_induction (fun u : ℂˣ => ‖(u : ℂ)‖ = 1) (by simp) (fun x y a b => by simp [a, b]) fun v => by simp [h]
theorem co_prod (ω : Hecke k) (x : CP k → ℂˣ) : ω.χ ((1, x), 1) = ∏ w, ω.co w (x w) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod (ω.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) _ _
theorem od0 {v : AutomorphicTensorProduct.Pl k} {x : (AdelicSymplecticBasics.Fv k v)ˣ} (h : ‖x.val‖ = 1) : WeilDeligneTheory.F.od x = 0 :=
  order_eq_of_norm_eq (n := 0) (by rw [neg_zero, zpow_zero]; exact h)
theorem od1 (v : AutomorphicTensorProduct.Pl k) : WeilDeligneTheory.F.od (SymplecticTransfer.unif v) = 1 := order_eq_of_norm_eq (n := 1) (by rw [zpow_neg_one]; exact SymplecticTransfer.norm_unif v)
theorem nu0 {v : AutomorphicTensorProduct.Pl k} (z : ℂ) {x : (AdelicSymplecticBasics.Fv k v)ˣ} (h : ‖x.val‖ = 1) : nu (ptV k v) z x = 1 := Units.ext (by
  rw [E.coe_normQuasicharacter, show (E.F.od x : ℤ) = 0 from od0 h]; simp)
theorem dat_ex (I : In) (S : SupercuspidalCorrespondenceExists) (π : CF k) (r : π.rk = 2) (un : π.f.Unitary) (t : TotallyRealAndCMFunctoriality.Tempered ⟨π.1, π.2, un⟩)
    (u : ∀ v, UnrS (isobaricSupport {π} v)) : ∃ D : Dat k, D.π = π ∧ ∀ v ∈ D.Sig, ¬ SphI {π} v := by
  choose z₁ z₂ h using fun v => lc I S π r un v (t.1 v) (u v)
  have pc : ∀ w, ∃ a b : ℤ × ℂ, π.f.parC w = {a, b} := fun w => by
    obtain ⟨a, -, e, -⟩ := (((LocalCoefficients.locInf k _ π.f).2 w).1 _).2 rfl
    exact Multiset.card_eq_two.1 (by rw [e]; simpa using r)
  choose a b hab using pc
  have im : ∀ w, ∀ c ∈ π.f.parC w, ((c.2.im : ℝ) : ℂ) * Complex.I = c.2 := fun w c m => by
    have := t.2.2 w c m
    apply Complex.ext <;> simp [this]
  have ia := fun w => im w (a w) (by rw [hab]; simp)
  have ib := fun w => im w (b w) (by rw [hab]; simp)
  have hω : π.f.IsCC (LocalBaseChange₃.om1 π) := π.f.exists_cc.choose_spec
  have ol : ∀ v x, (LocalBaseChange₃.om1 π).χ (localIdeleEmbedding₂ v x) = nu (ptV k v) (z₁ v) x * nu (ptV k v) (z₂ v) x := fun v x => by
    rw [← Hecke.loc_apply]
    exact congrArg (fun c : Chr (ptV k v) => c x) ((LocalBaseChange₃.localChar_globalCentralChar π v).trans (h v).2.2.1)
  let β : AutomorphicTensorProduct.Pl k → ℂˣ := fun v => nu (ptV k v) (z₁ v) (SymplecticTransfer.unif v)
  have βv : ∀ v, (β v : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z₁ v) := fun v => TensorLocalData.nu_unif (x := ptV k v) _
  let χ : IdeleGroup₃ k →* ℂˣ := cF β * cI (fun w => (a w).1) fun w => (a w).2.im
  have χv : ∀ x, χ x = cF β x * cI (fun w => (a w).1) (fun w => (a w).2.im) x := fun _ => rfl
  have χn : ∀ x, ‖(χ x : ℂ)‖ = 1 := fun x => by
    rw [χv, Units.val_mul, norm_mul, norm_cF_eq_one β fun v => by
      rw [βv, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]; simp [(h v).1], archimedeanCharacter_eq_prod]
    simp [norm_complexCharacter_imaginary]
  have χj : ∀ v x, χ (localIdeleEmbedding₂ v x) = β v ^ WeilDeligneTheory.F.od x := fun v x => by
    rw [χv, cF_jI_eq_zpow, show cI _ _ (localIdeleEmbedding₂ v x) = 1 from Units.ext (by rw [archimedeanCharacter_eq_prod]; simp [localIdeleEmbedding₂, chC]), mul_one]
  have χc : Continuous χ := (continuous_auxIdeleCharacter β).mul (continuous_archimedeanCharacter _ _)
  have χi : ∀ x : CP k → ℂˣ, (χ ((1, x), 1) : ℂ) = ∏ w, chC (a w).1 ((a w).2.im * Complex.I) (x w) := fun x => by
    rw [χv, cF_eq_one_of_mem_units β (a := ((1, x), 1)) (one_mem _), one_mul, archimedeanCharacter_eq_prod]
  let C : UnitaryIdeleCharacterPair k := ⟨χ, (LocalBaseChange₃.om1 π).χ * χ⁻¹, χc, (LocalBaseChange₃.om1 π).cont.mul χc.inv, χn, fun x => by simp [χn, ComplexGammaQuotient.cc_norm π.f un hω],
    fun x => by simp [(LocalBaseChange₃.om1 π).triv], fun v x hx => by simp [χj, ol, od0 hx, nu0 _ hx]⟩
  have c1 : ∀ v, C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = β v := fun v => by simp [C, χj, od1]
  have c2 : ∀ v, C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = nu (ptV k v) (z₂ v) (SymplecticTransfer.unif v) := fun v => by
    simp [C, χj, od1, ol, β, mul_inv_cancel_comm]
  have fin : {v | ¬ SphI {π} v}.Finite := sph_ev I {π}
  refine ⟨{ π := π, two := r, uni := un, C := C, Sig := fin.toFinset, sph := fun v hv => ?_, st := fun v hv => ?_, l := ![fun w => (a w).1, fun w => (b w).1], t := ![fun w => (a w).2.im, fun w => (b w).2.im], par := fun w => ?_, arch := fun x => ⟨χi x, ?_⟩ }, rfl, fun v hv => fin.mem_toFinset.1 hv⟩
  · have s : SphI {π} v := by simpa using hv
    refine ⟨s, ?_⟩
    rw [(h v).2.2.2.1 s, c1, c2, βv]
    exact congrArg (fun y : ℂ => ({_, y} : Multiset ℂ)) (TensorLocalData.nu_unif (x := ptV k v) _).symm
  · obtain ⟨e, f⟩ := (h v).2.2.2.2 (fin.mem_toFinset.1 hv)
    exact ⟨by rw [c1, c2, ← e], z₁ v, (h v).1, by rw [c1, βv], f⟩
  · simp [ia, ib, hab]
  · have : C.χ₂ ((1, x), 1) = (LocalBaseChange₃.om1 π).χ ((1, x), 1) * (χ ((1, x), 1))⁻¹ := rfl
    rw [this, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_eq_iff_eq_mul₀ (Units.ne_zero _), χi, co_prod, Units.coe_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← hecke_det_complexInclusion, ((LocalCoefficients.locInf k _ π.f).2 w).2.2.2 _ hω, hab, Loc.chC_mul _ _ _ _ (x w).ne_zero]
    simp [ia, ib, add_comm]
end CyclicBaseChange.E.UnramifiedSupportDatum
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence UnramifiedSupportDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem UnramifiedSupportDatum.lev (x : Pt) (A : Isob x.k) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → wI x A g = wI x A 1 := by
  obtain ⟨ρ, ⟨N, f, s⟩, e⟩ : IC x _ (wI x A) := recs.isWeilChar_paramChar _
  refine ⟨N, f, fun g hg hN => ?_⟩
  have w := (weil.le x).1 hg
  rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ w, subgroupExtendByZero_of_mem₂ _ (one_mem _), s ⟨g, w⟩ hg hN, s ⟨1, one_mem _⟩ (one_mem _) (one_mem _)]
theorem dat : BaseChangeDichotomy := fun F L _ _ h π tr r un => by
  have I := Top.inn
  have S := Top.o2.sch
  have fin : {v | ¬ SphI {π} v}.Finite := sph_ev I {π}
  choose M fM hM using fun v => lev (ptV F v) {π}
  obtain ⟨N, fN, nN, hN⟩ := exists_big (fun i : Option fin.toFinset => Option.rec L (fun v => M v.1) i) (by
    rintro (_ | v)
    exacts [(inferInstance : FiniteDimensional ℚ L), fM _])
  have nf : NumberField N := { to_finiteDimensional := fN }
  have gL : Gal N ≤ Gal L := hN none
  have FN : F ≤ N := h.trans (by
    have := IntermediateField.fixedField_le gL
    rwa [Gal, Gal, InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at this)
  refine ⟨N, nf, fin.toFinset, ⟨FN, fun g _ a ha => nN.conj_mem a ha g⟩, fun v => fin.mem_toFinset, ?_⟩
  intro k _ _ _ h' n _ tw _ hd
  have uπ : AutomorphicTensorProduct.Unit {π} := fun τ m => by rw [Multiset.mem_singleton.1 m]; exact un
  obtain ⟨A, rA, hu, hs⟩ := SolubleTowers.M.bct n F k h' ((SolubleTowers.twF.2.2.2.2.2.1 F).1 tr) tw {π}
  obtain ⟨uA, -, iA⟩ := hu uπ
  have r2 : rank A = 2 := by rw [rA]; simpa [rank] using r
  refine ⟨A, ⟨uA, r2, hs, iA⟩, ?_⟩
  rcases two_cases A CF.rk (fun a _ => a.2) r2 with ⟨σ, rfl, rσ⟩ | ⟨a, b, rfl, ra, rb⟩
  swap
  · exact .inr (by simp [ra, rb])
  have uσ := uA σ (Multiset.mem_singleton_self σ)
  have wb : WBC h' {π} {σ} := (BaseChangeAndInduction.eventually_placeUnder (h := h') (sph_ev I {π})).mono fun w s => (hs w s).2
  have e := (Top.o3.X2' F k h' tr (.inr ‹_›) {π} {σ} uπ uA).1 wb
  have dec : ∀ w, und h' w ∈ fin.toFinset → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = w.asIdeal → Dec P ⊓ Gal k ≤ Gal N :=
    fun w m P hP o => hd P hP (by
      rw [← PolarisedDeformation.ke.under_place_point_of_le F k P hP h', show (PolarisedDeformation.pt k P hP).v = w from IsDedekindDomain.HeightOneSpectrum.ext o]
      exact m)
  have u : ∀ w, UnrS (isobaricSupport {σ} w) := fun w => by
    by_cases m : und h' w ∈ fin.toFinset
    · have ow := ExponentsOverExtension.over_placeBelow h' w
      have P := TotallyRealFunctoriality.x2.par_res S Top.o3.recT Top.o2.smF Top.o2.recS h' {π} {σ} uπ uA e ow
      have o := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
      have W : continuous_galois_character_reciprocity.SupportCharacterSum (ptV k w) (isobaricSupport {σ} w) = restrictConjCharacter (ptV k w).W _ (wI (ptV F (und h' w)) {π}) :=
        (rect.isobaricChar_eq_sum_isobaricSupport S I.glob Top.o2.recS (ptV k w) {σ}).symm.trans ((congrArg (chP _) P).trans (ParameterRestrictionInduction₂.paramChar_restrict_of_over o _))
      have key : ∀ g ∈ LocalInertiaGroup k (ptV k w).P, continuous_galois_character_reciprocity.SupportCharacterSum (ptV k w) (isobaricSupport {σ} w) g = wI (ptV F (und h' w)) {π} 1 := fun g hg => by
        rw [W, restrictConjCharacter_of_mem ((weil.le (ptV k w)).1 hg)]
        refine hM _ _ (o.memI.1 (o.leI hg)) (hN (some ⟨_, m⟩) ?_)
        simpa using nN.conj_mem g (dec w m _ (ptV k w).max (ptV k w).ov ⟨Ine_le_Dec _ hg.1, hg.2⟩) _⁻¹
      exact unramified_of_inertia_character_eq S (cus_supI_isobaric _ _) fun g hg => (key g hg).trans (key 1 (one_mem _)).symm
    · have s := (hs w (by simpa using m)).1 σ (Multiset.mem_singleton_self σ)
      simpa [isobaricSupport] using CMBaseChange.unramified_support_of_spherical I s
  obtain ⟨D, rfl, hD⟩ := dat_ex I S σ rσ uσ (Top.o2.tensorSymmetricClause_cmField k ⟨σ.1, σ.2, uσ⟩ (.inr ‹_›) (by show σ.rk ≤ 5; omega)) u
  refine .inl ⟨D, rfl, fun v hv => ?_⟩
  have m : und h' v ∈ fin.toFinset := fin.mem_toFinset.2 fun s => hD v hv (hs v s).1
  refine ⟨m, (BaseChangeAndInduction.Q.splitIn_iff _ v).2 fun P hP o g hg => ?_⟩
  rw [show Gal (L ⊔ k) = Gal L ⊓ Gal k from IntermediateField.fixingSubgroup_sup]
  exact ⟨gL (dec v m P hP o hg), hg.2⟩
theorem dualDatumExists_holds₂ : DualDatumExists := exists_dual_datum_of_inputs Top.inn
end CyclicBaseChange.E
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace BaseChangeModelTransport
open RamanujanSelberg RamanujanSelberg.RamificationInertiaTransport
open CharactersWithLocalConditions (Fld)

theorem conjugate_place_under_maximalRealSubfield {f : Fld} {F : Type} [NumberField f] [Field F] [NumberField F] [IsCMField f] [IsCMField F] (s : f ≃+* F)
    (pl : Pl F ≃ Pl f) (hpl : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi s : 𝓞 f →+* 𝓞 F)) (u : Pl F) :
    (pl.symm (AutomorphicTensorProduct.cv (pl u))).under (𝓞 (maximalRealSubfield F)) = u.under (𝓞 (maximalRealSubfield F)) := by
  apply HeightOneSpectrum.ext
  rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal]
  ext y
  show algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F) y ∈ (pl.symm (AutomorphicTensorProduct.cv (pl u))).asIdeal ↔
    algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F) y ∈ u.asIdeal
  set Y : 𝓞 F := algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F) y with hY
  set X := pl.symm (AutomorphicTensorProduct.cv (pl u)) with hX
  have h1 : (AutomorphicTensorProduct.cv (pl u)).asIdeal = X.asIdeal.comap (oi s : 𝓞 f →+* 𝓞 F) := by
    rw [← hpl X, hX, Equiv.apply_symm_apply]
  have hc : ((oi s) ((RingOfIntegers.mapRingHom (IsCMField.complexConj f).toRingEquiv.toRingHom) ((oi s).symm Y))) = Y := by
    apply RingOfIntegers.ext
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    apply φ.injective
    have hYc : (IsCMField.complexConj F) (Y : F) = Y := IsCMField.complexConj_apply_eq_self F (y : maximalRealSubfield F)
    have e1 := IsCMField.complexEmbedding_complexConj f (φ.comp (s : f →+* F)) (s.symm (Y : F))
    have e2 := IsCMField.complexEmbedding_complexConj F φ (Y : F)
    rw [hYc] at e2
    show φ (s ((IsCMField.complexConj f) (s.symm (Y : F)))) = φ (Y : F)
    have e3 : φ (s ((IsCMField.complexConj f) (s.symm (Y : F)))) = (starRingEnd ℂ) (φ (s (s.symm (Y : F)))) := e1
    rw [e3, RingEquiv.apply_symm_apply]
    exact e2.symm
  have h2 : Y ∈ X.asIdeal ↔ (oi s).symm Y ∈ (AutomorphicTensorProduct.cv (pl u)).asIdeal := by
    rw [h1]
    show Y ∈ X.asIdeal ↔ (oi s) ((oi s).symm Y) ∈ X.asIdeal
    rw [RingEquiv.apply_symm_apply]
  rw [h2, AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below, hpl u, Ideal.mem_comap]
  show (oi s) _ ∈ _ ↔ _
  rw [hc]

open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

theorem rank_map_eq_of_rank_preserving {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (T : UC k → UC K)
    (hT : ∀ ρ, (T ρ).1.1 = ρ.1.1) (S : IsobaricMultiset k) : rkS (tS T S) = rkS S := by
  simp only [rkS, tS, Multiset.map_map, Function.comp_def, hT]

theorem main (dn : DnF) (up : Up) (ups : IsobaricSumRealization) (hT : Tr) (m : SolubleTowers.ModelsInAlgClosure) (hP : SolubleTowers.PlaceDictionary₃) (h : E.BaseChangeGL2₂) : BaseChangeGL2FiniteExtension := by
  intro F K _ _ _ _ _ hF f hn
  obtain ⟨f₀, k₀, _, _, _, s, σ, hle, hi, hc, -, -, -, -⟩ := m F K
  obtain ⟨plF, hplF, fwF, -⟩ := SatakeCuspidalBaseChange.tr3 hT s
  obtain ⟨plK, hplK, -, bwK⟩ := SatakeCuspidalBaseChange.tr3 hT σ
  obtain ⟨π, n1, hs, hI, -, -⟩ := dn F f
  obtain ⟨π₀, e1, dπ⟩ := fwF π
  have tr0 : TotallyRealFunctoriality.IsTotallyRealOrCM₂ f₀ := hF.imp (fun t => by have := t; exact .ofRingEquiv s.symm) (fun t => by have := t; exact GT.Tr.cm_of s)
  obtain ⟨A, uA, rA, sA, iA⟩ := h f₀ k₀ hle (TotallyRealFunctoriality.ofUnitaryCusp π₀) tr0 (e1.trans (n1.trans hn)) π₀.2.2
  obtain ⟨Pu, Pi, -, -, -⟩ := hP f₀ k₀ hle hi
  obtain ⟨-, -, -, -, PS⟩ := hP k₀ k₀ le_rfl fun x => rfl
  obtain ⟨S₀, rS, hU, hS⟩ := PS A
  obtain ⟨uS, iS⟩ := hU uA
  choose T hTr hTK using bwK
  obtain ⟨S', r', u', sS, iS'⟩ := ups up K (tS T S₀)
  refine ⟨S', r'.trans ((rank_map_eq_of_rank_preserving T hTr S₀).trans (rS.trans rA)), u' (isUnitaryIsobaric_transport T uS), fun w a ha hx => ?_, fun τ l hl => ?_⟩
  · obtain ⟨p, ea⟩ := hs _ _ ha
    have hw := Pu (plK w)
    have hu : AutomorphicTensorProduct.und hle (plK w) = plF (w.under (𝓞 F)) := hw.1.trans (under_placeTransport s σ hc plF plK hplF hplK w)
    have hG : E.IsUnramifiedAtConjugates (TotallyRealFunctoriality.ofUnitaryCusp π₀) (AutomorphicTensorProduct.und hle (plK w)) := by
      rw [hu]
      refine ⟨?_, fun {_} => ?_⟩
      · intro ρ hρ
        rw [Multiset.mem_singleton] at hρ
        subst hρ
        exact (dπ.hsph _).2 p
      · have cF : IsCMField F := by
          rcases hF with t | t
          · have t0 : IsTotallyReal f₀ := .ofRingEquiv s.symm
            exact absurd (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace f₀)))
              (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
          · exact t
        obtain ⟨b, hb⟩ := hx (plF.symm (AutomorphicTensorProduct.cv (plF (w.under (𝓞 F))))) (conjugate_place_under_maximalRealSubfield s plF hplF _)
        have := (dπ.hsph _).2 (hs _ _ hb).1
        rw [Equiv.apply_symm_apply] at this
        intro ρ hρ
        rw [Multiset.mem_singleton] at hρ
        subst hρ
        exact this
    obtain ⟨g1, g2⟩ := sA _ hG
    have h3 := hasIsobaricSatake_transport σ plK hplK T hTK (hS _ g1)
    have e : AutomorphicTensorProduct.satI A (plK w) = a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
      have hf : AutomorphicTensorProduct.fd hle (plK w) = w.asIdeal.inertiaDeg (𝓞 F) := by
        rw [hw.2, hplK]; exact f_eq s σ hc w
      have e2 : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π₀} (plF (w.under (𝓞 F))) = sat π₀ (plF (w.under (𝓞 F))) := by
        simp [AutomorphicTensorProduct.satI]; rfl
      rw [g2, hu, hf, e2, dπ.hsat _ p, ea]
    rw [e] at h3
    exact sS _ _ h3
  · have e := iS' τ
    rw [isobaricInfChar_transport σ plK T hTK, iS, iA, Pi, comp_alg s σ hc] at e
    have e3 : BaseChangeAndInduction.isobaricInfinitesimalCharacter {TotallyRealFunctoriality.ofUnitaryCusp π₀} ((τ.comp (algebraMap F K)).comp (s : f₀ →+* F)) =
        inf π₀ ((τ.comp (algebraMap F K)).comp (s : f₀ →+* F)) := by
      simp [BaseChangeAndInduction.isobaricInfinitesimalCharacter]; rfl
    rw [e3, dπ.hinf, hI _ _ hl] at e
    exact e
end BaseChangeModelTransport
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem baseChange2_of (h : CyclicBaseChange.E.BaseChangeGL2₂) : CyclicBaseChange.BaseChangeGL2FiniteExtension :=
  BaseChangeModelTransport.main RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.upS' RamanujanSelberg.tr (SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF) (SolubleTowers.plD SolubleTowers.M.I) h
end CyclicBaseChange
end
section
open NumberField
namespace CyclicBaseChange.E
theorem patch (t : TowerTranslation) : TotallyComplexPatching₂ :=
  TowerPatching.patch_of SolubleTowers.M.I (SolubleTowers.wXb SolubleTowers.M.I) SolubleTowers.M.nonUnitaryLifts_holds CyclicBaseChange.C.arthurClozel_totallyComplex
    (CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upC SolubleTowers.M.I SolubleTowers.M.infO (CyclicBaseChange.C.converseCyclicSteps_totallyComplex CyclicBaseChange.C.centralCharacter_aux_statement) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF) SolubleTowers.cmp SolubleTowers.twF t
end CyclicBaseChange.E
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
section q
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem restriction_tensor (X : Multiset (SymmetricPowerDeduction.RI × ℝ)) (e : Bool) :
    restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) X {(.inl (e, 0), 0)}) = restrictRealParameterToComplex X := by
  unfold SymmetricPowerDeduction.Loc.tenP restrictRealParameterToComplex
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨⟨b, t⟩ | ⟨b, t⟩, x⟩ <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
theorem re_q (χ : Hecke K) (q : ∀ a, χ.χ a ^ 2 = 1) (w) :
    ∃ e : Bool, ∀ y : ℝˣ, (χ.χ (adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      chR e.toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y := by
  have sq : ∀ y, χ.re w y ^ 2 = 1 := fun y => q _
  have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → χ.re w y = 1 := fun y hy => by
    let z : ℝˣ := Units.mk0 (Real.sqrt y) (Real.sqrt_pos.2 hy).ne'
    have e : y = z ^ 2 := Units.ext (by simp [z, Real.sq_sqrt hy.le])
    rw [e, map_pow]; exact sq z
  have m1 : ((χ.re w (-1) : ℂˣ) : ℂ) = 1 ∨ ((χ.re w (-1) : ℂˣ) : ℂ) = -1 :=
    mul_self_eq_one_iff.1 (by have := congrArg Units.val (sq (-1)); simpa [pow_two] using this)
  refine ⟨decide (((χ.re w (-1) : ℂˣ) : ℂ) = -1), fun y => ?_⟩
  rw [hecke_det_realInclusion]
  have z0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  rw [z0]
  rcases lt_or_gt_of_ne y.ne_zero with hy | hy
  · have e : χ.re w y = χ.re w (-1) * χ.re w (-y) := by rw [← map_mul]; simp
    have p := pos (-y) (by simpa using hy)
    rw [e, p, mul_one]
    have sg : SignType.sign (y : ℝ) = -1 := sign_neg hy
    simp only [chR, Complex.cpow_zero, mul_one, sg]
    have n1 : ¬ ((1 : ℂ) = -1) := by norm_num
    rcases m1 with c | c
    · rw [c]; simp [n1]
    · rw [c]; simp
  · rw [pos y hy]
    simp [chR, sign_pos hy]
theorem inf_q (π : Cusp K (Fin n)) (χ : Hecke K) (q : ∀ a, χ.χ a ^ 2 = 1) (φ : K →+* ℂ) : (π.tw χ).inf φ = π.inf φ := by
  have hC : ∀ w, (π.tw χ).parC w = π.parC w := fun w => by
    have c1 : ∀ y : ℂˣ, χ.co w y = 1 := fun y => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := 2) two_pos
      have z0 : z ≠ 0 := fun c => y.ne_zero (by rw [← hz, c]; simp)
      have e : y = (Units.mk0 z z0) ^ 2 := Units.ext (by simp [hz])
      rw [e, map_pow]; exact q _
    rw [((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.2.1 χ 0 0 fun y => by
      rw [hecke_det_complexInclusion, c1]; simp [chC]]
    simp
  have hR : ∀ w, restrictRealParameterToComplex ((π.tw χ).parR w) = restrictRealParameterToComplex (π.parR w) := fun w => by
    obtain ⟨e, he⟩ := re_q χ q w
    rw [((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).2.2.2.1 χ e 0 0 he]
    exact restriction_tensor _ e
  unfold Cusp.inf
  split_ifs
  · rw [hR]
  · rw [hC]
  · rw [hC]
end q
theorem card_over {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (τ : k →+* ℂ) :
    (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (incl h) = τ).card = k.relfinrank K := by
  letI : Algebra k K := (incl h).toAlgebra
  letI : Algebra k ℂ := τ.toAlgebra
  haveI : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  rw [(CharactersWithLocalConditions.relfinrank_eq h).1, ← BaseChangeAndInduction.Q.finrank_eq h]
  rw [← AlgHom.card k K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }
variable {k K : Fld} [NumberField k] [NumberField K]
theorem exists_isWeakInduction_infinityType_eq_sum [IsTotallyComplex K] (h : k ≤ K) (AI : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction h) (B : Isob K) (uB : AutomorphicTensorProduct.Unit B) :
    ∃ X : Isob k, AutomorphicTensorProduct.Unit X ∧ IsWeakAutomorphicInduction h B X ∧ ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' with φ'.comp (incl h) = φ, isobaricInfinitesimalCharacter B φ' := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, BaseChangeAndInduction.TwistActionPoleCount.unit_zero', BaseChangeAndInduction.TwistActionPoleCount.isWeakInduction_zero h, fun φ => by simp [isobaricInfinitesimalCharacter]⟩
  | cons b B ih =>
    obtain ⟨A2, u2, w2, i2⟩ := ih (BaseChangeAndInduction.TwistActionPoleCount.unit_le uB (Multiset.le_cons_self B b))
    have ub : b.f.Unitary := uB b (Multiset.mem_cons_self b B)
    obtain ⟨A1, u1, w1, x1⟩ := AI b ub
    obtain ⟨c, hG⟩ := TotallyRealFunctoriality.g1g SolubleTowers.M.I k K h b A1 ub u1 w1 x1
    have i1 := CyclicBaseChange.C.InductionArchimedeanParameters.infChar_automorphicInduction SolubleTowers.M.hx ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms hG
    refine ⟨A1 + A2, BaseChangeAndInduction.TwistActionPoleCount.unit_add u1 u2, ?_, fun φ => ?_⟩
    · have := ((BaseChangeAndInduction.Main.wOps k K h A1 A2 {b} B).1 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have a : ∀ (C D : Isob k) ψ, isobaricInfinitesimalCharacter (C + D) ψ = isobaricInfinitesimalCharacter C ψ + isobaricInfinitesimalCharacter D ψ := fun C D ψ => Multiset.add_bind _ _ _
      have a' : ∀ ψ, isobaricInfinitesimalCharacter (b ::ₘ B) ψ = isobaricInfinitesimalCharacter {b} ψ + isobaricInfinitesimalCharacter B ψ := fun ψ => by
        rw [← Multiset.singleton_add]; exact Multiset.add_bind _ _ _
      rw [a, i1, i2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun φ' _ => (a' φ').symm
theorem core2 {L L₁ : Fld} [NumberField L] [NumberField L₁] {τ₀ τ} {η : Hecke L} (D : CycExt L L₁ 2 τ₀ τ η) {T : Isob L₁}
    {A : Isob L} {t₀ : Multiset ℂ} (nz : ∀ a ∈ t₀, a ≠ 0)
    (pA : ∀ v, UnrIn D.le v → (∀ w, und D.le w = v → SphI T w) → SphI A v ∧ eulerPolynomial₂ (satI A v) = CMBaseChange.inducedEulerFactor D.le T v)
    {v : AutomorphicTensorProduct.Pl L} (hu : η.Unr v) (tx : ∀ x ∈ ov D.le v, SphI T x ∧ satI T x = t₀.map (· ^ fd D.le x)) :
    SphI A v ∧ satI A v = TotallyRealFunctoriality.doubledMultiset (lch η v (SymplecticTransfer.unif v) : ℂ) t₀ := by
  obtain ⟨sA, eA⟩ := pA v ((TotallyRealFunctoriality.V4.unr_iff D v).1 hu) (fun w e => (tx w (BaseChangeAndInduction.mem_placesOver₆.2 e)).1)
  refine ⟨sA, BaseChangeAndInduction.eq_of_eulerPoly_eq (SolubleTowers.Tc.satake_isobaric_ne_zero SolubleTowers.M.I sA) (SolubleTowers.Tc.ne_zero_of_mem_dM _ (Units.ne_zero _) nz) ?_⟩
  rw [eA, CMBaseChange.inducedEulerFactor, ← TotallyRealFunctoriality.step D hu]
  exact Finset.prod_congr rfl fun x hx => by rw [(tx x hx).2]
end CyclicBaseChange.E.GL2BaseChangeComposition
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F L : Fld} [NumberField F] [NumberField L]
def tv (h : F ≤ L) (π : CF F) (w : AutomorphicTensorProduct.Pl L) : Multiset ℂ := (satI {π} (und h w)).map (· ^ fd h w)
def DoubledSumLocalBehaviour (h : F ≤ L) (π : CF F) (B : Finset (AutomorphicTensorProduct.Pl L)) (X : Isob L) : Prop := AutomorphicTensorProduct.Unit X ∧ rank X = 4 ∧
  (∀ w ∈ B, IsUnramifiedAtConjugates π (und h w) → SphI X w ∧ satI X w = tv h π w + tv h π w) ∧
  ∀ φ, isobaricInfinitesimalCharacter X φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl h)) + isobaricInfinitesimalCharacter {π} (φ.comp (incl h))
theorem isUnramifiedAtConjugates_eventually (π : CF F) : ∀ᶠ v in cofinite, IsUnramifiedAtConjugates π v := by
  by_cases c : Nonempty (IsCMField F)
  · obtain ⟨_⟩ := c
    have a := AutomorphicTensorProduct.sph_ev SolubleTowers.M.I ({π} : Isob F)
    have b : ∀ᶠ v in cofinite, SphI {π} (AutomorphicTensorProduct.cv v) := (TotallyRealFunctoriality.complexConjPlace_injective.tendsto_cofinite).eventually a
    exact (a.and b).mono fun v e => ⟨e.1, by intro _; exact e.2⟩
  · exact (AutomorphicTensorProduct.sph_ev SolubleTowers.M.I ({π} : Isob F)).mono fun v e => ⟨e, by intro i; exact absurd ⟨i⟩ c⟩
theorem key (b : BaseChangeTotallyComplex) {π : CF F} (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) (rk : π.rk = 2) (un : π.f.Unitary) (h : F ≤ L) (B : Finset (AutomorphicTensorProduct.Pl L)) :
    ∃ χ X, TotallyRealFunctoriality.Dbl (tv h π) χ X ∧ DoubledSumLocalBehaviour h π B X ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hK⟩ := SolubleTowers.M.qe L (B.image (und (rationals_le L)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK L le_rfl
  obtain ⟨_, -, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 L E
  rcases SolubleTowers.cmp Q0 E 2 s σ χ C Nat.prime_two L (L ⊔ E) (rationals_le L) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  have totC : IsTotallyComplex (L ⊔ E : Fld) := SolubleTowers.CyclicPatching.isTotallyComplex_of_le₃ le_sup_right inferInstance
  have hF₁ : F ≤ L ⊔ E := h.trans D.le
  obtain ⟨A₁, uA, rA, eA, iA⟩ := b F (L ⊔ E) hF₁ π tr rk un totC
  have AI := CyclicBaseChange.C.allAutomorphicInduction_of_cyclic CyclicBaseChange.C.centralCharacter_aux_statement L (L ⊔ E) 2 τ₀ τ _ D Nat.prime_two (.inr ⟨rfl, totC⟩)
  obtain ⟨X, uX, wX, iX⟩ := exists_isWeakInduction_infinityType_eq_sum D.le AI A₁ uA
  have pX := fun v => SolubleTowers.wXa SolubleTowers.M.I L (L ⊔ E) D.le A₁ X v uA uX wX
  have rX : rank X = 4 := by
    rw [((BaseChangeAndInduction.Main.wOps L (L ⊔ E) D.le X X A₁ A₁).1 wX).2.1, rA, AutomorphicTensorProduct.relfinrank_cyc D Nat.prime_two]
  have tvB : ∀ v ∈ B, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ) v = 1 := fun v hv => by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hR _ (Finset.mem_image_of_mem _ hv)]; rfl
  have cor : ∀ v, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ).Unr v → IsUnramifiedAtConjugates π (und h v) → SphI X v ∧
      satI X v = TotallyRealFunctoriality.doubledMultiset (lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ) v (SymplecticTransfer.unif v) : ℂ) (tv h π v) := fun v hu g => by
    refine core2 D (fun a m => ?_) pX hu fun x hx => ?_
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact pow_ne_zero _ (SolubleTowers.Tc.satake_isobaric_ne_zero SolubleTowers.M.I g.1 c hc)
    · have e := BaseChangeAndInduction.mem_placesOver₆.1 hx
      have e1 : und hF₁ x = und h v := by rw [← e]; exact BaseChangeAndInduction.placeUnder_trans₂ h D.le x
      have e2 : fd hF₁ x = fd h v * fd D.le x := by rw [← e]; exact BaseChangeAndInduction.fd_trans h D.le x
      obtain ⟨a, c⟩ := eA x (e1 ▸ g)
      refine ⟨a, c.trans ?_⟩
      rw [e1, e2, tv, Multiset.map_map]
      exact Multiset.map_congr rfl fun y _ => pow_mul _ _ _
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ, X, ⟨TotallyRealFunctoriality.V4.eta_sq D, ?_⟩, ⟨uX, rX, fun w hw g => ?_, fun φ => ?_⟩, tvB, p,
    fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩
  · filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ), SolubleTowers.Tc.eventually_placeBelow₂ h (isUnramifiedAtConjugates_eventually π)] with v u g
    exact (cor v u g).2
  · have e := tvB w hw
    obtain ⟨a, c⟩ := cor w (SolubleTowers.Tc.unramified_of_lch_eq_one e) g
    refine ⟨a, c.trans ?_⟩
    rw [e]; simp [TotallyRealFunctoriality.doubledMultiset]
  · rw [iX]
    have e : ∀ φ' ∈ Finset.univ.filter (fun φ' : (L ⊔ E : Fld) →+* ℂ => φ'.comp (incl D.le) = φ),
        isobaricInfinitesimalCharacter A₁ φ' = isobaricInfinitesimalCharacter {π} (φ.comp (incl h)) := fun φ' m => by
      rw [iA, ← (Finset.mem_filter.1 m).2]; rfl
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_over, AutomorphicTensorProduct.relfinrank_cyc D Nat.prime_two, two_nsmul]
theorem half_cancel' {s t : Multiset ℂ} (e : s + s = t + t) : s = t := SolubleTowers.Tc.half_cancel e
theorem rank_tw (χ : Hecke L) (U : Isob L) : rank (twI χ U) = rank U := by
  simp [rank, twI, Multiset.map_map]
theorem baseChangeGL2_of_totallyComplex (b : BaseChangeTotallyComplex) : BaseChangeGL2₂ := by
  intro F L _ _ h π tr rk un
  obtain ⟨U, hU⟩ := TotallyRealFunctoriality.half BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds SolubleTowers.M.I) L (tv h π) (DoubledSumLocalBehaviour h π)
    (fun B B' X s H => ⟨H.1, H.2.1, fun w m g => H.2.2.1 w (s m) g, H.2.2.2⟩) (key b tr rk un h)
  obtain ⟨χ₀, -, d₀, p₀⟩ := hU ∅
  have uU : AutomorphicTensorProduct.Unit U := fun π m => p₀.1 π (Multiset.mem_add.2 (.inl m))
  have rU : rank U = 2 := by
    have := p₀.2.1
    simp only [rank, Multiset.map_add, Multiset.sum_add] at this
    have e := rank_tw χ₀ U
    simp only [rank] at e ⊢
    omega
  refine ⟨U, uU, rU, fun w g => ?_, fun φ => ?_⟩
  · obtain ⟨χ, tv', -, pU⟩ := hU {w}
    obtain ⟨s, e⟩ := pU.2.2.1 w (Finset.mem_singleton_self w) g
    have sU := (SolubleTowers.Tc.sph_add.1 s).1
    have sT := (SolubleTowers.Tc.sph_add.1 s).2
    have t : satI (twI χ U) w = satI U w := by
      have := SolubleTowers.Tc.satake_isobaric_map (fun π => cf (π.f.tw χ) π.2) (· * (χ.loc w (SymplecticTransfer.unif w) : ℂ)) U w fun π m =>
        BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob π.f π.2 χ (sU π m) (sT _ (Multiset.mem_map_of_mem _ m))
      refine this.trans ?_
      have e1 : χ.loc w = 1 := tv' w (Finset.mem_singleton_self w)
      rw [e1]; simp
    rw [TotallyRealFunctoriality.satakeOfIsobaric_add, t] at e
    exact ⟨sU, SolubleTowers.Tc.half_cancel e⟩
  · have e := p₀.2.2.2 φ
    have t : isobaricInfinitesimalCharacter (twI χ₀ U) φ = isobaricInfinitesimalCharacter U φ := by
      simp only [isobaricInfinitesimalCharacter, twI, Multiset.bind_map]
      exact Multiset.bind_congr fun a _ => inf_q a.f χ₀ d₀.1 φ
    have a : isobaricInfinitesimalCharacter (U + twI χ₀ U) φ = isobaricInfinitesimalCharacter U φ + isobaricInfinitesimalCharacter (twI χ₀ U) φ := Multiset.add_bind _ _ _
    rw [a, t] at e
    exact SolubleTowers.Tc.half_cancel e
end CyclicBaseChange.E.GL2BaseChangeComposition
end
end
section
namespace CyclicBaseChange.E
theorem chr : CharacterBaseChange₂ := GL2BaseChangeComposition.characterBaseChange_holds
theorem fam (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy f t d c
theorem bcc (p : TotallyComplexPatching₂) (f : BaseChangeFamilyExists) : BaseChangeTotallyComplex := GL2BaseChangeComposition.baseChange_totallyComplex_of_patching p f
theorem baseChangeInput (b : BaseChangeTotallyComplex) : BaseChangeGL2₂ := GL2BaseChangeComposition.baseChangeGL2_of_totallyComplex b
end CyclicBaseChange.E
end
section
namespace CyclicBaseChange
open E
theorem baseChange2_core (c : BaseChangeToSplittingField) : BaseChangeGL2FiniteExtension := baseChange2_of (baseChangeInput (bcc (patch towerTranslation_proof) (fam fld towerTranslation_proof dat c)))
end CyclicBaseChange
end

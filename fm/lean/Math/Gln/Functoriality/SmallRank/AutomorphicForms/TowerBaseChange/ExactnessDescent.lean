import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.CyclicStepSupports
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildSupportCharacters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
section split
variable {x y : Pt} {c : y.K ≃+* x.K}
theorem one_pow' (j : ℕ) : (1 : Chr x) ^ j = 1 := by ext u; simp
theorem lb_split (h : IsNormPreservingLocalIso c) : SupportLiftData (fun a => ({pull c.toRingHom a} : Multiset (Cl y))) (cU c) 1 1 where
  cuspCondition₂ a ha b m := by rw [Multiset.mem_singleton.1 m]; exact cuspidal_pull_class h ha
  btw a χ ha hχ := by rw [Multiset.map_singleton, tw_pull]
  innerEqCardTwists a b ha hb := by
    rw [scalarProduct_singleton_left, Multiset.count_singleton, Finset.card_filter, Finset.sum_range_one, one_pow', tw_one]
    by_cases e : a = b
    · simp [e]
    · rw [if_neg e, if_neg fun e' => e (pull_inj c e')]
  bunit a ha hu b m u := by
    rw [Multiset.mem_singleton.1 m, cc_pull h ha.pos]; exact hu _
  lift_thetaConj a ha := by rw [Multiset.map_singleton, pull_classDual]
  lift_trivialChar := by rw [pull_character_class]; rfl
  comparison_identity z := nu_pull h z
  cmul χ χ' := rfl
  ccont χ hχ := hχ.comp (Units.continuous_map (f := c.toRingHom.toMonoidHom) h.cont)
  ξc := continuous_one
end split
section step
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSupport_eq_bind_of_nonsplit (I : In) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsUnramifiedCMField k)
    (hk' : IsUnramifiedCMField k') {v : Pl k} {w : Pl k'} (hw : und C.le w = v) (hov : ov C.le v = {w}) :
    ∃ B : Cl (ptV k v) → Multiset (Cl (ptV k' w)), SupportLiftData B (cN C.le w) (lch η v) d ∧
      ∀ (A : Isob k) (A' : Isob k'), Unit A → Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B := by
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := I.locBC2 k k' d s σ η C hd hk hk' v w hov
  exact ⟨B, ⟨fun a ha => (b2 a ha).1, fun a χ ha hχ => (b2 a ha).2.2 χ hχ, b3, fun a ha => (b5 a ha).1,
    fun a ha => (b5 a ha).2.1, by rw [b4 1 continuous_one]; rfl, AutomorphicTensorProduct.nu_comp_norm C.le v w hw, fun χ χ' => rfl,
    fun χ hχ => BaseChangeAndInduction.continuous_compNorm hw hχ, Hecke.loc_cont η v⟩, b1⟩
def ExO {K : Fld} [NumberField K] (τ τ' ς : CF K) (v : Pl K) : Prop := ∀ χ : Chr (ptV K v), Continuous χ → ∀ s,
  localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass ς.f v)) (ch 1) s = localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass τ.f v)) (localComponentClass τ'.f v) s
theorem unit_single {K : Fld} [NumberField K] {π : CF K} (u : π.f.Unitary) : Unit {π} := by simpa [Unit] using u
theorem desc_place [Fact CharCusp] (I : In) (F : Fl) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η)
    (hd : d.Prime) (hk : IsUnramifiedCMField k) (hk' : IsUnramifiedCMField k') (τ τ' ς : CF k) (τ₁ τ₁' ς₁ : CF k') (uτ : τ.f.Unitary)
    (uτ' : τ'.f.Unitary) (uς : ς.f.Unitary) (uτ₁ : τ₁.f.Unitary) (uτ₁' : τ₁'.f.Unitary) (uς₁ : ς₁.f.Unitary)
    (bτ : WBC C.le {τ} {τ₁}) (bτ' : WBC C.le {τ'} {τ₁'}) (bς : WBC C.le {ς} {ς₁}) (hW : IsWeakTensorProduct₂ {τ} {τ'} {ς})
    (v : Pl k) (up : ∀ w, und C.le w = v → ExO τ₁ τ₁' ς₁ w) : ExO τ τ' ς v := by
  intro χ hχ z
  obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq C.le v
  obtain ⟨G, pς, kς⟩ := gl I ς v
  obtain ⟨-, pτ, kτ⟩ := gl I τ v
  obtain ⟨-, pτ', kτ'⟩ := gl I τ' v
  obtain ⟨G', pς₁, kς₁⟩ := gl I ς₁ w
  obtain ⟨-, pτ₁, kτ₁⟩ := gl I τ₁ w
  obtain ⟨-, pτ₁', kτ₁'⟩ := gl I τ₁' w
  have hG := AutomorphicTensorProduct.segment_global_statement_of_inputs I
  have ineq : ∀ χ : Chr (ptV k v), Continuous χ → ∀ s,
      localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass ς.f v)) (ch 1) s ≤ localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass τ.f v)) (localComponentClass τ'.f v) s :=
    fun χ hχ s => pole_order_le_of_tensor_ae I hG τ τ' ς uτ uτ' uς hW v χ hχ s
  by_cases hv : SplitIn C.le v
  · obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn F.places C hd hw hv
    have tp := AutomorphicTensorProduct.TP_of_split_place F.places C hd hw hv he
    have L := lb_split tp.symm
    have sup : ∀ (π : CF k) (π₁ : CF k'), π.f.Unitary → π₁.f.Unitary → WBC C.le {π} {π₁} →
        supp (localComponentClass π₁.f w) = (supp (localComponentClass π.f v)).bind fun a => {pull e.symm.toRingHom a} := fun π π₁ u u₁ b => by
      have := ((I.locS k k' d s σ η C hd hk hk' {π} {π₁} (unit_single u) (unit_single u₁)).2 b).1 v w e he
      rw [isobaric_support_singleton, isobaric_support_singleton] at this; rw [this, Multiset.bind_singleton]
    exact L.desc one_pos G G' pς pτ pτ' kς kτ kτ' pς₁ pτ₁ pτ₁' kς₁ kτ₁ kτ₁' (hG k ς v uς) (hG k τ v uτ) (hG k τ' v uτ')
      (sup ς ς₁ uς uς₁ bς) (sup τ τ₁ uτ uτ₁ bτ) (sup τ' τ₁' uτ' uτ₁' bτ') ineq
      (fun χ hχ s => up w hw _ (L.ccont χ hχ) s) hχ z
  · obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton F.places C hd v).1 hv
    have hov : ov C.le v = {w} := by
      have : w ∈ ov C.le v := AutomorphicTensorProduct.mem_placesOver₅.2 hw
      rw [hw'] at this ⊢; rw [Finset.mem_singleton.1 this]
    obtain ⟨B, L, sB⟩ := isobaricSupport_eq_bind_of_nonsplit I C hd hk hk' hw hov
    have sup : ∀ (π : CF k) (π₁ : CF k'), π.f.Unitary → π₁.f.Unitary → WBC C.le {π} {π₁} →
        supp (localComponentClass π₁.f w) = (supp (localComponentClass π.f v)).bind B := fun π π₁ u u₁ b => by
      have := sB {π} {π₁} (unit_single u) (unit_single u₁) b
      rwa [isobaric_support_singleton, isobaric_support_singleton] at this
    exact L.desc hd.pos G G' pς pτ pτ' kς kτ kτ' pς₁ pτ₁ pτ₁' kς₁ kτ₁ kτ₁' (hG k ς v uς) (hG k τ v uτ) (hG k τ' v uτ')
      (sup ς ς₁ uς uς₁ bς) (sup τ τ₁ uτ uτ₁ bτ) (sup τ' τ₁' uτ' uτ₁' bτ') ineq
      (fun χ hχ s => up w hw _ (L.ccont χ hχ) s) hχ z
end step
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem card_le_innerProduct_self (A : Isob k) : A.card ≤ ipI A A := by
  have e : (A.map fun _ => (1 : ℕ)).sum = A.card := by simp
  rw [← e, ipI]
  exact Multiset.sum_map_le_sum_map _ _ fun a m => Multiset.count_pos.2 m
theorem innerProduct_mono_right (A : Isob k) {B B' : Isob k} (l : B ≤ B') : ipI A B ≤ ipI A B' :=
  Multiset.sum_map_le_sum_map _ _ fun a _ => Multiset.count_le_of_le a l
theorem le_twistOrbit (hd : d.Prime) (A : Isob k) : A ≤ twistOrbitSum η d A := by
  have e : twI (η.pow ((0 : ℕ) : ℤ)) A = A := by
    simp only [twI]
    conv_rhs => rw [← Multiset.map_id A]
    exact Multiset.map_congr rfl fun π _ => by simp only [BaseChangeAndInduction.TwistActionPoleCount.tw_pow_zero]; rfl
  have l := Finset.single_le_sum (f := fun j : ℕ => twI (η.pow (j : ℤ)) A) (fun _ _ => zero_le)
    (Finset.mem_range.2 hd.pos)
  simp only [e] at l
  exact l
theorem eq_singleton_of_isWeakBaseChange (I : In) (C : CycExt k k' d s σ η) (hd : d.Prime) {A : Isob k} {b : CF k'} (uA : Unit A)
    (ub : b.f.Unitary) (hb : WBC C.le A {b}) (hA : A ≠ 0) : ∃ a, A = {a} := by
  have p := ((I.p1 k k' d s σ η C hd A A {b} {b} uA uA (unit_single ub) (unit_single ub)).1 hb).2.2.1 hb
  have h1 : ipI ({b} : Isob k') {b} = 1 := by simp [ipI]
  have c : A.card ≤ 1 := by
    rw [← h1, p]; exact (card_le_innerProduct_self A).trans (innerProduct_mono_right A (le_twistOrbit hd A))
  have c0 : A.card ≠ 0 := fun z => hA (Multiset.card_eq_zero.1 z)
  exact Multiset.card_eq_one.1 (by omega)
end
theorem rank_single {k : Fld} [NumberField k] (π : CF k) : rank ({π} : Isob k) = π.rk := by simp [rank]
theorem tower_desc [Fact CharCusp] (I : In) (F : Fl) {Bs : Set (Ideal Zb)} {k K : Fld} (t : Tower Bs k K) :
    ∀ [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (hk : IsUnramifiedCMField k) (h : k ≤ K) (τ τ' ς : CF k)
      (τK τK' ςK : CF K), τ.f.Unitary → τ'.f.Unitary → ς.f.Unitary → τK.f.Unitary → τK'.f.Unitary → ςK.f.Unitary →
      IsWeakTensorProduct₂ {τ} {τ'} {ς} → WBC h {τ} {τK} → WBC h {τ'} {τK'} → WBC h {ς} {ςK} →
      ∀ v, (∀ w, und h w = v → ExO τK τK' ςK w) → ExO τ τ' ς v := by
  induction t with
  | refl =>
    intro _ _ _ _ hk h τ τ' ς τK τK' ςK uτ uτ' uς uτK uτK' uςK hW bτ bτ' bς v up
    have key : ∀ {π π' : CF _}, π.f.Unitary → π'.f.Unitary → WBC h {π} {π'} → π' = π := fun {π π'} u u' e => by
      have := I.smo _ {π'} {π} (unit_single u') (unit_single u) (by
        filter_upwards [e] with w₁ e₁
        rw [e₁, AutomorphicTensorProduct.inertiaDegree_refl h w₁, show und h w₁ = w₁ from AutomorphicTensorProduct.placeUnder_refl₃ w₁]; simp)
      exact Multiset.singleton_inj.1 this
    obtain rfl := key uτ uτK bτ
    obtain rfl := key uτ' uτK' bτ'
    obtain rfl := key uς uςK bς
    exact up v (AutomorphicTensorProduct.placeUnder_refl₃ v)
  | @step k₁ k₂ i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    intro _ _ _ _ hk h τ τ' ς τK τK' ςK uτ uτ' uς uτK uτK' uςK hW bτ bτ' bς v up
    have h₁ : _ ≤ k₁ := AutomorphicTensorProduct.tower_le t
    have hk₁ := AutomorphicTensorProduct.isUnramifiedCMField_of_tower t hk
    have lift : ∀ (π : CF _) (πK : CF k₂), π.f.Unitary → πK.f.Unitary → WBC h {π} {πK} →
        ∃ π₁ : CF k₁, π₁.f.Unitary ∧ WBC h₁ {π} {π₁} ∧ WBC C.le {π₁} {πK} := by
      intro π πK u uK b
      obtain ⟨A₁, uA₁, bA⟩ := (AutomorphicTensorProduct.bct I F).1 _ hk _ k₁ h₁ {π} t (unit_single u)
      have lA : WBC C.le A₁ {πK} := by
        obtain ⟨X₃, u₃, b₃, -⟩ := I.bc k₁ k₂ d s σ η C hd hk₁ hu A₁ uA₁
        have := ((I.wops _ k₁ h₁ {π} {π} A₁ A₁).2 bA).2.2.2.2.2 k₂ C.le X₃ b₃
        rw [I.smo k₂ {πK} X₃ (unit_single uK) u₃ (by filter_upwards [b, this] with w₁ e e'; rw [e, e'])]
        exact b₃
      have ne : A₁ ≠ 0 := fun z => by
        have r := ((I.wops _ k₁ h₁ {π} {π} A₁ A₁).2 bA).2.1
        rw [z, rank_single] at r
        simp [rank] at r; exact absurd r π.2.ne
      obtain ⟨a, rfl⟩ := eq_singleton_of_isWeakBaseChange I C hd uA₁ uK lA ne
      exact ⟨a, uA₁ a (Multiset.mem_singleton_self a), bA, lA⟩
    obtain ⟨τ₁, u1, b1, c1⟩ := lift τ τK uτ uτK bτ
    obtain ⟨τ₁', u1', b1', c1'⟩ := lift τ' τK' uτ' uτK' bτ'
    obtain ⟨ς₁, u1s, b1s, c1s⟩ := lift ς ςK uς uςK bς
    have hW₁ := AutomorphicTensorProduct.isWeakTensorProduct_of_isWeakBaseChange hW b1 b1' b1s
    refine ih hk h₁ τ τ' ς τ₁ τ₁' ς₁ uτ uτ' uς u1 u1' u1s hW b1 b1' b1s v fun v₁ hv₁ => ?_
    exact desc_place I F C hd hk₁ hu τ₁ τ₁' ς₁ τK τK' ςK u1 u1' u1s uτK uτK' uςK c1 c1' c1s hW₁ v₁ fun w hw =>
      up w ((AutomorphicTensorProduct.placeUnder_trans h₁ C.le w).trans (by rw [hw, hv₁]))
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem g2 (I : In) (F : Fl) : G2 := by
  intro k _ _ S τ τ' σ hU uτ uτ' hT v hv
  obtain ⟨uσ, hW, -, k', _, h, τ₁, τ₁', σ₁, t, cτ, cτ', cσ, par⟩ := hT
  haveI : IsCMField k' := AutomorphicTensorProduct.isCMField_of_tower t
  have up : ∀ w, und h w = v → TowerSupportLifts.ExO (cf τ₁ τ.2) (cf τ₁' τ'.2) (cf σ₁ σ.2) w := fun w hw χ hχ s =>
    TowerSupportLifts.top_all I (AutomorphicTensorProduct.segment_global_statement_of_inputs I) (cf τ₁ τ.2) (cf τ₁' τ'.2) (cf σ₁ σ.2) cτ.1 cτ'.1 cσ.1
      (AutomorphicTensorProduct.isWeakTensorProduct_of_isWeakBaseChange hW cτ.2 cτ'.2 cσ.2) w (par w (by rw [hw]; exact hv)) χ hχ s
  have ex := TowerSupportLifts.tower_desc I F t hU h τ τ' σ _ _ _ uτ uτ' uσ cτ.1 cτ'.1 cσ.1 hW cτ.2 cτ'.2 cσ.2 v up
  intro χ hχ
  simp only [isobaricLocalClasses, Multiset.map_singleton, LpM, Multiset.prod_singleton]
  obtain ⟨G, pσ, kσ⟩ := TowerSupportLifts.gl I σ v
  obtain ⟨-, pτ, kτ⟩ := TowerSupportLifts.gl I τ v
  obtain ⟨-, pτ', kτ'⟩ := TowerSupportLifts.gl I τ' v
  exact TowerSupportLifts.eq_of_mult (TowerSupportLifts.lp_one G ((rank_class_twist hχ _).symm ▸ pσ) TowerSupportLifts.cuspidal_trivial_character.pos (kσ.tw hχ) (TowerSupportLifts.cuspidal_trivial_character.gp G))
    (TowerSupportLifts.lp_one G ((rank_class_twist hχ _).symm ▸ pτ) pτ' (kτ.tw hχ) kτ') fun s => ex χ hχ s
end AutomorphicTensorProduct
end
end

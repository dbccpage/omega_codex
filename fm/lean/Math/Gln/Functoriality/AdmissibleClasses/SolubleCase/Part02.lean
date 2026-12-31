import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part01
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.BaseFieldChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InertPlaceTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.AlmostEverywhereMatching
namespace AdmissibleClasses.P.SO.Up
end AdmissibleClasses.P.SO.Up
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MtA MtB VirtualIrreducibleCuspidal VAg MonomialRepresentationOfCocycle PrimeCyclicTowerLe Coc inc RelativeGaloisSubgroup Fix Trs MatchesAlmostEverywhere₂ Irr Cmp)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.Up
export _root_.SolubleTowers.Up (orbitChar_eq_char_of_transitive exists_weakBaseChange_isobaric weakBaseChange_of_satake_pow)
end AdmissibleClasses.P.SO.Up
namespace AdmissibleClasses.P.SO.TwN
export _root_.SolubleTowers.PrimeCyclicTowerLe (step refl)
end AdmissibleClasses.P.SO.TwN
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.Up
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (AllUnitaryCuspFormsHaveBaseChange)
theorem dn_up (I : In) (hTw : TwF) (hB : BCt) (hA : MtA) (hBm : MtB) (hV : VirtualIrreducibleCuspidal) (hVg : VAg) (hMon : MonomialRepresentationOfCocycle)
    {F F' F₁ M' L' : Fld} [NumberField F] [NumberField F'] [NumberField F₁] [NumberField (F' ⊔ F₁ : Fld)]
    (h : F ≤ F') (h₁ : F ≤ F₁) {n : ℕ} (tw : PrimeCyclicTowerLe n F F') (aF : Adm F) (aF₁ : Adm F₁)
    (hbc : AllUnitaryCuspFormsHaveBaseChange (le_sup_left : F' ≤ F' ⊔ F₁)) (hM : F' ⊔ F₁ ≤ M') (hGal : GalOver F' M') (hL : FiniteDimensional ℚ L')
    {X : Type} [MulAction (Gal F) X] [MulAction (Gal F') X] [Finite X] (e : Coc (Gal F) X) (e' : Coc (Gal F') X)
    (hch : ∀ g, e'.ch g = e.ch (inc h g)) (hK : e'.Kill (RelativeGaloisSubgroup F' L')) (hFix : Fix X (RelativeGaloisSubgroup F' M'))
    (hReg : e'.Reg (RelativeGaloisSubgroup F' M')) (hTr : Trs X (RelativeGaloisSubgroup F' (F' ⊔ F₁))) (y : CF F) (hu : y.f.Unitary) (Y : Isob F₁)
    (hW : WBC h₁ {y} Y) (hMt : MatchesAlmostEverywhere₂ Y (subgroupExtendByZero₃ e.ch)) :
    ∃ y' : CF F', y'.f.Unitary ∧ ∃ Y', WBC (le_sup_left : F' ≤ F' ⊔ F₁) {y'} Y' ∧ MatchesAlmostEverywhere₂ Y' (subgroupExtendByZero₃ e'.ch) ∧
      ∀ w, SphI {y} (und h w) → satI {y'} w = (satI {y} (und h w)).map (· ^ fd h w) := by
  obtain ⟨t1, -, -, -, -, -, -⟩ := hTw
  obtain ⟨x⟩ := hTr.1
  have h₂ : F₁ ≤ F' ⊔ F₁ := le_sup_right
  have hF : F ≤ F' ⊔ F₁ := h.trans le_sup_left
  obtain ⟨-, m, ρ, fl, -, hρ, irr⟩ := hMon F' (F' ⊔ F₁) M' L' X e' x le_sup_left hM hGal hL hK hFix
  have hθ : ∀ g : Gal (F' ⊔ F₁ : Fld), subgroupExtendByZero₃ e'.ch (g : G) = (ρ g).trace := fun g => by
    have g' : (g : G) ∈ Gal F' := Gal_anti le_sup_left g.2
    have e1 := hρ g g.2
    rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ g.2, subgroupExtendByZero_of_mem₂ _ g', orbitChar_eq_char_of_transitive _ hTr] at e1
    rw [subgroupExtendByZero_of_mem₂ _ g']
    exact e1.symm
  have irrθ : Irr (F' ⊔ F₁) (subgroupExtendByZero₃ e'.ch) := ⟨m, ρ, fl, irr hReg, hθ⟩
  obtain ⟨A', -, hU, hS⟩ := hB n F F' h aF tw {y}
  have uy : AutomorphicTensorProduct.Unit ({y} : Isob F) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact hu
  obtain ⟨uA', cA', -⟩ := hU uy
  obtain ⟨B, uB, wB, cB⟩ := exists_weakBaseChange_isobaric I le_sup_left hbc A' uA'
  have wA : WBC h {y} A' := weakBaseChange_of_satake_pow I h fun w s => (hS w s).2
  have w1 : WBC hF {y} B := ((I.wops _ _ h {y} 0 A' 0).2 wA).2.2.2.2.2 _ le_sup_left B wB
  have tw₂ : PrimeCyclicTowerLe n F₁ (F' ⊔ F₁) := by
    have := (t1 n F F' tw).2.2.2.2.1 F₁ inferInstance inferInstance
    rwa [sup_eq_right.2 h₁] at this
  obtain ⟨Y₂, -, hU₂, hS₂⟩ := hB n F₁ (F' ⊔ F₁) h₂ aF₁ tw₂ Y
  obtain ⟨uY₂, -, -⟩ := hU₂ hMt.1
  have wY : WBC h₂ Y Y₂ := weakBaseChange_of_satake_pow I h₂ fun w s => (hS₂ w s).2
  have mY₂ : MatchesAlmostEverywhere₂ Y₂ (subgroupExtendByZero₃ e.ch) := ((hBm F₁ (F' ⊔ F₁) h₂ Y Y₂ (subgroupExtendByZero₃ e.ch)).1 hMt uY₂).1 wY
  have w2 : WBC hF {y} Y₂ := ((I.wops _ _ h₁ {y} 0 Y 0).2 hW).2.2.2.2.2 _ h₂ Y₂ wY
  have eB : B = Y₂ := I.smo _ B Y₂ uB uY₂ (by filter_upwards [w1, w2] with w a b; rw [a, b])
  have mB : MatchesAlmostEverywhere₂ B (subgroupExtendByZero₃ e'.ch) := by
    rw [eB]
    refine (hA _ Y₂ 0 _ _ mY₂).1 fun g hg => ?_
    have g' : g ∈ Gal F' := Gal_anti le_sup_left hg
    rw [subgroupExtendByZero_of_mem₂ _ g', subgroupExtendByZero_of_mem₂ _ (Gal_anti h g'), hch]
    rfl
  have va := (hVg (F' ⊔ F₁)).2.2.1 B _ ⟨m, ρ, fl, hθ⟩ mB
  obtain ⟨π, mπ⟩ := hV _ _ irrθ va
  have eπ : B = {π} := (hA _ B {π} _ (subgroupExtendByZero₃ e'.ch) mB).2.2.1 mπ
  have c1 : A'.card = 1 := le_antisymm (cB.trans (by rw [eπ]; simp)) (by simpa using cA')
  obtain ⟨y', rfl⟩ := Multiset.card_eq_one.1 c1
  exact ⟨y', uA' y' (Multiset.mem_singleton_self _), B, wB, mB, fun w s => (hS w s).2⟩
end SO.Up
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.Up hiding dn_up
open _root_.AdmissibleClasses.P.SO.Up
theorem up (I : AutomorphicTensorProduct.In) (hTw : TwF) (hCmp : Cmp) (hB : BCt) (hAC : ArthurClozelCyclic) (hA : MtA) (hBm : MtB) (hV : VirtualIrreducibleCuspidal)
    (hVg : VAg) (hMon : MonomialRepresentationOfCocycle) : Up := by
  intro c F' L _ h hS hL hG hML hd
  obtain ⟨t1, t2, -, t4, -, t6, t7⟩ := id hTw
  have le₁ : c.F₁ ≤ L := c.le.trans hML
  have hFL : c.F ≤ L := c.C.le.trans le₁
  obtain ⟨n1, -⟩ := t7 F' c.F₁
  obtain ⟨n2, -⟩ := t7 c.M F'
  have hnot : ¬ c.F₁ ≤ F' := by
    intro hle
    obtain ⟨ξ, k1, k2⟩ := c.C.hom
    obtain ⟨x, hx, hxs⟩ := hd c.s c.C.mem
    have mem : c.s ∈ Gal c.F₁ := by
      have e : c.s = x * (x⁻¹ * c.s) := by group
      rw [e]; exact (Gal c.F₁).mul_mem (Gal_anti hle hx) (Gal_anti le₁ hxs)
    have e1 := (k1 ⟨c.s, c.C.mem⟩).2 mem
    rw [k2] at e1
    haveI := Fact.mk c.pp
    exact one_ne_zero (α := ZMod c.p) (Multiplicative.ofAdd.injective (e1.trans ofAdd_zero.symm))
  obtain ⟨t, τ, ht, C'⟩ := (hCmp c.F c.F₁ c.p c.s c.σ c.η c.C c.pp F' (F' ⊔ c.F₁) h rfl).resolve_left hnot
  obtain ⟨n, tw⟩ := t2 c.F F' inferInstance hS
  have tc' : IsAdmissibleTotallyComplex F' := totallyComplex_of_tower hTw tw c.tc
  have aF := (t6 c.F).2.1 (Or.inr c.tc)
  have aF' := (t6 F').2.1 (Or.inr tc')
  have tw1 : PrimeCyclicTowerLe 1 c.F c.F₁ := TwN.step 0 c.F c.F c.F₁ c.p c.s c.σ c.η c.C (TwN.refl 0 c.F) c.pp
  have aF₁ := (t1 1 c.F c.F₁ tw1).2.2.2.2.2 inferInstance aF
  obtain ⟨sol', deg'⟩ := t4 c.F c.M F' inferInstance h c.sol
  have hM : F' ⊔ c.F₁ ≤ c.M ⊔ F' := sup_le le_sup_right (c.le.trans le_sup_left)
  have hEta : C'.eta.choose = c.C.eta.choose.comp (inc h) := by
    obtain ⟨N, hN, e⟩ := hasFiniteLevel_cyclicCharacter c.C
    exact artin_character_unique hA (hasFiniteLevel_cyclicCharacter C') ⟨N, hN, fun g hg => e _ hg⟩ C'.eta.choose_spec.2
      (AutomorphicTensorProduct.isArt_res h (AutomorphicRepresentationsGL.cont_fin hN e) c.C.eta.choose_spec.2)
  refine ⟨Cfg.mk F' (c.M ⊔ F') (F' ⊔ c.F₁) c.p t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h c.η) C' c.pp tc' sol' hM, h, rfl, rfl, deg', hEta,
      gi_sup h c.M, ?_⟩
  intro X _ e hK hOk hT
  letI := MulAction.compHom X (inc h)
  have hN : ∀ g, ∃ a, ∃ n ∈ RelativeGaloisSubgroup c.F L, g = inc h a * n := dec h hd hFL
  have hNA : RelativeGaloisSubgroup c.F L ≤ RelativeGaloisSubgroup c.F c.M := gi_mono hML
  have hNη : RelativeGaloisSubgroup c.F L ≤ c.C.eta.choose.ker := by rw [ker_eta c.C]; exact gi_mono le₁
  obtain ⟨⟨fin, fix, -⟩, tr, rg⟩ := hOk
  have eta' : Trs X C'.eta.choose.ker := by
    rw [hEta, ← MonoidHom.comap_ker]; exact transitive_comp (inc h) e hK hNη hN hT
  have tr' : Trs X (⊤ : Subgroup (Gal F')) := by
    have := transitive_comp (inc h) e hK le_top hN tr
    rwa [Subgroup.comap_top] at this
  have rg' : (e.comp (inc h)).Reg (RelativeGaloisSubgroup F' (c.M ⊔ F')) := by
    rw [gi_sup h c.M]; exact reg_comp (inc h) e hK hNA hN rg
  have fix' : Fix X (RelativeGaloisSubgroup F' (c.M ⊔ F')) := by
    rw [gi_sup h c.M]; exact fix_comp (inc h) fix
  have kill' : (e.comp (inc h)).Kill (RelativeGaloisSubgroup F' (L ⊔ F')) := by
    rw [gi_sup h L]; exact kill_comp (inc h) e hK
  have hTr : Trs X (RelativeGaloisSubgroup F' (F' ⊔ c.F₁)) := ker_eta C' ▸ eta'
  refine ⟨⟨⟨fin, fix', RelativeGaloisSubgroup F' (L ⊔ F'), ⟨L ⊔ F', inferInstance, gal_sup h hG, rfl⟩, kill'⟩, tr', rg'⟩, eta', ?_⟩
  rintro y ⟨hu, Y, hW, hMt⟩
  haveI : Finite X := fin
  obtain ⟨y', u', Y', w', m', hs⟩ := dn_up I hTw hB hA hBm hV hVg hMon h c.C.le tw aF aF₁
    (hAC F' (F' ⊔ c.F₁) _ _ _ _ C' c.pp aF').2.1 hM (gal_sup h (gal_sol c.sol)) (inferInstance : FiniteDimensional ℚ (L ⊔ F' : Fld))
    e (e.comp (inc h)) (fun g => rfl) kill' fix' rg' hTr y hu Y hW hMt
  exact ⟨y', ⟨u', Y', w', m'⟩, hs⟩
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.M9
end AdmissibleClasses.P.SO.M9
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (Coc RelativeGaloisSubgroup PrimeWithFrobenius MonomialRepresentationOfCocycle Chf MtE)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.M9
export _root_.SolubleTowers.M9 (kill_pow gal_sol cocycle_character_eq_of_mem_kill fix_of)
end AdmissibleClasses.P.SO.M9
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.M9
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
variable {c : Cfg} {X : Type} [MulAction (Gal c.F) X]
theorem good_lvl {e : Coc (Gal c.F) X} {L : Fld} (k : e.Kill (RelativeGaloisSubgroup c.F L)) {w : PrimeWithFrobenius c.F}
    (hI : Ine w.P ⊓ Gal c.F ≤ Gal L) (hA : c.sys.In w ≤ c.sys.A) : c.sys.Good e w :=
  ⟨hA, fun n hn x => k n (Subgroup.mem_subgroupOf.2 (hI ⟨Subgroup.mem_subgroupOf.1 hn, n.2⟩)) x⟩
theorem good_pow {e : Coc (Gal c.F) X} {w : PrimeWithFrobenius c.F} (g : c.sys.Good e w) (n : ℕ) : c.sys.Good (e ^ n) w :=
  ⟨g.1, kill_pow g.2 n⟩
theorem chf (hM : MonomialRepresentationOfCocycle) {e : Coc (Gal c.F) X} (a : c.sys.Adm e) (x : X) : Chf c.F (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨fi, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := a
  haveI := fi
  exact (hM c.F c.F c.M L X e x le_rfl c.sol.1 (gal_sol c.sol) fL k fx).1
theorem eta_pow (ax : c.sys.Base) (g : Gal c.F) {j : ℕ} (h : c.sys.p ∣ j) : ((c.sys.η g : ℂˣ) : ℂ) ^ j = 1 := by
  obtain ⟨m, rfl⟩ := h
  have e : (c.sys.η g) ^ c.sys.p = 1 := by
    have := congrArg (fun f : Gal c.F →* ℂˣ => f g) ax.2.1
    simpa using this
  rw [pow_mul, ← Units.val_pow_eq_pow_val, e]; simp
theorem dvd_of (ax : c.sys.Base) {g : Gal c.F} (n : c.sys.η g ≠ 1) {j : ℕ} (h : ((c.sys.η g : ℂˣ) : ℂ) ^ j = 1) :
    c.sys.p ∣ j := by
  have e : (c.sys.η g) ^ c.sys.p = 1 := by
    have := congrArg (fun f : Gal c.F →* ℂˣ => f g) ax.2.1
    simpa using this
  haveI : Fact c.sys.p.Prime := ⟨ax.1⟩
  have o := orderOf_eq_prime e n
  have : (c.sys.η g) ^ j = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl)
  exact o ▸ orderOf_dvd_of_pow_eq_one this
theorem character_eq_of_place_eq₂ (hE : MtE) (hM : MonomialRepresentationOfCocycle) {e : Coc (Gal c.F) X} (a : c.sys.Adm e) (x : X) {w w' : PrimeWithFrobenius c.F} (g : c.sys.Good e w)
    (v : w.v = w'.v) : e.ch w.g = e.ch w'.g := by
  have := ((hE c.F).2.2.2 0 e.ch (chf hM a x)).2.2 w w' v (fun u hu => ?_) 1
  · simpa using this
  · have hu' : u ∈ Gal c.F := hu.2
    rw [subgroupExtendByZero₃, dif_pos hu']
    exact cocycle_character_eq_of_mem_kill g.2 (Subgroup.mem_subgroupOf.2 hu.1)
theorem sat_same {w w' : PrimeWithFrobenius c.F} (y : CF c.F) (v : w.v = w'.v) : c.sys.sat y w = c.sys.sat y w' := by
  change satI {y} w.v = satI {y} w'.v
  rw [v]
end SO.M9
namespace SO
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.M9 hiding eta_pow dvd_of good_pow chf good_lvl m9_aux character_eq_of_place_eq sat_same
open _root_.AdmissibleClasses.P.SO.M9
theorem M9.m9_aux (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) : M9 := by
  intro c ax tr X _ φ aφ ok trs
  have aφ' := aφ
  obtain ⟨fi, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := aφ'
  haveI := fi
  obtain ⟨y, dy⟩ := ax.ex X (φ ^ c.p) ok
  obtain ⟨r1, tw, ine⟩ := hR c X (φ ^ c.p) ok
  obtain ⟨w₀, -, i₀, g₀, e₀, c₀⟩ := ine trs L ∅ fL gL
  obtain ⟨w₁, n₁, i₁, g₁, e₁, c₁⟩ := ine trs L {w₀.v} fL gL
  have G₀ : c.sys.Good φ w₀ := good_lvl k i₀ g₀.1
  have G₁ : c.sys.Good φ w₁ := good_lvl k i₁ g₁.1
  have ne₁ : c.sys.Ne w₁ w₀ := fun e => n₁ (by rw [Finset.mem_singleton]; exact e)
  obtain ⟨x₀, fx₀⟩ := fix_of c₀
  obtain ⟨j₀, -, s₀'⟩ := tr X φ w₁ w₀ y aφ ok G₁ G₀ ne₁ e₁ e₀ ⟨x₀, fx₀⟩ dy
  have s₀ : (c.sys.sat y w₀).sum = ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j₀ * (φ ^ c.p).ch w₀.g := s₀'
  obtain ⟨y', dy', sy⟩ := tw y ((c.p - 1) * j₀) dy
  refine ⟨y', dy', fun w gw => ?_⟩
  have hp : 1 ≤ c.p := c.pp.one_lt.le
  have hw₀ : (c.sys.sat y' w₀).sum = (φ ^ c.p).ch w₀.g := by
    rw [sy w₀ g₀, Multiset.sum_map_mul_left, Multiset.map_id', s₀, ← mul_assoc, ← pow_add,
      eta_pow ax.base w₀.g (j := (c.p - 1) * j₀ + j₀) ⟨j₀, by
        change (c.p - 1) * j₀ + j₀ = c.p * j₀
        nth_rewrite 2 [show c.p = c.p - 1 + 1 by omega]
        ring⟩, one_mul]
  by_cases h1 : c.sys.η w.g = 1
  · have := (r1 y' w dy' (good_pow gw _)).2 h1 1
    simpa using this
  by_cases h2 : w.v = w₀.v
  · rw [sat_same y' h2, hw₀]
    exact (character_eq_of_place_eq₂ hE hM ok.1 x₀ (good_pow gw _) h2).symm
  · obtain ⟨j, s, s'⟩ := tr X φ w w₀ y' aφ ok gw G₀ h2 h1 e₀ ⟨x₀, fx₀⟩ dy'
    have e : ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j = 1 := by
      have : (φ ^ c.p).ch w₀.g = ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * (φ ^ c.p).ch w₀.g := hw₀.symm.trans s'
      exact (mul_eq_right₀ c₀).1 this.symm
    have d := dvd_of ax.base e₀ e
    have := eta_pow ax.base w.g d
    change (c.sys.sat y' w).sum = _ at s
    rw [s]
    change ((c.sys.η w.g : ℂˣ) : ℂ) ^ j * _ = _
    rw [this, one_mul]
    rfl
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.M9
end AdmissibleClasses.P.SO.M9
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (inc Coc PrimeWithFrobenius Kap Trs RelativeGaloisSubgroup MtE MonomialRepresentationOfCocycle)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.M9
export _root_.SolubleTowers.M9 (comp_kill unit_order lift kill_pow comp_pow fd_sup gal_step cocycle_comp_character gal_sup gal_sol fix_of)
end AdmissibleClasses.P.SO.M9
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.M9
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem good_up {c c' : Cfg} {X : Type} [MulAction (Gal c.F) X] (h' : c.F ≤ c'.F) (eA : c'.sys.A = c.sys.A.comap (inc h'))
    {e : Coc (Gal c.F) X} {w : PrimeWithFrobenius c.F} {w' : PrimeWithFrobenius c'.F} (hP : w'.P = w.P) (g : c.sys.Good e w) :
    letI := MulAction.compHom X (inc h'); c'.sys.Good (e.comp (inc h')) w' := by
  letI := MulAction.compHom X (inc h')
  have key : ∀ a ∈ c'.sys.In w', inc h' a ∈ c.sys.In w := fun a ha =>
    Subgroup.mem_subgroupOf.2 (hP ▸ Subgroup.mem_subgroupOf.1 ha)
  refine ⟨fun a ha => ?_, comp_kill _ g.2 key⟩
  rw [eA]
  exact g.1 (key a ha)
theorem core (hR : Ref) (hK : Kap) (hU : Up) {n : ℕ} (H : ∀ c : Cfg, c.F.relfinrank c.M ≤ n → c.sys.Ax ∧ T9 c)
    (c : Cfg) (hc : c.F.relfinrank c.M ≤ n) {X : Type} [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X) (aφ : c.sys.Adm φ)
    (ok : c.sys.Ok (φ ^ c.p)) (trs : Trs X c.sys.η.ker) (L : Fld) (fL : FiniteDimensional ℚ L) (gL : GalOver c.F L)
    (hML : c.M ≤ L) (k : φ.Kill (RelativeGaloisSubgroup c.F L)) (y : CF c.F) (dy : c.sys.Dn y (φ ^ c.p).ch)
    (ty : ∀ w, c.sys.Good φ w → (c.sys.sat y w).sum = (φ ^ c.p).ch w.g) (w₀ : PrimeWithFrobenius c.F) (G₀ : c.sys.Good φ w₀)
    (e₀ : c.sys.η w₀.g ≠ 1) (c₀ : (φ ^ c.p).ch w₀.g ≠ 0) (w : PrimeWithFrobenius c.F) (gw : c.sys.Good φ w) (nv : w.v ≠ w₀.v)
    (r : ℕ) (r0 : 0 < r) : ((c.sys.sat y w).map (· ^ r)).sum = (φ ^ c.p).ch (w.g ^ r) := by
  obtain ⟨ζ, oζ⟩ := unit_order r0
  obtain ⟨r1, -, -⟩ := hR c X (φ ^ c.p) ok
  let z : AutomorphicTensorProduct.Pl c.F → ℂˣ := fun v => if v = w.v then ζ else 1
  have zw : z w.v = ζ := if_pos rfl
  have z0 : z w₀.v = 1 := if_neg nv.symm
  have hfin : ∀ v ∈ ({w.v, w₀.v} : Finset (AutomorphicTensorProduct.Pl c.F)), IsOfFinOrder (z v) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with e | e
    · rw [e, zw]; exact orderOf_pos_iff.1 (oζ ▸ r0)
    · rw [Finset.mem_singleton.1 e, z0]; exact orderOf_pos_iff.1 (by simp)
  obtain ⟨F', κ, sol', hκ, dis, val⟩ := hK c.F L {w.v, w₀.v} z fL gL hfin
  haveI : NumberField F' := { to_finiteDimensional := sol'.2.1 }
  obtain ⟨c', h', e1, e2, e3, eη, eA, U⟩ := hU c F' L sol'.1 sol' fL gL hML dis
  subst e1
  obtain ⟨w', P', g', f', u'⟩ := lift h' w κ ζ r r0 oζ hκ fun g hg => by
    have := val w.P w.hP (by simp) g hg
    rwa [zw] at this
  obtain ⟨v', Pv, gv, fv, uv⟩ := lift h' w₀ κ 1 1 one_pos orderOf_one hκ fun g hg => by
    have := val w₀.P w₀.hP (by simp) g hg
    rwa [z0] at this
  letI := MulAction.compHom X (inc h')
  obtain ⟨ok', dvd_trace_prod_sub_trace_prod, D⟩ := U X (φ ^ c.p) (kill_pow k _) ok trs
  obtain ⟨y₁, dy₁, bc⟩ := D y dy
  obtain ⟨ax', t9⟩ := H c' (e3.trans hc)
  have pw : (φ.comp (inc h')) ^ c'.p = (φ ^ c.p).comp (inc h') := by rw [e2]; exact comp_pow _ _ _
  have a' : c'.sys.Adm (φ.comp (inc h')) := by
    refine ⟨aφ.1, fun a ha x => aφ.2.1 (inc h' a) (Subgroup.mem_comap.1 (eA ▸ ha)) x, RelativeGaloisSubgroup c'.F (L ⊔ c'.F),
      ⟨L ⊔ c'.F, fd_sup fL c'.nF.to_finiteDimensional, gal_step gL h', rfl⟩, comp_kill _ k fun a ha => ?_⟩
    exact Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_left (Subgroup.mem_subgroupOf.1 ha))
  obtain ⟨y', dy', ty'⟩ := t9 X (φ.comp (inc h')) a' (pw ▸ ok') dvd_trace_prod_sub_trace_prod
  rw [pw] at dy' ty'
  obtain ⟨j, sj⟩ := ax'.uq X ((φ ^ c.p).comp (inc h')) ok' y' y₁ dy' dy₁
  have place : ∀ (u : PrimeWithFrobenius c.F) (u' : PrimeWithFrobenius c'.F) (m : ℕ), u'.P = u.P → (u'.g : G) = (u.g : G) ^ m → fd h' u'.v = m →
      und h' u'.v = u.v → c.sys.Good φ u → ((c.sys.sat y u).map (· ^ m)).sum =
        ((c.sys.η (u.g ^ m) : ℂˣ) : ℂ) ^ j * (φ ^ c.p).ch (u.g ^ m) := by
    intro u u' m hP hg hf hu g
    have b := bc u'.v (by rw [hu]; exact (r1 y u dy (good_pow g _)).1)
    rw [hu, hf] at b
    have s := sj u' (good_up h' eA hP (good_pow g _))
    have t := ty' u' (good_up h' eA hP g)
    have gi : inc h' u'.g = u.g ^ m := Subtype.ext (by simpa [inc] using hg)
    have et : c'.sys.η u'.g = c.sys.η (u.g ^ m) := by
      rw [eη, MonoidHom.comp_apply, gi]
    change satI {y₁} u'.v = _ at b
    change (Multiset.map (· ^ m) (satI {y} u.v)).sum = _
    rw [← b]
    change (c'.sys.sat y₁ u').sum = _
    rw [s, Multiset.sum_map_mul_left, Multiset.map_id']
    change ((c'.sys.η u'.g : ℂˣ) : ℂ) ^ j * (c'.sys.sat y' u').sum = _
    rw [t, et, cocycle_comp_character, gi]
  have p0 := place w₀ v' 1 Pv gv fv uv G₀
  simp only [pow_one, Multiset.map_id'] at p0
  rw [ty w₀ G₀] at p0
  have e : ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j = 1 := (mul_eq_right₀ c₀).1 p0.symm
  have d := dvd_of (H c hc).1.base e₀ e
  rw [place w w' r P' g' f' u' gw, eta_pow (H c hc).1.base _ d, one_mul]
end SO.M9
namespace SO
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.M9 hiding transitiveAutomorphyStep_holds core eta_pow dvd_of good_up good_pow chf good_lvl m9_aux character_eq_of_place_eq sat_same
open _root_.AdmissibleClasses.P.SO.M9
theorem M9.transitivePowerMatchingStep_of (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) (hK : Kap) (hU : Up) : TransitivePowerMatchingStep := by
  intro n H c hc X _ φ aφ ok trs
  obtain ⟨ax, t9⟩ := H c hc
  obtain ⟨y, dy, ty⟩ := t9 X φ aφ ok trs
  refine ⟨y, dy, ?_⟩
  have aφ' := aφ
  obtain ⟨fi, fx, N, ⟨L₀, fL₀, gL₀, rfl⟩, k₀⟩ := aφ'
  haveI := fi
  have fL : FiniteDimensional ℚ (L₀ ⊔ c.M : Fld) := M9.fd_sup fL₀ c.nM.to_finiteDimensional
  have gL := gal_sup gL₀ (gal_sol c.sol)
  have k : φ.Kill (RelativeGaloisSubgroup c.F (L₀ ⊔ c.M)) := fun a ha x =>
    k₀ a (Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_left (Subgroup.mem_subgroupOf.1 ha))) x
  obtain ⟨r1, -, ine⟩ := hR c X (φ ^ c.p) ok
  obtain ⟨w₀, -, i₀, g₀, e₀, c₀⟩ := ine trs _ ∅ fL gL
  have G₀ : c.sys.Good φ w₀ := good_lvl k i₀ g₀.1
  obtain ⟨x₀, -⟩ := fix_of c₀
  obtain ⟨B₁, hB₁⟩ := (hE c.F).2.1 _ fL
  obtain ⟨B₂, hB₂⟩ := (hE c.F).2.2.1 {w₀.v}
  refine ((hE c.F).2.2.2 {y} _ (chf hM ok.1 x₀)).2.1 (fun π m => ?_) ⟨B₁ ∪ B₂, fun w o j => ?_⟩
  · rw [Multiset.mem_singleton.1 m]; exact dy.1
  have o₁ : Off B₁ w.P := fun p m => o p (Finset.mem_union_left _ m)
  have o₂ : Off B₂ w.P := fun p m => o p (Finset.mem_union_right _ m)
  have iL := hB₁ w.P w.hP o₁
  have nv : w.v ≠ w₀.v := fun e => hB₂ w.P w.hP o₂ (Finset.mem_singleton.2 e)
  have gw : c.sys.Good φ w := good_lvl k (inf_le_left.trans iL) fun a ha =>
    Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_right (iL (Subgroup.mem_subgroupOf.1 ha)))
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · have := (ax.pw X (φ ^ c.p) ok y dy w (good_pow gw _)).1 0
    change ((c.sys.sat y w).map (· ^ 0)).sum = _
    simpa using this
  · exact core hR hK hU H c hc φ aφ ok trs _ fL gL le_sup_right k y dy ty w₀ G₀ e₀ c₀ w gw nv j j0
end SO
end
end
end AdmissibleClasses.P

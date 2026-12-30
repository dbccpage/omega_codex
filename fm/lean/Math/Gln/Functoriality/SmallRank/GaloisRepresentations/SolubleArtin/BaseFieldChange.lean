import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Up
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllUnitaryCuspFormsHaveBaseChange)
section grp
variable {Γ Γ' X : Type} [Group Γ] [Group Γ'] [MulAction Γ X] (f : Γ' →* Γ) {N : Subgroup Γ}
theorem kill_comp (e : Coc Γ X) (hk : e.Kill N) :
    letI := MulAction.compHom X f; (e.comp f).Kill (N.comap f) :=
  fun n hn x => hk _ hn x
theorem fix_comp {A : Subgroup Γ} (t : Fix X A) : letI := MulAction.compHom X f; Fix X (A.comap f) :=
  fun a ha x => t _ ha x
theorem mem_of_dec {H : Subgroup Γ} {h : Γ'} {n : Γ} (hN : N ≤ H) (hn : n ∈ N) (hg : f h * n ∈ H) : f h ∈ H := by
  have e : f h = (f h * n) * n⁻¹ := by group
  rw [e]; exact H.mul_mem hg (H.inv_mem (hN hn))
theorem transitive_comp (e : Coc Γ X) {H : Subgroup Γ} (hk : e.Kill N) (hN : N ≤ H) (hd : ∀ g, ∃ h, ∃ n ∈ N, g = f h * n)
    (t : Trs X H) : letI := MulAction.compHom X f; Trs X (H.comap f) := by
  letI := MulAction.compHom X f
  refine ⟨t.1, fun x y => ?_⟩
  obtain ⟨g, hg, rfl⟩ := t.2 x y
  obtain ⟨h, n, hn, rfl⟩ := hd g
  refine ⟨h, mem_of_dec f hN hn hg, ?_⟩
  show f h • x = (f h * n) • x
  rw [mul_smul, (hk n hn x).1]
theorem reg_comp (e : Coc Γ X) {A : Subgroup Γ} (hk : e.Kill N) (hN : N ≤ A) (hd : ∀ g, ∃ h, ∃ n ∈ N, g = f h * n)
    (r : e.Reg A) : letI := MulAction.compHom X f; (e.comp f).Reg (A.comap f) := by
  letI := MulAction.compHom X f
  intro x y hxy
  refine r x y fun a ha => ?_
  obtain ⟨h, n, hn, rfl⟩ := hd a
  have e1 : e.1 (f h) x = e.1 (f h) y := hxy h (mem_of_dec f hN hn ha)
  rw [e.cocycle_mul₂, e.cocycle_mul₂, (hk n hn x).1, (hk n hn x).2, (hk n hn y).1, (hk n hn y).2, e1]
theorem orbitChar_eq_char_of_transitive (c : Coc Γ X) {H : Subgroup Γ} (t : Trs X H) (x : X) (g : Γ) : chO c H x g = c.ch g := by
  unfold chO Coc.ch
  refine finsum_congr fun y => ?_
  exact if_congr (and_iff_right (t.2 x y)) rfl rfl
end grp
section fld
variable {F F' : Fld}
theorem gi_sup (h : F ≤ F') (M : Fld) : RelativeGaloisSubgroup F' (M ⊔ F') = (RelativeGaloisSubgroup F M).comap (inc h) := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  show (g : G) ∈ Gal (M ⊔ F') ↔ (g : G) ∈ Gal M
  rw [Gal_sup]; exact ⟨fun a => a.1, fun a => ⟨a, g.2⟩⟩
theorem gi_mono {M L : Fld} (h : M ≤ L) : RelativeGaloisSubgroup F L ≤ RelativeGaloisSubgroup F M := fun g hg => Gal_anti h hg
theorem gal_sol {k K : Fld} (S : SolStep k K) : GalOver k K := by
  obtain ⟨le, -, hn, -⟩ := S
  refine ⟨le, fun g hg x hx => ?_⟩
  exact hn.conj_mem ⟨x, Gal_anti le hx⟩ hx ⟨g, hg⟩
theorem gal_sup {L : Fld} (h : F ≤ F') (hG : GalOver F L) : GalOver F' (L ⊔ F') := by
  refine ⟨le_sup_right, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨hG.2 g (Gal_anti h hg) x hx.1, (Gal F').mul_mem ((Gal F').mul_mem hg hx.2) ((Gal F').inv_mem hg)⟩
theorem dec (h : F ≤ F') {L : Fld} (hd : ∀ g ∈ Gal F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) (hL : F ≤ L) (g : Gal F) :
    ∃ h₀ : Gal F', ∃ n ∈ RelativeGaloisSubgroup F L, g = inc h h₀ * n := by
  obtain ⟨x, hx, hn⟩ := hd g g.2
  refine ⟨⟨x, hx⟩, ⟨x⁻¹ * g, Gal_anti hL hn⟩, hn, Subtype.ext ?_⟩
  show (g : G) = x * (x⁻¹ * g)
  group
end fld
section art
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem ker_eta {d s σ η} (C : CycExt k k' d s σ η) : C.eta.choose.ker = RelativeGaloisSubgroup k k' := by
  ext g
  exact C.eta.choose_spec.1 g
theorem hasFiniteLevel_cyclicCharacter {d s σ η} (C : CycExt k k' d s σ η) : HasFiniteLevel₅ C.eta.choose :=
  ⟨k', inferInstance, fun g hg => (C.eta.choose_spec.1 g).2 hg⟩
theorem mt0 (k : Fld) [NumberField k] : MatchesAlmostEverywhere₂ (0 : Isob k) 0 := by
  refine ⟨fun π m => absurd m (Multiset.notMem_zero _), ∅, fun P hP _ g _ => ?_⟩
  simp [satI]
def sc (χ : Gal k →* ℂˣ) : Gal k →* Mat 1 ℂ where
  toFun g := Matrix.scalar (Fin 1) (χ g : ℂ)
  map_one' := by simp
  map_mul' a b := by simp
theorem charFn_chr {χ : Gal k →* ℂˣ} (h : HasFiniteLevel₅ χ) : Chf k (subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
  obtain ⟨N, hN, e⟩ := h
  refine ⟨1, sc χ, ⟨N, hN, fun g hg => ?_⟩, fun g => ?_⟩
  · simp [sc, e g hg]
  · rw [subgroupExtendByZero_of_mem₂ _ g.2]; simp [sc]
theorem artin_character_unique (hA : MtA) {χ χ' : Gal k →* ℂˣ} {η : Hecke k} (h : HasFiniteLevel₅ χ) (h' : HasFiniteLevel₅ χ')
    (a : AutomorphicRepresentationsGL.IsArt χ η) (a' : AutomorphicRepresentationsGL.IsArt χ' η) : χ = χ' := by
  obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := hA k 0 0 0 0 (mt0 k)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c11, -⟩ := hA k (CMBaseChange.heckeCharIsobaric η) 0 (subgroupExtendByZero₃ fun g => (χ g : ℂ))
    (subgroupExtendByZero₃ fun g => (χ' g : ℂ)) (c9 χ η h a).2.1
  refine MonoidHom.ext fun g => Units.ext ?_
  have := c11 (charFn_chr h) (charFn_chr h') (c9 χ' η h' a').2.1 g g.2
  rw [subgroupExtendByZero_of_mem₂ _ g.2, subgroupExtendByZero_of_mem₂ _ g.2] at this
  exact this
theorem weakBaseChange_of_satake_pow (I : In) (h : k ≤ k') {A : Isob k} {A' : Isob k'}
    (H : ∀ w, SphI A (und h w) → satI A' w = (satI A (und h w)).map (· ^ fd h w)) : WBC h A A' :=
  (BaseChangeAndInduction.eventually_placeUnder (h := h) (sph_ev I A)).mono H
theorem exists_weakBaseChange_isobaric (I : In) (h : k ≤ k') (H : AllUnitaryCuspFormsHaveBaseChange h) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) :
    ∃ B, AutomorphicTensorProduct.Unit B ∧ WBC h A B ∧ A.card ≤ B.card := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => absurd m (Multiset.notMem_zero _), Eventually.of_forall fun w => by simp [satI], le_rfl⟩
  | cons a s ih =>
    obtain ⟨B, uB, wB, cB⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    obtain ⟨Ba, uBa, wa, -⟩ := H a (u a (Multiset.mem_cons_self a s))
    have hr := ((I.wops k k' h {a} s Ba B).2 wa).2.1
    have hw := ((I.wops k k' h {a} s Ba B).2 wa).1 wB
    have pos : 0 < Ba.card := Multiset.card_pos.2 fun e => by
      have r1 : rank ({a} : Isob k) = a.rk := by simp [rank]
      have r2 : rank (0 : Isob k') = 0 := by simp [rank]
      have p : 0 < a.rk := a.2
      rw [e, r1, r2] at hr
      omega
    refine ⟨Ba + B, fun π m => (Multiset.mem_add.1 m).elim (uBa π) (uB π), ?_, ?_⟩
    · rw [← Multiset.singleton_add]; exact hw
    · simp only [Multiset.card_cons, Multiset.card_add]; omega
end art
end SolubleTowers.Up
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Up
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllUnitaryCuspFormsHaveBaseChange)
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
end SolubleTowers.Up
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction Up
theorem up (I : AutomorphicTensorProduct.In) (hTw : TwF) (hCmp : Cmp) (hB : BCt) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hBm : MtB) (hV : VirtualIrreducibleCuspidal)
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
  have tc' : IsTowerOverCMField F' := by
    obtain ⟨k₀, i, m, cm, twk⟩ := c.tc
    exact ⟨k₀, i, m + n, cm, (t1 m k₀ c.F twk).2.2.2.1 n F' tw⟩
  have aF := (t6 c.F).2.1 (Or.inr c.tc)
  have aF' := (t6 F').2.1 (Or.inr tc')
  have tw1 : PrimeCyclicTowerLe 1 c.F c.F₁ := PrimeCyclicTowerLe.step 0 c.F c.F c.F₁ c.p c.s c.σ c.η c.C (PrimeCyclicTowerLe.refl 0 c.F) c.pp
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
end SolubleTowers
end
end

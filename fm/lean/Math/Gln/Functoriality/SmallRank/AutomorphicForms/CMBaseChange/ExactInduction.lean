import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K]
theorem cjI_pow_eq_self {σ : K ≃+* K} {X : Isob K} (c : cjI σ X = X) (j : ℕ) : cjI (σ ^ j) X = X := by
  induction j with
  | zero => exact AutomorphicTensorProduct.galoisConj_one X
  | succ j ih => rw [pow_succ, ← AutomorphicTensorProduct.galoisConj_galoisConj₂, ih, c]
theorem orbit_eq_nsmul_of_fixed {σ : K ≃+* K} {X : Isob K} (c : cjI σ X = X) (d : ℕ) : orb σ d X = d • X := by
  rw [orb, Finset.sum_congr rfl fun j _ => cjI_pow_eq_self c j, Finset.sum_const, Finset.card_range]
theorem isobaric_nsmul_left_cancel {d : ℕ} (hd : 0 < d) {X Y : Isob K} (e : d • X = d • Y) : X = Y :=
  Multiset.ext.2 fun a => by
    have := congrArg (Multiset.count a) e
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
    exact Nat.eq_of_mul_eq_mul_left hd this
theorem weakInduction_translate [IsCMField k] [IsCMField K] (I : In) (hF : F0) (aa : AIa) (bk : Base k) {h : k ≤ K} (Q : CyclicPrimeStepSquare k K h)
    {A : Isob k} {B : Isob K} {A₁ : Isob Q.k'} {B₁ : Isob Q.K'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA₁ : AutomorphicTensorProduct.Unit A₁)
    (uB₁ : AutomorphicTensorProduct.Unit B₁) (W : IsWeakAutomorphicInduction h B A) (b₁ : WBC Q.C.le A A₁) (b₂ : WBC Q.D.le B B₁) : IsWeakAutomorphicInduction Q.h' B₁ A₁ := by
  have bk' := (hF k bk Q.k' Q.C.le).1
  obtain ⟨A', uA', wA⟩ := aa Q.k' bk' Q.K' Q.h' B₁ uB₁
  have pD := (I.p1 K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr B B B₁ B₁ uB uB uB₁ uB₁).1 b₂
  have pC := (I.p1 k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr A A A₁ A₁ uA uA uA₁ uA₁).1 b₁
  have c1 : IsWeakAutomorphicInduction Q.h' (cjI Q.τ B₁) (cjI Q.σ A') := ((I.wops Q.k' Q.K' Q.h' A' 0 B₁ 0).1 wA).2.2.2.2 Q.σ Q.τ Q.cp
  rw [pD.1] at c1
  have cA : cjI Q.σ A' = A' := isWeakInduction_unique I (LocalBaseChange₃.unitary_isobaricConj₂ uA' _) uA' c1 wA
  have a3 := isWeakInduction_twistOrbit I W Q.η Q.d
  have a5 : IsWeakAutomorphicInduction Q.C.le A' (twistOrbitSum Q.η Q.d A) :=
    isWeakInduction_cancel (h := Q.C.le) (h' := Q.h') (PolarisedDeformation.da.isWeakInduction_trans₂ a3 pD.2.2.2.2) wA
  have uZ : AutomorphicTensorProduct.Unit (twistOrbitSum Q.η Q.d A) := LocalBaseChange₃.unitary_twistOrbit₂ I.glob (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime Q.C Q.pr) _ uA
  have e1 := ((I.p1 k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr _ _ A' A' uZ uZ uA' uA').2.1.1 a5).1
  have e2 := ((I.p1 k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr _ _ A₁ A₁ uZ uZ uA₁ uA₁).2.1.1 pC.2.2.2.2).1
  have e3 := weakBaseChange_unique₂ I (LocalBaseChange₃.unit_orb uA' Q.σ Q.d) (LocalBaseChange₃.unit_orb uA₁ Q.σ Q.d) e1 e2
  rw [orbit_eq_nsmul_of_fixed cA, orbit_eq_nsmul_of_fixed pC.1] at e3
  rw [← isobaric_nsmul_left_cancel Q.pr.pos e3]
  exact wA
variable {k' k'' : Fld} [NumberField k'] [NumberField k'']
theorem splE_cancel₂ {f : k →+* k'} {g : k' →+* k''} {u : AutomorphicTensorProduct.Pl k} {v : AutomorphicTensorProduct.Pl k'} {w : AutomorphicTensorProduct.Pl k''}
    {e : (ptV k u).K ≃+* (ptV k' v).K} {e'' : (ptV k u).K ≃+* (ptV k'' w).K} (o : WeilDeligneTheory.F.PlaceLiesOverAlong₂ g v w) (he : IsSplitCompletionIso f u v e)
    (he'' : IsSplitCompletionIso (g.comp f) u w e'') : IsSplitCompletionIso g v w (e.symm.trans e'') := by
  obtain ⟨t, ht⟩ := o.ex
  have c := WeilDeligneTheory.F.Ex.uniq (WeilDeligneTheory.F.Ex.comp ht he) he''
  have a : (e.symm.trans e'').toRingHom = t := RingHom.ext fun a => by
    have h1 := RingHom.congr_fun c (e.symm a)
    have h2 : e.toRingHom (e.symm a) = a := e.apply_symm_apply a
    rw [RingHom.comp_apply] at h1
    exact h1.symm.trans (congrArg (fun z => t z) h2)
  show WeilDeligneTheory.F.Ex g (e.symm.trans e'').toRingHom
  rw [a]
  exact ht
theorem Ov_of_und_eq (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (e : und h w = v) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (incl h) v w :=
  (BaseChangeAndInduction.below_spec _ _).symm.trans (congrArg _ e)
theorem pull_pull_pull_eq_pull {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {u : AutomorphicTensorProduct.Pl k''} {x : AutomorphicTensorProduct.Pl K} (e₁ : (ptV k v).K ≃+* (ptV K x).K)
    (ew : (ptV k v).K ≃+* (ptV k' w).K) (ex : (ptV k' w).K ≃+* (ptV k'' u).K) (b : Cl (ptV k' w)) :
    pull e₁.toRingHom (pull (e₁.symm.trans (ew.trans ex)).toRingHom (pull ex.symm.toRingHom b)) = pull ew.toRingHom b := by
  rw [BaseChangeAndInduction.pull_pull, BaseChangeAndInduction.pull_pull]
  congr 1
  exact RingHom.ext fun a => by simp
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K]
theorem multiset_map_finset_sum₂ {ι α β : Type*} (T : Finset ι) (F : ι → Multiset α) (g : α → β) :
    (∑ i ∈ T, F i).map g = ∑ i ∈ T, (F i).map g := map_sum (Multiset.mapAddMonoidHom g) _ _
theorem exactInduction_of_weakInduction (H : LocalLanglandsInputs₂) (f0 : F0) (Cg : CyclicStepTranslation) (aa : AIa) (ss : AIs) [IsCMField k] [IsCMField K] (b : Base k) {h : k ≤ K}
    {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A) : ExactInductionAtSplit h B A := by
  intro v p hp
  obtain ⟨-, -, ⟨L, _, _, hKL, g⟩, -⟩ := f0 k b K h
  obtain ⟨k₁, _, _, s₁, σ, ξ, C, ok, dj, hB, -⟩ := AutomorphicTensorProduct.fl.quad k L {v} ∅ b.1 inferInstance g
  obtain ⟨s1, s2⟩ := hB _ (Finset.mem_singleton_self _)
  have _ : NumberField (K ⊔ k₁ : Fld) := { to_finiteDimensional := inferInstance }
  have _ : IsCMField (K ⊔ k₁ : Fld) := AutomorphicTensorProduct.isCMField_sup K k₁
  obtain ⟨Q, rfl, -⟩ := Cg k K L k₁ h 2 s₁ σ ξ C Nat.prime_two hKL g dj
  have hs : SplitIn Q.C.le v := s1
  have bk' := (f0 k b Q.k' Q.C.le).1
  have bK := (f0 k b K h).1
  have bK' := (f0 k b Q.K' (h.trans Q.D.le)).1
  obtain ⟨A₁, uA₁, b₁, x₁⟩ := H.I.bc k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr b.1 bk'.1 A uA
  obtain ⟨B₁, uB₁, b₂, x₂⟩ := H.I.bc K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bK'.1 B uB
  have W₁ := weakInduction_translate H.I f0 aa b Q uA uB uA₁ uB₁ W b₁ b₂
  obtain ⟨y, hy⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C.le v
  have hs' : SplitIn Q.C.le (und Q.C.le y) := by rw [hy]; exact hs
  obtain ⟨e₁, he₁⟩ := (((AutomorphicTensorProduct.places k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr v).2.2.2.2.2.1 y hy).2.2.2 hs).2
  have cc : (incl Q.h').comp (incl Q.C.le) = (incl Q.D.le).comp (incl h) := RingHom.ext fun _ => Subtype.ext rfl
  have under : ∀ x ∈ ov Q.h' y, und h (und Q.D.le x) = und Q.C.le y := fun x hx =>
    (und_und_comm Q x).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hx])
  have data : ∀ x ∈ ov Q.h' y, ∃ (ew : (ptV k v).K ≃+* (ptV K (und Q.D.le x)).K) (ex : (ptV K (und Q.D.le x)).K ≃+* (ptV Q.K' x).K),
      p (und Q.D.le x) = pull ew.toRingHom ∧ IsSplitCompletionIso (incl Q.D.le) (und Q.D.le x) x ex ∧
      IsSplitCompletionIso (incl Q.h') y x (e₁.symm.trans (ew.trans ex)) := by
    intro x hx
    have m := under x hx
    obtain ⟨sD, -⟩ := Q.pl y hs' _ m
    obtain ⟨ew, hew, hpw⟩ := hp _ (BaseChangeAndInduction.mem_placesOver₆.2 (m.trans hy))
    obtain ⟨ex, hex⟩ := (((AutomorphicTensorProduct.places K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr _).2.2.2.2.2.1 x rfl).2.2.2 sD).2
    refine ⟨ew, ex, hpw, hex, splE_cancel₂ (Ov_of_und_eq Q.h' (BaseChangeAndInduction.mem_placesOver₆.1 hx)) he₁ ?_⟩
    rw [cc]
    exact isSplitCompletionIso_comp hew hex
  have ex1 : ∀ x, ∃ q : Cl (ptV Q.K' x) → Cl (ptV Q.k' y), x ∈ ov Q.h' y →
      ∃ e, IsSplitCompletionIso (incl Q.h') y x e ∧ q = pull e.toRingHom := fun x => by
    by_cases m : x ∈ ov Q.h' y
    · obtain ⟨ew, ex, -, -, t⟩ := data x m
      exact ⟨_, fun _ => ⟨_, t, rfl⟩⟩
    · exact ⟨fun _ => ch 1, fun m' => absurd m' m⟩
  choose q hq using ex1
  have hy' : Hy := ⟨H.Z, H.I, galA, galB galA⟩
  have top := support_eq_sum_of_degree_one hy' H.rt q hq (ss Q.k' bk' Q.K' Q.h' B₁ A₁ y uB₁ uA₁ W₁ (s2 y hy))
  have e0 : isobaricSupport A v = (isobaricSupport A₁ y).map (pull e₁.toRingHom) := by
    rw [x₁ v y e₁ he₁, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun a _ => pull_symm' e₁ a).trans (Multiset.map_id _)).symm
  rw [e0, top, multiset_map_finset_sum₂]
  refine Finset.sum_bij (fun x _ => und Q.D.le x) ?_ ?_ ?_ ?_
  · exact fun x hx => BaseChangeAndInduction.mem_placesOver₆.2 ((under x hx).trans hy)
  · intro x₁' h₁ x₂' h₂ e
    obtain ⟨-, x₀, -, un⟩ := Q.pl y hs' _ (under x₁' h₁)
    exact (un x₁' ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₁, rfl⟩).trans (un x₂' ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₂, e.symm⟩).symm
  · intro w hw
    obtain ⟨-, x, ⟨a, c⟩, -⟩ := Q.pl y hs' w ((BaseChangeAndInduction.mem_placesOver₆.1 hw).trans hy.symm)
    exact ⟨x, BaseChangeAndInduction.mem_placesOver₆.2 a, c⟩
  · intro x hx
    obtain ⟨ew, ex, hpw, hex, t⟩ := data x hx
    obtain ⟨e, he, hqx⟩ := hq x hx
    rw [hqx, isSplitCompletionIso_unique he t, x₂ _ x ex hex, hpw, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => pull_pull_pull_eq_pull e₁ ew ex c
theorem exA (H : LocalLanglandsInputs₂) (f0 : F0) (_ : F1) (Cg : CyclicStepTranslation) (aa : AIa) (ss : AIs) : ExA :=
  fun _ _ _ b _ _ _ _ _ _ uB uA W => exactInduction_of_weakInduction H f0 Cg aa ss b uB uA W
end CMBaseChange
end
end

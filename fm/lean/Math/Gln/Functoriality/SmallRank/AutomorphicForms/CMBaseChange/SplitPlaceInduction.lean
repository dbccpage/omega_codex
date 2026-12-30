import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.BaseChangeCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
section
open NumberField Filter
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
theorem galB_holds : GaloisDeligneFactorProperties := galB galA
theorem fd_of_base (K : Fld) [NumberField K] [IsCMField K] (b : Base K) : PolarisedDeformation.Fd K := PolarisedDeformation.flMain.2.2.2.2.2.2.1 K b
theorem hy_of_LH (H : LocalLanglandsInputs₂) : Hy := ⟨H.Z, H.I, galA, galB_holds⟩
theorem splitPlace_real [IsCMField k] (H : LocalLanglandsInputs₂) (b : Base k) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Split (k := k) (PolarisedDeformation.pt k P hP).v)
    {T : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real T (RR F)) : wI (PolarisedDeformation.pt k P hP) T = RR F P := by
  have s := (PolarisedDeformation.ke.spl_iff k P hP).2 sp
  have a : wI (PolarisedDeformation.pt k P hP) T = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP T P hP) := rect.isobaricChar_eq_sum_isobaricSupport H.Z H.I.glob (recS galA) (PolarisedDeformation.pt k P hP) T
  have r : RR F P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP T P hP) :=
    (H.ri H.Z _ _ _ (H.pre k P hP) (H.spn k P hP (fd_of_base k b) s) (H.tot k P hP b s) _ (Sp.base _ ⟨T, F, R, rfl⟩)).2
  exact a.trans r.symm
theorem tst_real_family_at_split_place [IsCMField k] (H : LocalLanglandsInputs₂) (b : Base k) (sp : Split v) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have sp' : Split (k := k) (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v := by rwa [pt_v]
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (H.pre k _ _) (H.spn k _ _ (fd_of_base k b) ((PolarisedDeformation.ke.spl_iff k _ _).2 sp')) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (splitPlace_real H b _ sp' R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem tst_unit_isobaric_family (H : LocalLanglandsInputs₂) (v : AutomorphicTensorProduct.Pl k) : SeparatesCharacters (ptV k v) {τ | ∃ T, AutomorphicTensorProduct.Unit T ∧ τ = wV T v} := fun n n' θ θ' i i' e => by
  obtain ⟨P, S, -⟩ := recF galA galB_holds (recS galA) H.Z (ptV k v) _ (WeilDeligneTheory.F.psi_good _)
  obtain ⟨s, hs⟩ := H.Z (ptV k v)
  have one : ∀ a, Cu a → ∀ μ : Chr (ptV k v), Continuous μ →
      m1 _ (θ * wc (ptV k v) a * chQ _ μ) = m1 _ (θ' * wc (ptV k v) a * chQ _ μ) := fun a ha μ c => by
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨b, hb, db, -⟩ := AutomorphicTensorProduct.types k u (dm a) ha.pos
    obtain ⟨Q, uQ, -, -, z, R, hR, -⟩ := AutomorphicTensorProduct.supercuspidalGlobalisation_holds₂ k (dm a) u v b a hu hb db ha le_rfl
    have uπ : AutomorphicTensorProduct.Unit ({cf Q ha.pos} : Isob k) := fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact uQ
    have sI : isobaricSupport ({cf Q ha.pos} : Isob k) v = tw (nu _ z) a ::ₘ R := (BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅ _ v).trans hR
    have R0 : R = 0 := by
      have r := rk_supp (a := localComponentClass Q v) (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact ha.pos)
      rw [hR, rk_cons, rank_class_twist (nu_cont z), BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent] at r
      refine Multiset.eq_zero_of_forall_notMem fun d hd => ?_
      have cd : Cu d := BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport _ v d (sI ▸ Multiset.mem_cons_of_mem hd)
      have := Multiset.single_le_sum (s := R.map dm) (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem dm hd)
      have := cd.pos
      unfold rk at r
      omega
    have wq : wV ({cf Q ha.pos} : Isob k) v = wc (ptV k v) a * chQ (ptV k v) (nu (ptV k v) z) := by
      rw [wV_eq_Wc_supI (hy_of_LH H), sI, R0, ← continuous_galois_character_reciprocity.wc_twist H.Z hs ha (nu_cont z)]
      simp [continuous_galois_character_reciprocity.SupportCharacterSum]
    have q := e _ ⟨_, uπ, rfl⟩ (nu (ptV k v) (-z) * μ) ((nu_cont _).mul c)
    have ee : ∀ φ : G → ℂ, φ * wV ({cf Q ha.pos} : Isob k) v * chQ (ptV k v) (nu (ptV k v) (-z) * μ) = φ * wc (ptV k v) a * chQ _ μ := fun φ => by
      rw [wq, mul_assoc, mul_assoc, ← reciprocityChar_mul_of_continuous galA _ (nu_cont z), nu_sh', mul_assoc]
    rwa [ee, ee] at q
  refine virtualInductionSum_of_inputs.eq_of_pair galA P S i i' ?_
  rintro ⟨M, φ⟩ ⟨c, e'⟩ μ cμ
  obtain rfl : φ = continuous_galois_character_reciprocity.SupportCharacterSum _ M := e'
  change AllCuspidal M at c
  show m1 _ (θ * continuous_galois_character_reciprocity.SupportCharacterSum _ M * _) = m1 _ (θ' * continuous_galois_character_reciprocity.SupportCharacterSum _ M * _)
  induction M using Multiset.induction_on with
  | empty => simp [continuous_galois_character_reciprocity.SupportCharacterSum]
  | cons a M ih =>
    have ca := c a (Multiset.mem_cons_self _ _)
    have cM : AllCuspidal M := fun b m => c b (Multiset.mem_cons_of_mem m)
    have sp : ∀ {r : ℕ} {ϑ : G → ℂ}, IC (ptV k v) r ϑ → m1 (ptV k v) (ϑ * continuous_galois_character_reciprocity.SupportCharacterSum _ (a ::ₘ M) * chQ _ μ) =
        m1 _ (ϑ * wc (ptV k v) a * chQ _ μ) + m1 _ (ϑ * continuous_galois_character_reciprocity.SupportCharacterSum _ M * chQ _ μ) := fun j => by
      rw [← m1_add galA (isWeilChar_mul_of_properties galA (isWeilChar_mul_of_properties galA j (ic_of_irC_of_galA galA (continuous_galois_character_reciprocity.irC_wc H.Z hs ca))) (isWeilChar_reciprocityChar galA cμ))
        (isWeilChar_mul_of_properties galA (isWeilChar_mul_of_properties galA j (continuous_galois_character_reciprocity.ic_rk_Wc galA H.Z hs cM)) (isWeilChar_reciprocityChar galA cμ)), ← add_mul, ← mul_add]
      simp [continuous_galois_character_reciprocity.SupportCharacterSum]
    rw [sp i, sp i', one a ca μ cμ, ih cM]
theorem resC_resC_of_le {H₁ H₂ : Subgroup G} (l : H₁ ≤ H₂) (f : G → ℂ) : restrictConjCharacter H₁ 1 (restrictConjCharacter H₂ 1 f) = restrictConjCharacter H₁ 1 f := funext fun g => by
  by_cases hg : g ∈ H₁
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (H := H₂) (by simpa using l hg)]
    simp
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]
theorem aIs (H : LocalLanglandsInputs₂) (_ : F0) (a : AIa) (Lf : MonomialBaseChangeExists) (Sn : MonomialSeparatesWeilCharacters) : AIs := by
  intro k _ _ b K _ _ h B A v uB uA W sp
  refine localInduction_of_baseChange_restriction (hy_of_LH H) (Sn a k b v sp) ?_ uB uA W
  rintro _ ⟨c, T, mT, rfl⟩
  obtain ⟨T', F', bT, R', e'⟩ := Lf a k b K h c T mT
  obtain ⟨T₀, F₀, b₀, R₀, e₀⟩ := Lf a k b k le_rfl c T mT
  have uT : AutomorphicTensorProduct.Unit T := mT.2.1
  have eT : T₀ = T := H.I.smo _ _ _ R₀.1 uT (by
    filter_upwards [b₀] with x e
    rw [e, AutomorphicTensorProduct.placeUnder_refl₃, BaseChangeAndInduction.LocalBaseChange₃.fd_refl]
    simp)
  subst eT
  refine ⟨T₀, T', uT, R'.1, bT, rfl, fun w m => (baseChangeAtPlace_iff H.Z H.rt m (ptV K w).max (pt_v w) T₀ T').1 ?_⟩
  have uw := AutomorphicTensorProduct.mem_placesOver₅.1 m
  have s1 : Split (k := k) (PolarisedDeformation.pt k (ptV K w).P (ptV K w).max).v := by
    rwa [← PolarisedDeformation.ke.under_place_point_of_le k K _ _ h, pt_v, uw]
  have s2 : Split (k := K) (PolarisedDeformation.pt K (ptV K w).P (ptV K w).max).v := by
    rw [pt_v]; exact AutomorphicTensorProduct.split_of_split_placeBelow h w (uw ▸ sp)
  have le : WW K (ptV K w).P ≤ WW k (ptV K w).P :=
    (weil.sub (PolarisedDeformation.pt k _ (ptV K w).max) (PolarisedDeformation.pt K _ (ptV K w).max) ⟨h, rfl⟩).1.le.trans inf_le_left
  rw [BaseChangeAtPlace, splitPlace_real H (base_up h b) _ s2 R', splitPlace_real H b _ s1 R₀, e' _ (ptV K w).max, e₀ _ (ptV K w).max]
  exact (resC_resC_of_le le _).symm
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
theorem base_change_at_split_place (H : LocalLanglandsInputs₂) (a : AIa) (s : AIs) [IsCMField k] [IsCMField K] (b : Base k) (sp : Split v) (m : w ∈ ov h v)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') : BCw A A' v w := by
  refine localBaseChange_of_induction (hy_of_LH H) m (tst_real_family_at_split_place H (base_up h b) (AutomorphicTensorProduct.split_of_split_placeBelow h w (AutomorphicTensorProduct.mem_placesOver₅.1 m ▸ sp))) ?_ (fun B uB => ?_) uA uA' W
  · rintro _ ⟨T, F, R, rfl⟩
    exact ⟨T, R.1, rfl⟩
  · obtain ⟨C, uC, wC⟩ := a k b K h B uB
    exact ⟨C, uC, wC, s k b K h B C v uB uC wC sp⟩
theorem base_change_at_any_place (H : LocalLanglandsInputs₂) (f0 : F0) (Cg : CyclicStepTranslation) (a : AIa) (s : AIs) [IsCMField k] [IsCMField K] (b : Base k) (m : w ∈ ov h v)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') : BCw A A' v w := by
  obtain ⟨-, -, ⟨L, _, _, hKL, g⟩, -⟩ := f0 k b K h
  obtain ⟨k₁, _, _, s₁, σ, ξ, C, ok, dj, hB, -⟩ := AutomorphicTensorProduct.fl.quad k L {v} ∅ b.1 inferInstance g
  obtain ⟨s1, s2⟩ := hB _ (Finset.mem_singleton_self _)
  refine (baseChangeAtPlace_iff H.Z H.rt m (ptV K w).max (pt_v w) A A').1 ?_
  have ev : (PolarisedDeformation.pt k (ptV K w).P (ptV K w).max).v = v := by rw [← PolarisedDeformation.ke.under_place_point_of_le k K _ _ h, pt_v, AutomorphicTensorProduct.mem_placesOver₅.1 m]
  generalize (ptV K w).max = hP at ev ⊢
  generalize (ptV K w).P = P at hP ev ⊢
  have _ : NumberField (K ⊔ k₁ : Fld) := { to_finiteDimensional := inferInstance }
  have _ : IsCMField (K ⊔ k₁ : Fld) := AutomorphicTensorProduct.isCMField_sup K k₁
  obtain ⟨Q, rfl, e2⟩ := Cg k K L k₁ h 2 s₁ σ ξ C Nat.prime_two hKL g dj
  have bK := base_up h b
  have l : K ≤ Q.K' := Q.D.le
  have l₁ : Q.k' ≤ Q.K' := Q.h'
  have bQ := base_up l bK
  obtain ⟨A₁, u₁, b₁, x₁⟩ := H.I.bc k Q.k' 2 s₁ σ ξ C Nat.prime_two b.1 ok.1 A uA
  obtain ⟨A₂, u₂, b₂, x₂⟩ := H.I.bc K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bQ.1 A' uA'
  have b₃ : WBC l₁ A₁ A₂ := by
    filter_upwards [BaseChangeAndInduction.weakBaseChange_trans₃ W b₂, BaseChangeAndInduction.eventually_placeUnder (h := l₁) b₁] with x e1 e2
    have u : und (h.trans l) x = und C.le (und l₁ x) := BaseChangeAndInduction.placeUnder_trans₂ C.le l₁ x
    have f : fd (h.trans l) x = fd C.le (und l₁ x) * fd l₁ x := BaseChangeAndInduction.fd_trans C.le l₁ x
    rw [e1, e2, Multiset.map_map, u, f]
    congr 1; funext a; simp [pow_mul]
  have sp : Split (k := Q.k') (PolarisedDeformation.pt Q.k' P hP).v := s2 _ ((PolarisedDeformation.ke.under_place_point_of_le k Q.k' P hP C.le).trans ev)
  have top := (baseChangeAtPlace_iff H.Z H.rt (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le Q.k' _ P hP l₁)) hP rfl A₁ A₂).2
    (base_change_at_split_place H a s (base_up C.le b) sp (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le Q.k' _ P hP l₁)) u₁ u₂ b₃)
  have dl : AutomorphyLiftingStatement.loc k P ≤ Gal Q.k' := by simpa using (PolarisedDeformation.ke.splitIn_iff k Q.k' P hP C.le).1 (ev ▸ s1) 1 (one_mem _)
  have gs : ∀ g, g ∈ Gal K → g ∈ Gal Q.k' → g ∈ Gal Q.K' := fun g c d => by
    rw [e2]; exact (IntermediateField.fixingSubgroup_sup (K := K) (L := Q.k')).ge ⟨c, d⟩
  have d1 : (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt Q.k' P hP).D :=
    le_antisymm (fun g hg => ⟨hg.1, dl hg⟩) fun g hg => ⟨hg.1, Gal_anti C.le hg.2⟩
  have d2 : (PolarisedDeformation.pt K P hP).D = (PolarisedDeformation.pt Q.K' P hP).D :=
    le_antisymm (fun g hg => ⟨hg.1, gs g hg.2 (dl ⟨hg.1, Gal_anti h hg.2⟩)⟩) fun g hg => ⟨hg.1, Gal_anti l hg.2⟩
  have w2 := (ga.congr (y := PolarisedDeformation.pt K P hP) (y' := PolarisedDeformation.pt Q.K' P hP) rfl d2).1
  rw [BaseChangeAtPlace, H.ex (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt Q.K' P hP) ⟨l, rfl⟩ A' A₂ d2 x₂,
    H.ex (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt Q.k' P hP) ⟨C.le, rfl⟩ A A₁ d1 x₁, ← w2] at top
  exact top
theorem weakBaseChangeExactness_of_inputs (H : LocalLanglandsInputs₂) (f0 : F0) (_ : F1) (Cg : CyclicStepTranslation) (a : AIa) (s : AIs) : WeakBaseChangeExactness := by
  intro k _ _ b K _ _ h A A' uA uA' W
  refine ⟨fun P hP => ?_, fun v w m => base_change_at_any_place H f0 Cg a s b m uA uA' W⟩
  have m : (PolarisedDeformation.pt K P hP).v ∈ ov h (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP h)
  exact (baseChangeAtPlace_iff H.Z H.rt m hP rfl A A').2 (base_change_at_any_place H f0 Cg a s b m uA uA' W)
theorem induction_at_any_place (H : LocalLanglandsInputs₂) (bc : BCa) (x : WeakBaseChangeExactness) [IsCMField k] [IsCMField K] (b : Base k) (v : AutomorphicTensorProduct.Pl k) {A' : Isob K} {A : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h A' A) : AIv h A' A v := by
  refine localInduction_of_baseChange_restriction (hy_of_LH H) (tst_unit_isobaric_family H v) ?_ uA' uA W
  rintro _ ⟨T, u, rfl⟩
  obtain ⟨T', u', b'⟩ := bc k b K h T u
  exact ⟨T, T', u, u', b', rfl, fun w m => (x k b K h T T' u u' b').2 v w m⟩
theorem xA (H : LocalLanglandsInputs₂) (_ : F0) (bc : BCa) (x : WeakBaseChangeExactness) : WeakInductionExactness := by
  intro k _ _ b K _ _ h B A uB uA W v
  exact induction_at_any_place H bc x b v uB uA W
theorem x16 (a : WeakInductionExactness) (b : WeakBaseChangeExactness) : TotallyRealFunctoriality.CMExtensionIsobaricStatement := fun k _ _ bk K _ _ h A A' _ uA uA' =>
  ⟨fun W => (b k bk K h A A' uA uA' W).1, fun W => a k bk K h A' A uA' uA W⟩
end CMBaseChange
end
end

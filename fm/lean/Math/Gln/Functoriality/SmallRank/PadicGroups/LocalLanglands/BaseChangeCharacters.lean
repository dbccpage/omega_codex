import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.FormalProperties
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.TowerDescent
open NumberField Filter
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CharacterInduction
open iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
theorem wI_congr_place (P : Ideal Zb) (hP : P.IsMaximal) (v v' : AutomorphicTensorProduct.Pl k) (o o') (A : Isob k) :
    wI ⟨k, inferInstance, v, P, hP, o⟩ A = wI ⟨k, inferInstance, v', P, hP, o'⟩ A := by
  obtain rfl : v = v' := IsDedekindDomain.HeightOneSpectrum.ext (o.symm.trans o')
  rfl
theorem pt_v (v : AutomorphicTensorProduct.Pl k) : (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v = v := pg.place_point_of_placePoint v
theorem wI_pt_eq_wV (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) A = wV A v :=
  wI_congr_place _ _ _ _ _ _ A
theorem wI_smul_eq_resC_wV (Z : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) {s : G} (hs : s ∈ Gal k) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (e : Q = s • (ptV k v).P) : wI (PolarisedDeformation.pt k Q hQ) A = restrictConjCharacter (WW k Q) s (wV A v) :=
  (wI_congr_place Q hQ _ v _ ((Same.under ⟨s, hs, e⟩).symm.trans (ptV k v).ov) A).trans (ParameterRestrictionInduction₂.isobaricChar_smul_prime Z T (ptV k v) e hQ _ hs A)
def BaseChangeAtPlace (A : Isob k) (A' : Isob K) (Q : Ideal Zb) (hQ : Q.IsMaximal) : Prop :=
  wI (PolarisedDeformation.pt K Q hQ) A' = restrictConjCharacter (PolarisedDeformation.pt K Q hQ).W 1 (wI (PolarisedDeformation.pt k Q hQ) A)
theorem baseChangeAtPlace_iff (Z : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (m : w ∈ ov h v) {Q : Ideal Zb} (hQ : Q.IsMaximal) (e : (PolarisedDeformation.pt K Q hQ).v = w)
    (A : Isob k) (A' : Isob K) : BaseChangeAtPlace A A' Q hQ ↔ BCw A A' v w := by
  have o := pointOver_placeConjugator m
  have := (ptV K w).max
  obtain ⟨t, ht, eQ⟩ := trans_primes K (ptV K w).P Q ((ptV K w).ov.trans (congrArg (·.asIdeal) e).symm)
  have o' : WeilDeligneTheory.Ov (ptV K w) (PolarisedDeformation.pt K Q hQ) t := ⟨le_rfl, ht, eQ⟩
  have mW : ∀ g, g ∈ WW K Q ↔ t⁻¹ * g * t ∈ (ptV K w).W := fun g => o'.memW weil
  have le : WW K Q ≤ WW k Q := (weil.sub (PolarisedDeformation.pt k Q hQ) (PolarisedDeformation.pt K Q hQ) ⟨h, rfl⟩).1.le.trans inf_le_left
  have e1 := wI_smul_eq_resC_wV Z T A' w ht hQ eQ
  have e2 := wI_smul_eq_resC_wV Z T A v (mul_mem (Gal_anti h ht) o.mem) hQ (by rw [mul_smul, eQ]; exact congrArg (t • ·) o.eq)
  have key : ∀ g ∈ WW K Q, wI (PolarisedDeformation.pt K Q hQ) A' g = wV A' w (t⁻¹ * g * t) ∧
      restrictConjCharacter (PolarisedDeformation.pt K Q hQ).W 1 (wI (PolarisedDeformation.pt k Q hQ) A) g = restrictConjCharacter (ptV K w).W (sw v w) (wV A v) (t⁻¹ * g * t) := fun g hg => by
    refine ⟨by rw [e1, restrictConjCharacter_of_mem hg], ?_⟩
    rw [restrictConjCharacter_of_mem (H := (PolarisedDeformation.pt K Q hQ).W) hg, restrictConjCharacter_of_mem ((mW g).1 hg), e2, inv_one, one_mul, mul_one, restrictConjCharacter_of_mem (le hg)]
    simp only [mul_inv_rev, mul_assoc]
  refine ⟨fun b => funext fun g => ?_, fun b => funext fun g => ?_⟩
  · by_cases hg : g ∈ (ptV K w).W
    · have eg : t⁻¹ * (t * g * t⁻¹) * t = g := by group
      have k1 := key (t * g * t⁻¹) ((mW _).2 (by rwa [eg]))
      rw [eg] at k1
      rw [← k1.1, ← k1.2, b]
    · exact ((isWeilCharacter_iff.1 (isCharacter_isobaricParameter (ptV K w) A')).not_mem hg).trans (restrictConjCharacter_of_not_mem hg).symm
  · by_cases hg : g ∈ WW K Q
    · rw [(key g hg).1, (key g hg).2, b]
    · rw [restrictConjCharacter_of_not_mem (H := (PolarisedDeformation.pt K Q hQ).W) hg, (isWeilCharacter_iff.1 (isCharacter_isobaricParameter (PolarisedDeformation.pt K Q hQ) A')).not_mem hg]
structure GlobalBaseChangeHypotheses : Prop extends Hy where
  SpanMemReciprocity : SpanMemReciprocityFamily
  RT : ReciprocityTransport
  E : ExT
  pre : GlobalFamilyGammaProperty
  spn : GlobalFamilySpans
  tot : GlobalFamilyTotal
  res : MackeyRestriction
  fd : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K
  c : TensorProductLocalParameters.CMInductionBaseChangeExist
theorem base_up [IsCMField k] [IsCMField K] (h : k ≤ K) (b : Base k) : Base K := by
  obtain ⟨u, E, a, l, ⟨m, z, c1, c2, c3⟩, r⟩ := b
  exact ⟨AutomorphicTensorProduct.isUnramifiedCMField_mono h u, E, a, l.trans h, ⟨m, z, c1, h c2, c3⟩, r⟩
variable (H : GlobalBaseChangeHypotheses)
include H
theorem realization_isobaricParameter [IsCMField k] (b : Base k) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Split (k := k) (PolarisedDeformation.pt k P hP).v) {T : Isob k}
    {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real T (RR F)) : wI (PolarisedDeformation.pt k P hP) T = RR F P := by
  have s := (PolarisedDeformation.ke.spl_iff k P hP).2 sp
  have a : wI (PolarisedDeformation.pt k P hP) T = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP T P hP) := rect.isobaricChar_eq_sum_isobaricSupport H.Z H.I.glob (recS H.A) (PolarisedDeformation.pt k P hP) T
  have r : RR F P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP T P hP) :=
    (H.SpanMemReciprocity H.Z _ _ _ (H.pre k P hP) (H.spn k P hP (H.fd k b) s) (H.tot k P hP b s) _ (Sp.base _ ⟨T, F, R, rfl⟩)).2
  exact a.trans r.symm
theorem separatesCharacters_real_of_split [IsCMField k] (b : Base k) (sp : Split v) : SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have sp' : Split (k := k) (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v := by rwa [pt_v]
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair H.A (H.pre k _ _) (H.spn k _ _ (H.fd k b) ((PolarisedDeformation.ke.spl_iff k _ _).2 sp')) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (realization_isobaricParameter H b _ sp' R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem separatesCharacters_unitary (v : AutomorphicTensorProduct.Pl k) : SeparatesCharacters (ptV k v) {τ | ∃ T, AutomorphicTensorProduct.Unit T ∧ τ = wV T v} := fun n n' θ θ' i i' e => by
  obtain ⟨P, S, -⟩ := recF H.A H.B (recS H.A) H.Z (ptV k v) _ (WeilDeligneTheory.F.psi_good _)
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
      rw [wV_eq_Wc_supI H.toHy, sI, R0, ← continuous_galois_character_reciprocity.wc_twist H.Z hs ha (nu_cont z)]
      simp [continuous_galois_character_reciprocity.SupportCharacterSum]
    have q := e _ ⟨_, uπ, rfl⟩ (nu (ptV k v) (-z) * μ) ((nu_cont _).mul c)
    have ee : ∀ φ : G → ℂ, φ * wV ({cf Q ha.pos} : Isob k) v * chQ (ptV k v) (nu (ptV k v) (-z) * μ) = φ * wc (ptV k v) a * chQ _ μ := fun φ => by
      rw [wq, mul_assoc, mul_assoc, ← reciprocityChar_mul_of_continuous H.A _ (nu_cont z), nu_sh', mul_assoc]
    rwa [ee, ee] at q
  refine virtualInductionSum_of_inputs.eq_of_pair H.A P S i i' ?_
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
      rw [← m1_add H.A (isWeilChar_mul_of_properties H.A (isWeilChar_mul_of_properties H.A j (ic_of_irC_of_galA H.A (continuous_galois_character_reciprocity.irC_wc H.Z hs ca))) (isWeilChar_reciprocityChar H.A cμ))
        (isWeilChar_mul_of_properties H.A (isWeilChar_mul_of_properties H.A j (continuous_galois_character_reciprocity.ic_rk_Wc H.A H.Z hs cM)) (isWeilChar_reciprocityChar H.A cμ)), ← add_mul, ← mul_add]
      simp [continuous_galois_character_reciprocity.SupportCharacterSum]
    rw [sp i, sp i', one a ca μ cμ, ih cM]
variable [IsCMField k] [IsCMField K] (b : Base k)
include b
theorem localInduction_of_split (sp : Split v) {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h A' A) : AIv h A' A v := by
  refine localInduction_of_baseChange_restriction H.toHy (separatesCharacters_real_of_split H b sp) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨T', u', b', -⟩ := (H.c k b K h (AutomorphicTensorProduct.isUnramifiedCMField_mono h b.1)).2 T R.1
  obtain ⟨F', e⟩ := tg.res_F H.res h F
  refine ⟨T, T', R.1, u', b', rfl, fun w m => (baseChangeAtPlace_iff H.Z H.RT m (ptV K w).max (pt_v w) T T').1 ?_⟩
  have uw := AutomorphicTensorProduct.mem_placesOver₅.1 m
  have s1 : Split (k := k) (PolarisedDeformation.pt k (ptV K w).P (ptV K w).max).v := by
    rwa [← PolarisedDeformation.ke.under_place_point_of_le k K _ _ h, pt_v, uw]
  have s2 : Split (k := K) (PolarisedDeformation.pt K (ptV K w).P (ptV K w).max).v := by
    rw [pt_v]; exact AutomorphicTensorProduct.split_of_split_placeBelow h w (uw ▸ sp)
  rw [BaseChangeAtPlace, realization_isobaricParameter H (base_up h b) _ s2 (realises_restrict_of_weakBaseChange h b' u' R e), realization_isobaricParameter H b _ s1 R, e]
theorem baseChange_spl (sp : Split v) (m : w ∈ ov h v) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') :
    BCw A A' v w := by
  refine localBaseChange_of_induction H.toHy m (separatesCharacters_real_of_split H (base_up h b) (AutomorphicTensorProduct.split_of_split_placeBelow h w (AutomorphicTensorProduct.mem_placesOver₅.1 m ▸ sp))) ?_ (fun B uB => ?_) uA uA' W
  · rintro _ ⟨T, F, R, rfl⟩
    exact ⟨T, R.1, rfl⟩
  · obtain ⟨C, uC, wC, -⟩ := (H.c k b K h (AutomorphicTensorProduct.isUnramifiedCMField_mono h b.1)).1 B uB
    exact ⟨C, uC, wC, localInduction_of_split H b sp uB uC wC⟩
theorem localBaseChange_of_weakBaseChange (m : w ∈ ov h v) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') :
    BCw A A' v w := by
  have gal : GalOver k k := ⟨le_rfl, fun g hg x hx => (Gal k).mul_mem ((Gal k).mul_mem hg hx) ((Gal k).inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, C, ok, -, hB, -⟩ := AutomorphicTensorProduct.fl.quad k k {v} ∅ b.1 inferInstance gal
  obtain ⟨s1, s2⟩ := hB _ (Finset.mem_singleton_self _)
  refine (baseChangeAtPlace_iff H.Z H.RT m (ptV K w).max (pt_v w) A A').1 ?_
  have ev : (PolarisedDeformation.pt k (ptV K w).P (ptV K w).max).v = v := by rw [← PolarisedDeformation.ke.under_place_point_of_le k K _ _ h, pt_v, AutomorphicTensorProduct.mem_placesOver₅.1 m]
  generalize (ptV K w).max = hP at ev ⊢
  generalize (ptV K w).P = P at hP ev ⊢
  have _ : NumberField (K ⊔ k₁ : Fld) := { to_finiteDimensional := inferInstance }
  have _ : IsCMField (K ⊔ k₁ : Fld) := AutomorphicTensorProduct.isCMField_sup K k₁
  have bK := base_up h b
  have l : K ≤ K ⊔ k₁ := le_sup_left
  have l₁ : k₁ ≤ K ⊔ k₁ := le_sup_right
  obtain ⟨A₁, u₁, b₁, x₁⟩ := (H.c k b k₁ C.le ok.1).2 A uA
  obtain ⟨A₂, u₂, b₂, x₂⟩ := (H.c K bK (K ⊔ k₁) l (AutomorphicTensorProduct.isUnramifiedCMField_mono l bK.1)).2 A' uA'
  obtain ⟨A₃, u₃, b₃, -⟩ := (H.c k₁ (base_up C.le b) (K ⊔ k₁) l₁ (AutomorphicTensorProduct.isUnramifiedCMField_mono l bK.1)).2 A₁ u₁
  obtain rfl : A₂ = A₃ := H.I.smo _ _ _ u₂ u₃ (by
    filter_upwards [BaseChangeAndInduction.weakBaseChange_trans₃ W b₂, BaseChangeAndInduction.weakBaseChange_trans₃ b₁ b₃] with w e1 e2 using e1.trans e2.symm)
  have sp : Split (k := k₁) (PolarisedDeformation.pt k₁ P hP).v := s2 _ ((PolarisedDeformation.ke.under_place_point_of_le k k₁ P hP C.le).trans ev)
  have top := (baseChangeAtPlace_iff H.Z H.RT (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k₁ _ P hP l₁)) hP rfl A₁ A₂).2
    (baseChange_spl H (base_up C.le b) sp (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k₁ _ P hP l₁)) u₁ u₂ b₃)
  have dl : AutomorphyLiftingStatement.loc k P ≤ Gal k₁ := by simpa using (PolarisedDeformation.ke.splitIn_iff k k₁ P hP C.le).1 (ev ▸ s1) 1 (one_mem _)
  have d1 : (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt k₁ P hP).D :=
    le_antisymm (fun g hg => ⟨hg.1, dl hg⟩) fun g hg => ⟨hg.1, Gal_anti C.le hg.2⟩
  have d2 : (PolarisedDeformation.pt K P hP).D = (PolarisedDeformation.pt (K ⊔ k₁) P hP).D :=
    le_antisymm (fun g hg => ⟨hg.1, (IntermediateField.fixingSubgroup_sup (K := K) (L := k₁)).ge ⟨hg.2, dl ⟨hg.1, Gal_anti h hg.2⟩⟩⟩)
      fun g hg => ⟨hg.1, Gal_anti l hg.2⟩
  have w2 := (ga.congr (y := PolarisedDeformation.pt K P hP) (y' := PolarisedDeformation.pt (K ⊔ k₁) P hP) rfl d2).1
  rw [BaseChangeAtPlace, H.E (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt (K ⊔ k₁) P hP) ⟨l, rfl⟩ A' A₂ d2 x₂,
    H.E (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k₁ P hP) ⟨C.le, rfl⟩ A A₁ d1 x₁, ← w2] at top
  exact top
theorem localInduction_of_isWeakInduction (v : AutomorphicTensorProduct.Pl k) {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h A' A) : AIv h A' A v := by
  refine localInduction_of_baseChange_restriction H.toHy (separatesCharacters_unitary H v) ?_ uA' uA W
  rintro _ ⟨T, u, rfl⟩
  obtain ⟨T', u', b', -⟩ := (H.c k b K h (AutomorphicTensorProduct.isUnramifiedCMField_mono h b.1)).2 T u
  exact ⟨T, T', u, u', b', rfl, fun w m => localBaseChange_of_weakBaseChange H b m u u' b'⟩
omit H b in
theorem chP_sum {x : Pt} {ι : Type} (S : Finset ι) (φ : ι → Par x) : chP x (∑ i ∈ S, φ i) = ∑ i ∈ S, chP x (φ i) := by
  induction S using Finset.induction_on with
  | empty => simp [chP]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, recs.paramChar_add, ih]
end CharacterInduction
open CharacterInduction in
theorem bcG (Z : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (RI : SpanMemReciprocityFamily) (RT : ReciprocityTransport) (E : ExT) (hP : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal)
    (hR : MackeyRestriction) (hFl : PolarisedDeformation.K.Fl) (X : ExP) (U : UnitaryCuspidalParameters) : BcG := by
  intro c k _ _ b K _ _ h _ S S' u u'
  have H : GlobalBaseChangeHypotheses := ⟨⟨Z, I, A, B⟩, RI, RT, E, hP, hS, hT, hR, hFl.2.2.2.2.2.2.1, c⟩
  refine ⟨fun W v w o => ?_, fun W v => ?_⟩
  · refine ParameterRestrictionInduction₂.par_eq X (ParameterRestrictionInduction₂.smooth_parI U Z u' w) (ParameterRestrictionInduction₂.smooth_parameter_restrict (ParameterRestrictionInduction₂.smooth_parI U Z u v)) ?_
    rw [ParameterRestrictionInduction₂.paramChar_restrict_of_over (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o)]
    exact localBaseChange_of_weakBaseChange H b (CharacterInduction.ovF.1 o) u u' W
  · have e : (finite_placeLiesOver h v).toFinset = ov h v := by ext w; simp [CharacterInduction.ovF]
    refine ParameterRestrictionInduction₂.par_eq X (ParameterRestrictionInduction₂.smooth_parI U Z u v) (fun a m => ?_) ?_
    · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 m
      exact ParameterRestrictionInduction₂.smooth_parameter_induce (ParameterRestrictionInduction₂.smooth_parI U Z u' w) a m
    · rw [indFin, e, chP_sum, Finset.sum_congr rfl fun w m => ParameterRestrictionInduction₂.paramChar_induced (pointOver_placeConjugator m) _]
      exact localInduction_of_isWeakInduction H b v u' u W
end LocalLanglandsCorrespondence

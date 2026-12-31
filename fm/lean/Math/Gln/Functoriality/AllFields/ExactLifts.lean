import Gln.Functoriality.Bridges.Part01
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FunctorialityAllFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
def Ind : Prop := ForallFieldExtensions fun k K _ _ h => ∀ b : CF K, b.f.Unitary → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {b} A
def UnitaryWeakBaseChange : Prop := ForallFieldExtensions fun k K _ _ h => ∀ a : CF k, a.f.Unitary → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A'
def HeckeCharacterInduction (k : Fld) [NumberField k] : Prop := ∀ c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k, ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction c.le (CMBaseChange.heckeCharIsobaric c.χ) A
def FiniteOrderCharacterInduction (k : Fld) [NumberField k] : Prop :=
  ∀ c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k, IsOfFinOrder c.χ.χ → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction c.le (CMBaseChange.heckeCharIsobaric c.χ) A
def Spn (k : Fld) [NumberField k] : Prop := ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)
namespace X
variable {k K : Fld} [NumberField k] [NumberField K]
theorem heckeCharacterInduction_of_ind (i : Ind) (k : Fld) [NumberField k] : HeckeCharacterInduction k := fun c =>
  i k c.K c.le (cf c.χ.cusp one_pos) ((Hecke.unitary_iff _).2 c.u)
theorem finiteOrderCharacterInduction_of_hecke (i : HeckeCharacterInduction k) : FiniteOrderCharacterInduction k := fun c _ => i c
theorem aiS (h : k ≤ K) (i : ∀ b : CF K, b.f.Unitary → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {b} A) (B : Isob K) (u : AutomorphicTensorProduct.Unit B) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => absurd m (Multiset.notMem_zero _), BaseChangeAndInduction.TwistActionPoleCount.isWeakInduction_zero h⟩
  | cons b B ih =>
    obtain ⟨A, uA, w⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    obtain ⟨C, uC, wC⟩ := i b (u b (Multiset.mem_cons_self _ _))
    refine ⟨C + A, fun π m => (Multiset.mem_add.1 m).elim (uC π) (uA π), ?_⟩
    rw [← Multiset.singleton_add]
    exact ((BaseChangeAndInduction.Main.wOps k K h C A {b} B).1 wC).1 w
theorem bcS (h : k ≤ K) (b : ∀ a : CF k, a.f.Unitary → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A') (A : Isob k) (u : AutomorphicTensorProduct.Unit A) :
    ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => absurd m (Multiset.notMem_zero _), BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_zero₃ h⟩
  | cons a A ih =>
    obtain ⟨A', uA, w⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    obtain ⟨C, uC, wC⟩ := b a (u a (Multiset.mem_cons_self _ _))
    refine ⟨C + A', fun π m => (Multiset.mem_add.1 m).elim (uC π) (uA π), ?_⟩
    rw [← Multiset.singleton_add]
    exact ((BaseChangeAndInduction.Main.wOps k K h {a} A C A').2 wC).1 w
section span
open LocalLanglandsCorrespondence (Sp sP RR hq)
open LocalLanglandsCorrespondence.gg InducedMonomialMatrices
theorem real_of_isWeakInduction (I : AutomorphicTensorProduct.In) (c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction c.le (CMBaseChange.heckeCharIsobaric c.χ) A) : LocalLanglandsCorrespondence.Real A (RR {c}) := by
  have e : c.R = RR {c} := funext fun P => SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton c P
  exact e ▸ LocalLanglandsCorrespondence.real_of_weakAutInduction I LocalLanglandsCorrespondence.M.me c u W
theorem span (I : AutomorphicTensorProduct.In) (i : FiniteOrderCharacterInduction k) : Spn k := by
  intro P hP
  refine LocalLanglandsCorrespondence.spanL LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.M.is _ _ _ (LocalLanglandsCorrespondence.M.pg I k P hP) ?_
  intro y θ₀ n le ic npos hn
  obtain ⟨K, M, hK, hM, ss, hD⟩ := SolubleTowers.N.globL k P hP y le
  have fM : FiniteDimensional ℚ M := ss.2.1
  have fK : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion hM).injective
  have : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨eW, eI⟩ := LocalLanglandsCorrespondence.ga.congr (y := y) (y' := PolarisedDeformation.pt K P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  obtain ⟨ξ, fξ, uξ, lξ⟩ := SolubleTowers.xH K (BaseChangeAndInduction.ov hK (PolarisedDeformation.pt k P hP).v) (ch1 (vp K P hP) χ₀) fun w _ => continuous_and_isOfFinOrder_ch1 c₀ f₀ w
  have e₀ : und hK (vp K P hP) = (PolarisedDeformation.pt k P hP).v := PolarisedDeformation.ke.under_place_point_of_le k K P hP hK
  have hξ : ∀ w, und hK w = (PolarisedDeformation.pt k P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1 := fun w a b =>
    (lξ w (AutomorphicTensorProduct.mem_placesOver₅.2 a)).trans (ch1_ne _ b)
  have hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ (AutomorphicTensorProduct.mem_placesOver₅.2 e₀)).trans (ch1_self _ _))
  rw [eW]
  have uo : UH (Hecke.one K) := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u₂ : UH ((Hecke.one K).mul ξ) := LocalLanglandsCorrespondence.mr.unitary_hecke_mul uo uξ
  obtain ⟨A₁, v₁, W₁⟩ := i ⟨K, hK, Hecke.one K, uo⟩ IsOfFinOrder.one
  obtain ⟨A₂, v₂, W₂⟩ := i ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ (by
    have : ((Hecke.one K).mul ξ).χ = ξ.χ := MonoidHom.ext fun a => one_mul (ξ.χ a)
    show IsOfFinOrder ((Hecke.one K).mul ξ).χ
    rw [this]; exact fξ.1)
  have e : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P) =
      LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, Hecke.one K, uo⟩ P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P * hq ξ P) :=
    (LocalLanglandsCorrespondence.M.ml k ⟨K, hK, Hecke.one K, uo⟩ P hP).2 ξ u₂ hξ
  have t₁ : hq (Hecke.one K) P = WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP]; exact (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1
  have t₂ : hq (Hecke.one K) P * hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, hqξ, ← ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.1 1 χ₀ continuous_const).2.1]
    exact congrArg _ (MonoidHom.ext fun b => one_mul _)
  rw [t₂, t₁, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, Hecke.one K, uo⟩] at e
  exact fin2 (real_of_isWeakInduction I _ v₂ W₂) (real_of_isWeakInduction I _ v₁ W₁) hP e
end span
section lifts
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.t3s LocalLanglandsCorrespondence.CharacterInduction
variable (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists)
include I
theorem mono (i : HeckeCharacterInduction k) (F : Multiset (UnitaryHeckeCharacterOver k)) : ∃ T : Isob k, Real T (RR F) :=
  CMBaseChange.exists_realizes_multiset_sum F fun c _ => by
    obtain ⟨A, u, W⟩ := i c
    exact ⟨A, LocalLanglandsCorrespondence.real_of_weakAutInduction I LocalLanglandsCorrespondence.M.me c u W⟩
include Z
theorem testElement (s : Spn k) (v : AutomorphicTensorProduct.Pl k) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} :=
    fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (M.pg I k _ _) (s _ _) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (AdmissibleField.TensorSphericalPlaces.weilCharacter_eq_of_realizes I Z (recSp Z) s _ R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem local_induction_of_weak_induction (s : Spn k) (i : HeckeCharacterInduction K) (l : k ≤ K) (v : AutomorphicTensorProduct.Pl k) {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A)
    (W : IsWeakAutomorphicInduction l A' A) : AIv l A' A v := by
  refine localInduction_of_baseChange_restriction ⟨Z, I, galA, M.gb⟩ (testElement I Z s v) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨F', e⟩ := tg.res_F M.mr l F
  obtain ⟨T', R'⟩ := mono I i F'
  refine ⟨T, T', R.1, R'.1, CMBaseChange.weakBaseChange_of_realizes_res l R R' e, rfl, fun w m => (baseChangeAtPlace_iff Z ExactTensorProducts.rt m (ptV K w).max (pt_v w) T T').1 ?_⟩
  rw [BaseChangeAtPlace, AdmissibleField.TensorSphericalPlaces.weilCharacter_eq_of_realizes I Z (recSp Z) (span I (finiteOrderCharacterInduction_of_hecke i)) _ R', AdmissibleField.TensorSphericalPlaces.weilCharacter_eq_of_realizes I Z (recSp Z) s _ R, e]
theorem isExactInduction_of_weak (s : Spn k) (i : HeckeCharacterInduction K) (l : k ≤ K) {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A)
    (W : IsWeakAutomorphicInduction l A' A) : IsExactInduction k A' A :=
  ⟨uA, DeepCharacterCandidates.ind_w (wsA I Z) syA l fun v => local_induction_of_weak_induction I Z s i l v uA' uA W⟩
theorem bcw (s : Spn k) (i : HeckeCharacterInduction K) (l : k ≤ K) (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC l A A') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl K) (m : w ∈ ov l v) :
    BCw A A' v w :=
  localBaseChange_of_induction ⟨Z, I, galA, M.gb⟩ m (testElement I Z (span I (finiteOrderCharacterInduction_of_hecke i)) _) (by rintro _ ⟨T, F, R, rfl⟩; exact ⟨T, R.1, rfl⟩) (fun B uB => by
    obtain ⟨C, uC, wC⟩ := ai B uB
    exact ⟨C, uC, wC, local_induction_of_weak_induction I Z s i l _ uB uC wC⟩) uA uA' W
theorem xbc (s : Spn k) (i : HeckeCharacterInduction K) (l : k ≤ K) (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC l A A') : IsExactBaseChange₂ K A A' :=
  ⟨uA', DeepCharacterCandidates.res_w fun P hP => (baseChangeAtPlace_iff Z ExactTensorProducts.rt (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)) hP rfl A A').2
    (bcw I Z s i l ai uA uA' W _ _ (AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)))⟩
end lifts
end X
variable (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists)
include I
theorem spanAll (i : Ind) (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP) :=
  X.span I (X.finiteOrderCharacterInduction_of_hecke (X.heckeCharacterInduction_of_ind i k)) P hP
include Z
theorem xAll (i : Ind) : ForallFieldExtensions fun k K _ _ h => ∀ (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
    (WBC h A A' → IsExactBaseChange₂ K A A') ∧ (IsWeakAutomorphicInduction h A' A → IsExactInduction k A' A) := fun k K _ _ h A A' u u' =>
  ⟨X.xbc I Z (spanAll I i k) (X.heckeCharacterInduction_of_ind i K) h (X.aiS h (i k K h)) u u', X.isExactInduction_of_weak I Z (spanAll I i k) (X.heckeCharacterInduction_of_ind i K) h u' u⟩
theorem automorphic_induction_exact_all_fields_of_ind (i : Ind) : ForallFieldExtensions fun k K _ _ _ => AIx k K := fun k K _ _ h B u => by
  obtain ⟨A, uA, W⟩ := X.aiS h (i k K h) B u
  exact ⟨A, (xAll I Z i k K h A B uA u).2 W⟩
theorem trAll (i : Ind) (b : UnitaryWeakBaseChange) : ForallFieldExtensions fun k K _ _ _ => AIx k K ∧ BCx k K := fun k K _ _ h =>
  ⟨automorphic_induction_exact_all_fields_of_ind I Z i k K h, fun A u => by
    obtain ⟨A', uA, W⟩ := X.bcS h (b k K h) A u
    exact ⟨A', (xAll I Z i k K h A A' u uA).1 W⟩⟩
theorem acAll (i : Ind) (b : UnitaryWeakBaseChange) : Cyc fun k k' _ _ _ _ _ _ C => UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le ∧ UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C := by
  intro k K _ _ d s σ η C hd
  have H : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨Z, I, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.M.gb⟩
  have u1 : ∀ {E : Fld} [NumberField E] (a : CF E), a.f.Unitary → AutomorphicTensorProduct.Unit ({a} : Isob E) := fun a u π m => by
    rw [Multiset.mem_singleton.1 m]; exact u
  have ai : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le := fun y u => by
    obtain ⟨A, uA, W⟩ := i k K C.le y u
    exact ⟨A, uA, W, fun v p hp => CMBaseChange.support_eq_sum_of_degree_one H ExactTensorProducts.rt p hp (X.local_induction_of_weak_induction I Z (spanAll I i k) (X.heckeCharacterInduction_of_ind i K) C.le v (u1 y u) uA W)⟩
  have bc : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le := fun a u => by
    obtain ⟨A', uA, W⟩ := b k K C.le a u
    exact ⟨A', uA, W, CMBaseChange.exact_baseChange_of_restriction H ExactTensorProducts.rt
      (X.bcw I Z (spanAll I i k) (X.heckeCharacterInduction_of_ind i K) C.le (X.aiS C.le (i k K C.le)) (u1 a u) uA W)⟩
  exact ⟨ai, bc, BaseChangeAndInduction.Main.f33 k K d s σ η C hd ai bc⟩
end FunctorialityAllFields

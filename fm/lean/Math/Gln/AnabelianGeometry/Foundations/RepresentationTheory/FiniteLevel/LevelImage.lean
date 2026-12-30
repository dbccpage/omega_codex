import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.IdempotentWord
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CommutatorReduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] {j : Fin X.J}
  {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}

def LevelImageSubmodule (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) {n : ℕ}
    (E' : Submodule (WittRingOfSource X om) (Fin n → Fin D.r → WittRingOfSource X om)) : Submodule (Wkk X om κ) (Fin n → Mt.A κ) where
  carrier := {m | ∃ m0 ∈ E', m = fun c => HzkBlvRedD_t D κ (m0 c)}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, E'.add_mem ha hb, by funext c; simp [map_add]⟩
  zero_mem' := ⟨0, E'.zero_mem, by funext c; simp⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨c' • a, E'.smul_mem c' ha, by funext d; simp [levelReduction_smul]⟩

theorem wordCharacter_flatten_eq_one (g : G) (vs : List (List (LetterTuple X))) (h : ∀ v ∈ vs, wordCharacterProduct ch g v = 1) :
    wordCharacterProduct ch g vs.flatten = 1 := by
  induction vs with
  | nil => simp [wordCharacterProduct]
  | cons a vs ih =>
    rw [List.flatten_cons, chw_append_eq_mul, h a (by simp), ih (fun v hv => h v (by simp [hv])), one_mul]

theorem wordOperator_flatten_apply_idempotent (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hee : D.e.mul D.e = D.e) (w : List (LetterTuple X))
    (κ : ℕ) (hwv : ∀ x : Mv.L κ, Mv.ModelWordOperator κ (w.map (prj X j)) x = (D.e.TargetEndomorphism j κ x : Mv.A κ))
    (vs : List (List (LetterTuple X))) (h : ∀ v ∈ vs, v.map (prj X j) = w.map (prj X j)) (x : Mv.L κ) :
    Mv.ModelWordOperator κ (vs.flatten.map (prj X j)) (D.e.TargetEndomorphism j κ x : Mv.A κ) = (D.e.TargetEndomorphism j κ x : Mv.A κ) := by
  have he : D.e.TargetEndomorphism j κ * D.e.TargetEndomorphism j κ = D.e.TargetEndomorphism j κ := congrArg (fun B => B.TargetEndomorphism j κ) hee
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [List.flatten_cons, List.map_append, wordOperator_append, Module.End.mul_apply, h a (by simp), hwv,
      ← Module.End.mul_apply, he]
    exact ih (fun v hv => h v (by simp [hv]))

theorem levelImageSubmodule_stable [Fintype G] (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom)
    (hMd : Md.IsNonemptyWordModel) (hMu : Mu.IsNonemptyWordModel) (hMt : Mt.IsNonemptyWordModel) (hMv : Mv.IsNonemptyWordModel)
    (hk : IsLocalIntegralPadicSubring (TeichmullerWittSubring X.k om (qq X))) (h0 : IsLocalIntegralPadicSubring W0)
    (hc1 : ∀ i j, Continuous fun h => D.Rt (D.ia h) i j)
    (hc2 : ∀ i j, Continuous fun h => (D.pi h : Matrix (Fin 2) (Fin 2) W0) i j)
    (hc3 : ∀ g, Continuous fun h => ((D.chM g (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om))
    (hq : 2 ≤ qq X) (hsym : Sym (qq X) Mt G ac ch) (hblm : SymmetricModelLevelStatement X om Mt G ac ch (Slj X j) j)
    {n : ℕ} (hn : 1 ≤ n) (E' : Submodule (WittRingOfSource X om) (Fin n → Fin D.r → WittRingOfSource X om))
    (hE'K : ∀ h : D.HH, D.pi h = 1 → (∀ g, D.chM g (D.ia h) = 1) →
        ∀ m ∈ E', (fun c => (D.Rt (D.ia h)).mulVec (m c)) ∈ E') (κ : ℕ) (hκ : 1 ≤ κ) :
    ∃ Iκ : Set (G → Fin n → WittRingOfSource X om),
      (∀ i ∈ Iκ, ∀ x ∈ N0M D.Rt, ∃ e ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om,
          repSumAction D.ρ i x = e + (p : WittRingOfSource X om) ^ κ • z) ∧
      ∀ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G),
          (∀ i ∈ Iκ, ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) G, ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om, monoidAlgebraMatrixAction D.ρ ph m = (p : WittRingOfSource X om) ^ κ₁ • z := by
  have hD' := hD
  obtain ⟨h1, h2, h3, -, -, -, -, -, -, -, -, h12, -, -, h15, h16, -⟩ := hD'
  obtain ⟨w1, hw1, hb⟩ := hblm
  obtain ⟨n1, hn1⟩ := hb κ hκ
  obtain ⟨κ', hk6⟩ := cornerData_exists_congruence_level_approximation D hk h0 hc1 hc2 hc3 κ
  obtain ⟨w, hwS, hwi, hwl, hwc, hwt, hwv⟩ :=
    exists_long_word_isInfix_characters_eq_one D hD hMd hMu hMt hMv hk h0 hc1 hc2 hq hsym.2.1 w1 hw1 (max κ κ') n1
  have hwt' := hwt κ (le_max_left _ _)
  have hwv' := hwv κ' (le_max_right _ _)
  have hfix : ∀ m ∈ LevelImageSubmodule D κ E', ∀ c, Mt.ModelWordOperator κ w (m c) = m c := by
    rintro _ ⟨m0, -, rfl⟩ c
    exact levelFixedSubmodule_fix D hD κ w hwt' (m0 c)
  have hstab : ∀ vs : List (List (LetterTuple X)), (∀ v ∈ vs, (∀ d ∈ v, d ∈ Slj X j) ∧
      v.map (prj X j) = w.map (prj X j) ∧ ∀ g, wordCharacterProduct ch g v = 1) →
      ∀ m ∈ LevelImageSubmodule D κ E', (fun c => Mt.ModelWordOperator κ w (Mt.ModelWordOperator κ vs.flatten (m c))) ∈ LevelImageSubmodule D κ E' := by
    rintro vs hvs _ ⟨m0, hm0, rfl⟩
    have hvS : ∀ d ∈ vs.flatten, d ∈ Slj X j := fun d hd => by
      obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
      exact (hvs l hl).1 d hdl
    have hvc : ∀ g, wordCharacterProduct ch g vs.flatten = 1 := fun g =>
      wordCharacter_flatten_eq_one g vs (fun v hv => (hvs v hv).2.2 g)
    obtain ⟨hv, hhv⟩ := h12 _ (isInJointWordClosure_mul_jointFamilyOfWord_mul ch la _ hMd.2.1 hMu.2.1 hMt.2.1 hMv.2.1 D.e h1 vs.flatten hvS)
      (jointEndomorphismFamily_under_mul_mul D.e _ h2)
    have he : D.e.TargetEndomorphism j κ' * D.e.TargetEndomorphism j κ' = D.e.TargetEndomorphism j κ' := congrArg (fun B => B.TargetEndomorphism j κ') h2
    have hBv : (D.real (D.ia hv)).TargetEndomorphism j κ' = D.e.TargetEndomorphism j κ' := by
      rw [hhv]
      refine LinearMap.ext fun y => ?_
      have hr : WordOperatorRestrict Mv hMv.2.1 κ' (vs.flatten.map (prj X j)) (D.e.TargetEndomorphism j κ' y) = D.e.TargetEndomorphism j κ' y :=
        Subtype.ext (wordOperator_flatten_apply_idempotent D h2 w κ' hwv' vs (fun v hv => (hvs v hv).2.1) y)
      show D.e.TargetEndomorphism j κ' (WordOperatorRestrict Mv hMv.2.1 κ' _ (D.e.TargetEndomorphism j κ' y)) = D.e.TargetEndomorphism j κ' y
      rw [hr]
      exact LinearMap.congr_fun he y
    have hid : IdempotentCornerMaps.cornerMap Mv κ' (D.e.TargetEndomorphism j κ') (D.e.TargetEndomorphism j κ') (D.e.TargetEndomorphism j κ') = LinearMap.id := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      obtain ⟨x, x0, rfl⟩ := x
      show D.e.TargetEndomorphism j κ' (D.e.TargetEndomorphism j κ' (D.e.TargetEndomorphism j κ' x0)) = D.e.TargetEndomorphism j κ' x0
      have hee : ∀ z, D.e.TargetEndomorphism j κ' (D.e.TargetEndomorphism j κ' z) = D.e.TargetEndomorphism j κ' z := fun z => LinearMap.congr_fun he z
      rw [hee, hee]
    have hm := h15 hv κ'
    rw [hBv, hid, LinearMap.toMatrix_id] at hm
    have hcong : IsCongruentOneModPow (p := p) κ' (GroupTargetMatrixHom D hv) := by
      rw [isCongruentOneModPow_iff]
      intro a b
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      have := congrFun (congrFun hm a) b
      rw [Matrix.map_apply] at this
      simp only [GroupTargetMatrixHom, MonoidHom.comp_apply, Units.coeHom_apply, Matrix.sub_apply, map_sub, ← this]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    have hchv : ∀ g, D.chM g (D.ia hv) = 1 := fun g => by
      rw [h16, hhv]
      show D.e.cg g * wordCharacterProduct ch g vs.flatten * D.e.cg g = 1
      rw [h3, hvc, one_mul, one_mul]
    obtain ⟨h', hp', hc', M, hM⟩ := hk6 hv hcong hchv
    refine ⟨fun c => (D.Rt (D.ia h')).mulVec (m0 c), hE'K h' hp' hc' m0 hm0, funext fun c => ?_⟩
    have hBt : (D.real (D.ia hv)).Bt κ (HzkBlvRedD_L D κ (m0 c)) =
        D.e.Bt κ (WordOperatorRestrict Mt hMt.2.1 κ vs.flatten (HzkBlvRedD_L D κ (m0 c))) := by
      rw [hhv]
      show D.e.Bt κ (WordOperatorRestrict Mt hMt.2.1 κ _ (D.e.Bt κ (HzkBlvRedD_L D κ (m0 c)))) = _
      rw [levelReductionAction_levelThetaFixedPoints D hD]
    have hRt : D.Rt (D.ia hv) = D.Rt (D.ia h') + (p : WittRingOfSource X om) ^ κ • M := by rw [← hM]; abel
    show Mt.ModelWordOperator κ w (Mt.ModelWordOperator κ vs.flatten (HzkBlvRedD_t D κ (m0 c))) = HzkBlvRedD_t D κ ((D.Rt (D.ia h')).mulVec (m0 c))
    rw [← levelReduction_coe D κ (m0 c), ← wordOperatorRestrict_apply Mt hMt.2.1 κ vs.flatten, hwt', ← hBt,
      levelReduction_Rt D hD, levelReduction_coe, hRt, Matrix.add_mulVec, map_add, Matrix.smul_mulVec,
      levelReduction_smul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul, add_zero]
  obtain ⟨Is, hIa, hIb⟩ := hn1 w hwS hwi hwl hwc n hn (LevelImageSubmodule D κ E') hfix hstab
  refine ⟨Is, fun i hi x hx => ?_, fun κ₁ hκ₁ ph hph m hm => ?_⟩
  · have := hIa i hi (HzkBlvRedD_t D κ x) (levelFixedSubmodule_fix D hD κ w hwt' x) (mem_span_wordOperator_perm_sub D hD κ w hwt' x hx)
    rw [← levelReductionAction_galoisSumAction D hD] at this
    obtain ⟨m0, hm0, heq⟩ := this
    have : ∀ c, ∃ z, repSumAction D.ρ i x c = m0 c + (p : WittRingOfSource X om) ^ κ • z := fun c =>
      levelReduction_eq D κ _ _ (congrFun heq c)
    choose z hz using this
    exact ⟨m0, hm0, z, funext fun c => by rw [hz c]; rfl⟩
  · obtain ⟨z, hz⟩ := hIb κ₁ hκ₁ ph hph _ ⟨m, hm, rfl⟩
    rw [← levelReductionAction_monoidAlgebraMatrixAction D hD] at hz
    have : ∀ c, ∃ y', monoidAlgebraMatrixAction D.ρ ph m c = (p : WittRingOfSource X om) ^ κ₁ • y' := fun c =>
      exists_eq_p_pow_smul_of_reduction_eq D hD hMt κ κ₁ hκ₁ _ (z c) (congrFun hz c)
    choose y' hy' using this
    exact ⟨y', funext fun c => by rw [hy' c]; rfl⟩

end

end Hzk
end G
end PadicSections

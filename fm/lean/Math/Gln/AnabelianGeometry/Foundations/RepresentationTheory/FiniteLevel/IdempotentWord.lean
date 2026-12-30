import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.ReducedBasis
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.JointFamilyOfWord
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem coe_pow_apply_eq_of_coe_apply_eq {W : Type} [CommRing W] {pW : W} {Sg : Type} (M : Model W pW Sg) (κ : ℕ)
    (a : M.L κ →ₗ[PowerQuotientRing W pW κ] M.L κ) (T : Module.End (PowerQuotientRing W pW κ) (M.A κ))
    (ha : ∀ x, (a x : M.A κ) = T x) (N : ℕ) : ∀ x, ((a ^ N) x : M.A κ) = (T ^ N) x := by
  induction N with
  | zero => intro x; rfl
  | succ N ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, ha]

theorem forall_mem_flatten_replicate {α : Type} (w' : List α) (N : ℕ) (P : α → Prop) (h : ∀ d ∈ w', P d) :
    ∀ d ∈ (List.replicate N w').flatten, P d := by
  intro d hd
  obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
  rw [List.eq_of_mem_replicate hl] at hdl
  exact h d hdl

theorem length_flatten_replicate_eq_mul {α : Type} (w' : List α) (N : ℕ) :
    ((List.replicate N w').flatten).length = N * w'.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] {j : Fin X.J}

def GroupCoverMatrixHom (D : CornerMonoidData X om Md Mu Mt Mv G PP j) : D.HH →* Matrix (Fin D.r) (Fin D.r) (WittRingOfSource X om) :=
  D.Rt.comp D.ia

def GroupTargetMatrixHom (D : CornerMonoidData X om Md Mu Mt Mv G PP j) : D.HH →* Matrix (Fin 2) (Fin 2) W0 :=
  (Units.coeHom _).comp D.pi

theorem cornerData_exists_congruence_level_approximation (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hk : IsLocalIntegralPadicSubring (TeichmullerWittSubring X.k om (qq X)))
    (h0 : IsLocalIntegralPadicSubring W0) (hc1 : ∀ i j, Continuous fun h => D.Rt (D.ia h) i j)
    (hc2 : ∀ i j, Continuous fun h => (D.pi h : Matrix (Fin 2) (Fin 2) W0) i j)
    (hc3 : ∀ g, Continuous fun h => ((D.chM g (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) (κ : ℕ) :
    ∃ κ', ∀ h, IsCongruentOneModPow (p := p) κ' (GroupTargetMatrixHom D h) → (∀ g, D.chM g (D.ia h) = 1) →
      ∃ h', D.pi h' = 1 ∧ (∀ g, D.chM g (D.ia h') = 1) ∧
        ∃ M, D.Rt (D.ia h) - D.Rt (D.ia h') = (p : WittRingOfSource X om) ^ κ • M := by
  obtain ⟨κ', H⟩ := exists_congruence_level_approximation hk h0 (GroupCoverMatrixHom D) (GroupTargetMatrixHom D)
    (fun g h => ((D.chM g (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) hc1 hc2 hc3 κ
  refine ⟨κ', fun h hc hg => ?_⟩
  obtain ⟨h', hp, hg', M, hM⟩ := H h hc (fun g => by simp only [hg g, Units.val_one])
  exact ⟨h', Units.ext hp, fun g => Units.ext (hg' g), M, hM⟩

theorem realization_pow_components {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (a : D.HH) (κ : ℕ) (N : ℕ) :
    (D.real (D.ia (a ^ (N + 1)))).Bt κ = (D.real (D.ia a)).Bt κ ^ (N + 1) ∧
      (D.real (D.ia (a ^ (N + 1)))).TargetEndomorphism j κ = (D.real (D.ia a)).TargetEndomorphism j κ ^ (N + 1) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hD
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ a (N + 1), map_mul, h8]
    exact ⟨by rw [pow_succ _ (N + 1), ← ih.1]; rfl, by rw [pow_succ _ (N + 1), ← ih.2]; rfl⟩

theorem exists_long_word_isInfix_characters_eq_one {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom)
    (hMd : Md.IsNonemptyWordModel) (hMu : Mu.IsNonemptyWordModel) (hMt : Mt.IsNonemptyWordModel) (hMv : Mv.IsNonemptyWordModel)
    (hk : IsLocalIntegralPadicSubring (TeichmullerWittSubring X.k om (qq X))) (h0 : IsLocalIntegralPadicSubring W0)
    (hc1 : ∀ i j, Continuous fun h => D.Rt (D.ia h) i j)
    (hc2 : ∀ i j, Continuous fun h => (D.pi h : Matrix (Fin 2) (Fin 2) W0) i j)
    (hq : 2 ≤ qq X) (hch : ∀ g d, ch g d ^ (qq X - 1) = 1)
    (w1 : List (LetterTuple X)) (hw1 : ∀ d ∈ w1, d ∈ Slj X j) (K n1 : ℕ) :
    ∃ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Slj X j) ∧ w1.IsInfix w ∧ n1 ≤ w.length ∧ (∀ g, wordCharacterProduct ch g w = 1) ∧
      (∀ κ ≤ K, ∀ x : Mt.L κ, Mt.ModelWordOperator κ w x = (D.e.Bt κ x : Mt.A κ)) ∧
      ∀ κ ≤ K, ∀ x : Mv.L κ, Mv.ModelWordOperator κ (w.map (prj X j)) x = (D.e.TargetEndomorphism j κ x : Mv.A κ) := by
  have hD' := hD
  obtain ⟨h1, h2, h3, -, -, -, -, -, -, -, -, h12, -⟩ := hD'
  obtain ⟨a1, ha1⟩ := h12 _ (isInJointWordClosure_mul_jointFamilyOfWord_mul ch la _ hMd.2.1 hMu.2.1 hMt.2.1 hMv.2.1 D.e h1 w1 hw1)
    (jointEndomorphismFamily_under_mul_mul D.e _ h2)
  let U := RepCongruenceSubgroup (p := p) (GroupCoverMatrixHom D) K ⊓ RepCongruenceSubgroup (p := p) (GroupTargetMatrixHom D) K
  have hUo : IsOpen (U : Set D.HH) := by
    rw [Subgroup.coe_inf]
    exact (isOpen_setOf_isCongruentOneModPow hk _ hc1 K).inter (isOpen_setOf_isCongruentOneModPow h0 _ hc2 K)
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_dvd_pow_mem_open_normal_subgroup U hUo ((n1 + 1) * (qq X - 1)) a1
  have hq1 : 1 ≤ qq X - 1 := by omega
  have hN0 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hN1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨w0, hw0ne, hw0S, hw0g, -, hw0l⟩ := h1 K
  obtain ⟨⟨Mt', hMt'⟩, ⟨Mv', hMv'⟩⟩ := hN3
  refine ⟨(List.replicate (N' + 1) (w0 ++ (w1 ++ w0))).flatten, ?_, ?_, ?_, fun g => ?_, fun κ hκ x => ?_,
    fun κ hκ x => ?_⟩
  · refine forall_mem_flatten_replicate _ _ _ fun d hd => ?_
    simp only [List.mem_append] at hd
    rcases hd with h | h | h
    · exact hw0S d h
    · exact hw1 d h
    · exact hw0S d h
  · rw [List.replicate_succ, List.flatten_cons]
    refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
    rw [← List.append_assoc]
    exact List.infix_append w0 w1 w0
  · rw [length_flatten_replicate_eq_mul]
    have : 1 ≤ (w0 ++ (w1 ++ w0)).length := by
      rw [List.length_append]; have := List.length_pos_of_ne_nil hw0ne; omega
    have : n1 ≤ N' + 1 := le_trans (le_trans (Nat.le_succ n1) (Nat.le_mul_of_pos_right _ hq1)) hN1
    nlinarith
  · rw [chw_flatten_replicate, chw_append_eq_mul, chw_append_eq_mul, ← hw0g g, h3 g, one_mul, mul_one]
    obtain ⟨t, ht⟩ := hN2
    rw [ht, mul_comm (n1 + 1), mul_assoc, pow_mul, chw_pow_eq_one ch g w1 _ (hch g), one_pow]
  · have hB : ∀ y : Mt.L κ, ((D.real (D.ia a1)).Bt κ y : Mt.A κ) = Mt.ModelWordOperator κ (w0 ++ (w1 ++ w0)) y := by
      rw [ha1]
      exact mul_apply_eq_wordOperator_append Mt κ _ _ _ _ (mul_apply_eq_wordOperator_append Mt κ _ _ _ _ (hw0l κ hκ).2.2.1 (fun y => rfl))
        (hw0l κ hκ).2.2.1
    rw [wordOperator_flatten_replicate, ← coe_pow_apply_eq_of_coe_apply_eq Mt κ _ _ hB, ← (realization_pow_components D hD a1 κ N').1,
      cover_component_eq_idempotent_of_congr_one D hD K κ hκ _ Mt' hMt']
  · have hB : ∀ y : Mv.L κ, ((D.real (D.ia a1)).TargetEndomorphism j κ y : Mv.A κ) = Mv.ModelWordOperator κ ((w0 ++ (w1 ++ w0)).map (prj X j)) y := by
      rw [ha1, List.map_append, List.map_append]
      exact mul_apply_eq_wordOperator_append Mv κ _ _ _ _ (mul_apply_eq_wordOperator_append Mv κ _ _ _ _ ((hw0l κ hκ).2.2.2 j) (fun y => rfl))
        ((hw0l κ hκ).2.2.2 j)
    rw [List.map_flatten, List.map_replicate, wordOperator_flatten_replicate, ← coe_pow_apply_eq_of_coe_apply_eq Mv κ _ _ hB,
      ← (realization_pow_components D hD a1 κ N').2, target_component_eq_idempotent_of_congr_one D hD K κ hκ _ Mv' hMv']

end

end Hzk
end G
end PadicSections

import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Relation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Components
open MeasureTheory Filter Topology Nil Submodule

variable {p : ℕ} [Fact p.Prime] {U ι κ : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype κ]
  {h : U → Qbar} {σ : Embedding} {S : Finset (Curvature p U)} {a b : Curvature p U → ℂ} {ω : Curvature p U}

theorem isNil_sum_mul {X : ι → U → ℂ} (hX : ∀ l, IsNil p (X l)) (s : Finset ι) (c : ι → ℂ) :
    IsNil p fun y => ∑ l ∈ s, c l * X l y :=
  .sum fun l _ => (isNilsequence_const _).isNil.mul (hX l)

theorem component_sum_mul {X : ι → U → ℂ} (hX : ∀ l, IsNil p (X l)) (s : Finset ι) (c : ι → ℂ)
    (ω : Curvature p U) (y : U) :
    component ω (fun y => ∑ l ∈ s, c l * X l y) y = ∑ l ∈ s, c l * component ω (X l) y := by
  rw [(IsComponent.sum fun l _ => ((isNilsequence_const (c l)).isNil.mul (hX l)).isComponent ω).eq]
  exact Finset.sum_congr rfl fun l _ => by
    rw [component_mul (isNilsequence_const _) (hX l).isAlmostNil, sub_zero]

abbrev part (h : U → Qbar) (σ : Embedding) (ω : Curvature p U) : U → ℂ := component ω fun y => σ (h y)

def combination (h : U → Qbar) (σ : Embedding) (S : Finset (Curvature p U)) (a : Curvature p U → ℂ) :
    U → ℂ := fun y => ∑ ω ∈ S, a ω * part h σ ω y

theorem isNil_combination : IsNil p (combination h σ S a) :=
  isNil_sum_mul (fun ω => (isNilsequence_component ω _).isNil) S a

theorem component_combination (hω : ω ∈ S) (y : U) :
    component ω (combination h σ S a) y = a ω * part h σ ω y := by
  have hn (η : Curvature p U) := isNilsequence_component η fun y => σ (h y)
  refine (component_sum_mul (fun η => (hn η).isNil) S a ω y).trans ?_
  rw [Finset.sum_eq_single_of_mem ω hω fun η _ h => by simp [(hn η).component_of_ne h.symm],
    (hn ω).component_self]

theorem eq_of_combination_eq (hω : ω ∈ S) (h0 : part h σ ω ≠ 0)
    (e : combination h σ S a = combination h σ S b) : a ω = b ω :=
  let ⟨y, hy⟩ := Function.ne_iff.1 h0
  mul_right_cancel₀ hy (by rw [← component_combination hω, e, component_combination hω])

theorem mem_span_part {F : U → ℂ} : F ∈ span ℂ (part h σ '' (S : Set (Curvature p U))) ↔
    ∃ a, combination h σ S a = F := by
  simp [mem_span_image_finset_iff_exists_fun', funext_iff, combination]

theorem finrank_span_image {v : Curvature p U → U → ℂ} (hv : LinearIndepOn ℂ v S) :
    Module.finrank ℂ (span ℂ (v '' S)) = S.card := by
  rw [Set.image_eq_range, finrank_span_eq_card hv]
  simp

theorem card_le_of_expansion (hS : ∀ ω ∈ S, part h σ ω ≠ 0) {C₀ : U → ℂ} {C : κ → U → ℂ}
    (h0 : ∀ᶠ y in conull U, C₀ y ≠ 0) {b : Curvature p U → κ → ℂ}
    (hC : ∀ ω y, C₀ y * part h σ ω y = ∑ l, b ω l * C l y) :
    S.card ≤ Fintype.card κ ∧ (Fintype.card κ ≤ S.card → ∃ X : κ → U → ℂ, (∀ l, IsNil p (X l)) ∧
      (∀ l y, C l y = C₀ y * X l y) ∧
        span ℂ (Set.range X) = span ℂ (part h σ '' (S : Set (Curvature p U)))) := by
  let v (ω : Curvature p U) (y : U) := C₀ y * part h σ ω y
  have hv (a : Curvature p U → ℂ) (y) : (∑ ω ∈ S, a ω • v ω) y = C₀ y * combination h σ S a y := by
    simp [v, combination, Finset.mul_sum, mul_left_comm]
  have hrank := finrank_span_image (v := v) <| linearIndepOn_finset_iffₛ.2 fun a b e ω hω =>
    eq_of_combination_eq hω (hS ω hω) <|
      eq_of_mul_eq_mul isNil_combination isNil_combination h0 fun y => by rw [← hv, e, hv]
  have hle : span ℂ (v '' S) ≤ span ℂ (Set.range C) :=
    span_le.2 <| Set.image_subset_iff.2 fun ω _ => (mem_span_range_iff_exists_fun ℂ).2
      ⟨b ω, funext fun y => by simp [v, hC]⟩
  have := Module.Finite.span_of_finite ℂ (Set.finite_range C)
  refine ⟨hrank.ge.trans ((finrank_mono hle).trans (finrank_range_le_card C)), fun hn => ?_⟩
  have := eq_of_le_of_finrank_le hle ((finrank_range_le_card C).trans (hn.trans hrank.ge))
  choose a ha using fun l => (mem_span_image_finset_iff_exists_fun' ℂ).1 (this.ge (subset_span ⟨l, rfl⟩))
  have ha (l y) : C l y = C₀ y * combination h σ S (a l) y := by rw [← ha, hv]
  refine ⟨_, fun _ => isNil_combination, ha, span_eq_span
    (Set.range_subset_iff.2 fun l => mem_span_part.2 ⟨_, rfl⟩)
    (Set.image_subset_iff.2 fun ω _ => (mem_span_range_iff_exists_fun ℂ).2 ⟨b ω, ?_⟩)⟩
  rw [Finset.sum_fn]
  exact eq_of_mul_eq_mul (isNil_sum_mul (fun _ => isNil_combination) _ _)
    (isNilsequence_component ω _).isNil h0 fun y => by simp [hC, ha, Finset.mul_sum, mul_left_comm]

theorem hasNilLimit_sum_part (hσ : IsAlmostNil p fun y => σ (h y)) (hS : ∀ ω, ω ∈ S ↔ part h σ ω ≠ 0) :
    HasNilLimit p σ h fun y => ∑ ω ∈ S, part h σ ω y :=
  have h0 (ω) (hω : ω ∉ S) : (component ω fun y => σ (h y)) = 0 := not_not.1 ((hS ω).not.1 hω)
  (hasNilLimit_nilPart hσ).congr fun y =>
    (hσ.hasSum_component (summable_of_ne_finset_zero (s := S) fun ω hω => by
      simp [h0 ω hω, Nil.supNorm]) y).unique (hasSum_sum_of_ne_finset_zero fun ω hω => congrFun (h0 ω hω) y)

structure IsBasisAt (h : U → Qbar) (ξ : κ → U → Qbar) (σ : Embedding) (S : Finset (Curvature p U))
    (X : κ → U → ℂ) : Prop where
  isAlmostNil : IsAlmostNil p fun y => σ (h y)
  mem_iff : ∀ ω, ω ∈ S ↔ part h σ ω ≠ 0
  card_eq : S.card = Fintype.card κ
  hasNilLimit : ∀ l, HasNilLimit p σ (ξ l) (X l)
  span_eq : span ℂ (Set.range X) = span ℂ (part h σ '' (S : Set (Curvature p U)))

namespace IsBasisAt
variable {ξ : κ → U → Qbar} {X : κ → U → ℂ} (hX : IsBasisAt h ξ σ S X)
include hX

theorem isNil (l : κ) : IsNil p (X l) := (hX.hasNilLimit l).1

theorem hasNilLimit_sum : HasNilLimit p σ h fun y => ∑ ω ∈ S, part h σ ω y :=
  hasNilLimit_sum_part hX.isAlmostNil hX.mem_iff

theorem eq_of_sum_eq {b c : κ → ℂ} (e : ∀ y, ∑ l, b l * X l y = ∑ l, c l * X l y) : b = c := by
  have : LinearIndependent ℂ X := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hX.span_eq, finrank_span_image, hX.card_eq]
    exact linearIndepOn_finset_iffₛ.2 fun a b e ω hω => eq_of_combination_eq hω ((hX.mem_iff ω).1 hω) <| by
      simpa [funext_iff, combination] using e
  exact funext (Fintype.linearIndependent_iffₛ.1 this b c (by simpa [funext_iff]))

theorem exists_eq_part (hω : ω ∈ S) : ∃ b : κ → ℂ, ∀ y, ∑ l, b l * X l y = part h σ ω y := by
  simpa [mem_span_range_iff_exists_fun, funext_iff] using hX.span_eq.ge (subset_span ⟨ω, hω, rfl⟩)

theorem eq_sum_component (l : κ) (y : U) : X l y = ∑ ω ∈ S, component ω (X l) y := by
  obtain ⟨a, ha⟩ := mem_span_part.1 (hX.span_eq.le (subset_span ⟨l, rfl⟩))
  exact ha ▸ Finset.sum_congr rfl fun ω hω => (component_combination hω y).symm

theorem eq_zero_of_component {y : U} (hy : ∀ ω ∈ S, part h σ ω y ≠ 0) {c : κ → ℂ}
    (hc : ∀ ω : Curvature p U, ∑ l, c l * component ω (X l) y = 0) : c = 0 := by
  obtain ⟨a, ha⟩ := (mem_span_part (F := fun y => ∑ l, c l * X l y)).1 <| hX.span_eq.le <|
    (mem_span_range_iff_exists_fun ℂ).2 ⟨c, Finset.sum_fn _ _⟩
  refine hX.eq_of_sum_eq fun z => (congrFun ha z).symm.trans <|
    (Finset.sum_eq_zero fun ω hω => mul_eq_zero_of_left ?_ _).trans (by simp)
  rw [← mul_eq_zero_iff_right (hy ω hω), ← component_combination hω, ha, component_sum_mul hX.isNil, hc]

end IsBasisAt

variable [FiniteDimensional ℚ_[p] U]

theorem exists_card_le (hh : IsMoment p h) {m : ℕ} (hr : HasRelation (fun _ : Fin (m + 1) => h) id) :
    ∃ (κ : Type) (_ : Fintype κ) (ξ : κ → U → Qbar), Fintype.card κ ≤ m ∧ (∀ l, IsFraction p (ξ l)) ∧
      ∀ᵐ σ, ∀ S : Finset (Curvature p U), (∀ ω ∈ S, part h σ ω ≠ 0) → S.card ≤ Fintype.card κ ∧
        (Fintype.card κ ≤ S.card → ∃ X : κ → U → ℂ, (∀ l, HasNilLimit p σ (ξ l) (X l)) ∧
          span ℂ (Set.range X) = span ℂ (part h σ '' (S : Set (Curvature p U)))) := by
  obtain ⟨L, ⟨k, hk⟩, hL⟩ := hr.exists_expansion (fun _ => hh.isFraction)
    (hh.ae_isAlmostNil.mono fun _ hσ => ⟨_, fun _ => hasNilLimit_nilPart hσ⟩).frequently
  obtain ⟨s, c, -, hc, h0, he⟩ := hL k hk (fun l => if l = k then 1 else 0) (ite_eq_left rfl)
  refine ⟨L.erase k, inferInstance, _, ?_, fun l => (hc l).div (hc k), ?_⟩
  · rw [Fintype.card_coe]
    simpa [Nat.lt_succ_iff] using Finset.card_lt_univ_of_notMem (L.notMem_erase k)
  filter_upwards [hh.ae_isAlmostNil, (hc k).ae_limit_ne_zero h0, (hc k).ae_hasNilLimit_div h0]
    with σ hσ h0 hdiv S hS
  obtain ⟨C, hC, he⟩ := he σ _ fun _ => hasNilLimit_nilPart hσ
  simp only [component_nilPart hσ] at he
  refine (card_le_of_expansion (C := fun l : L.erase k => C l) (b := fun ω l => -part h σ ω (s l)) hS
    (h0 _ (hC k).2) fun ω y => ?_).imp_right fun h hn => (h hn).imp fun X ⟨hX, e, hs⟩ =>
      ⟨fun l => hdiv (hX l) (hC k) ((hC l).congr (e l)), hs⟩
  rw [he, ← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [Finset.ne_of_mem_erase l.2, mul_comm]

theorem exists_isBasisAt (hh : IsMoment p h) : ∃ (κ : Type) (_ : Fintype κ) (ξ : κ → U → Qbar),
    (∀ l, IsFraction p (ξ l)) ∧ ∀ᵐ σ, ∃ (S : Finset (Curvature p U)) (X : κ → U → ℂ), IsBasisAt h ξ σ S X := by
  classical
  obtain ⟨κ, hκ, ξ, hm, hξ, hσ⟩ := exists_card_le hh (Nat.find_spec hh.exists_hasRelation)
  refine ⟨κ, hκ, ξ, hξ, ?_⟩
  filter_upwards [hσ, hh.ae_isAlmostNil, ae_all_iff.2 fun k => eventually_imp_distrib_left.2
    fun hk : k < Fintype.card κ => not_frequently.1 <| mt (hasRelation_of_card_lt (fun _ => hh.isFraction) id)
      (Nat.find_min hh.exists_hasRelation (hk.trans_le hm))] with σ hle hσ hmin
  obtain ⟨S, hS⟩ : ∃ S : Finset (Curvature p U), ∀ ω, ω ∈ S ↔ part h σ ω ≠ 0 :=
    Set.Finite.exists_finset (s := {ω | part h σ ω ≠ 0}) <| Set.not_infinite.1 fun hi =>
      let ⟨S, hS, e⟩ := hi.exists_subset_card_eq (Fintype.card κ + 1)
      Nat.not_succ_le_self _ (e.ge.trans (hle S hS).1)
  have hge := not_lt.1 fun hk => hmin S.card hk ⟨S, fun ω _ => part h σ ω, by simp,
    fun ω _ _ => isNilsequence_component ω _, fun _ => hasNilLimit_sum_part hσ hS⟩
  obtain ⟨hle, hX⟩ := hle S fun ω => (hS ω).1
  exact ⟨S, (hX hge).imp fun X hX => ⟨hσ, hS, hle.antisymm hge, hX.1, hX.2⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Components

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ValuesAtPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] {ι : k →+* C} {t : Ω}
theorem pj_top_of_linear_relation_values (Y : Set (ValuationSubring Ω)) (J : ValuationSubring Ω → Submodule C (Fin 2 → C)) (f : Fin 2 → Ω) (hf : ∀ j, f j ∈ k⟮t⟯)
    (hs : ∀ (s : Ω ≃ₐ[k⟮t⟯] Ω) (V : ValuationSubring Ω) (g : Ω), vl ι g (s • V) = vl ι (s⁻¹ g) V)
    (h : ∀ V ∈ Y, (∀ j, f j ∈ V ∧ ‖vl ι (f j) V‖ ≤ 1) ∧ (∃ j, 1 ≤ ‖vl ι (f j) V‖) ∧ ∀ v, v ∈ J V ↔ vl ι (f 0) V * v 0 + vl ι (f 1) V * v 1 = 0) :
    IsStableMatrixKernel (⊤ : OpenSubgroup (Ω ≃ₐ[k⟮t⟯] Ω)).toSubgroup J Y (Rb ι Y) := by
  have b : ∀ j, IsNormBoundedOn (vl ι (f j)) Y := fun j => ⟨1, fun V m => ((h V m).1 j).2⟩
  refine ⟨1, fun V => Matrix.of fun _ j => vl ι (f j) V, 1, one_pos, fun _ j => b j, fun V m => ⟨?_, fun s _ => ⟨1, ?_⟩, fun v => ?_⟩, ?_⟩
  · obtain ⟨j, o⟩ := (h V m).2.1; exact ⟨0, j, o⟩
  · ext i j
    have : s⁻¹ (f j) = f j := (s⁻¹).commutes ⟨f j, hf j⟩
    simp only [Matrix.of_apply, one_smul, hs, this]
  · rw [(h V m).2.2]
    simp [funext_iff, Matrix.mulVec, dotProduct]
  · intro E _ _ _ _ _ ξ ξ' _ _ e i j i' l
    have q : ∀ j, ξ (vl ι (f j)) = ξ' (vl ι (f j)) := fun j => e _ ⟨f j, rfl, fun V m => ((h V m).1 j).1, b j⟩
    change ξ (vl ι (f j)) * ξ' (vl ι (f l)) = ξ (vl ι (f l)) * ξ' (vl ι (f j))
    rw [q, q, mul_comm]
theorem mem_span_singleton_one_iff_mul_eq (τ : C) (v : Fin 2 → C) : v ∈ C ∙ ![1, τ] ↔ τ * v 0 = v 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [mul_comm]
  · intro o; exact ⟨v 0, by ext i; fin_cases i <;> simp [← o, mul_comm]⟩
end
theorem lineThroughOneTExample_of_valuesAtPlaces : ValuesAtPlaces → LineThroughOneTExample := by
  intro P p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B d tr
  obtain ⟨a, b, -, c, -⟩ := P p C hp k Ω ι t B d tr
  have T := IntermediateField.mem_adjoin_simple_self k t
  refine ⟨⟨{closedBall 0 ‖(1 : C)‖}, fun W m => ?_, fun x m => ⟨_, Finset.mem_singleton_self _, m⟩⟩, ⊤, ?_⟩
  · rw [Finset.mem_singleton.1 m]
    refine ⟨isClosedDiscsLessOpenDiscs_closedBall _ one_ne_zero, ⊤, pj_top_of_linear_relation_values _ _ ![t, -1] (fun j => by fin_cases j <;> simp [T]) (fun s V g => ((c s V).2.2.2 g).2) fun V m => ?_⟩
    obtain ⟨φ, h⟩ := exists_readsValuesAtPlace (a V m.1.1) (b V m.1.1)
    have l : ‖vl ι t V‖ ≤ 1 := by simpa using m.2
    refine ⟨fun j => by fin_cases j <;> simp [m.1.2.1, l, readsValuesAtPlace_neg_one h], ⟨1, by simp [readsValuesAtPlace_neg_one h]⟩, fun v => ?_⟩
    rw [mem_span_singleton_one_iff_mul_eq]; simp [readsValuesAtPlace_neg_one h, add_neg_eq_zero]
  · refine pj_top_of_linear_relation_values _ _ ![-1, t⁻¹] (fun j => by fin_cases j <;> simp [T]) (fun s V g => ((c s V).2.2.2 g).2) fun V m => ?_
    obtain ⟨φ, h⟩ := exists_readsValuesAtPlace (a V m.1.1) (b V m.1.1)
    have l : 1 ≤ ‖vl ι t V‖ := by simpa using m.2
    have n : vl ι t V ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
    have t0 : t ≠ 0 := fun o => n (by rw [o, readsValuesAtPlace_zero h])
    have i : t⁻¹ ∈ V := by
      by_contra o
      refine n ((b V m.1.1 t 0 ?_).2.trans (map_zero ι))
      rw [← V.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 (by simpa using t0))] at o
      simpa using o
    have e : vl ι t⁻¹ V = (vl ι t V)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← placeValue_mul_of_readsValuesAtPlace h m.1.2.1 i, mul_inv_cancel₀ t0, placeValue_one_of_readsValuesAtPlace h])
    refine ⟨fun j => by fin_cases j <;> simp [i, e, inv_le_one_of_one_le₀ l, readsValuesAtPlace_neg_one h], ⟨0, by simp [readsValuesAtPlace_neg_one h]⟩, fun v => ?_⟩
    rw [mem_span_singleton_one_iff_mul_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, readsValuesAtPlace_neg_one h, e]
    constructor
    · intro o; rw [← o]; field_simp; ring
    · intro o; field_simp at o; linear_combination -o
end ProPGrothendieck.SurfaceActionLimitTower.A

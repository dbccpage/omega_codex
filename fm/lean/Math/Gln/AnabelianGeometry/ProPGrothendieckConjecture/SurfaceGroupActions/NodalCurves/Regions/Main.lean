import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DiscTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} (h : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B)
include hT
theorem valuation_radius_lt_parent {j : T.I} (hj : j ≠ T.o) : O.valuation (T.ρ j) < O.valuation (T.ρ (T.pa j)) := (valuation_div_lt_one_iff_lt (hT.ne _).1).1 (hT.up j hj).1
theorem discTree_parent_induction (P : T.I → Prop) (h0 : P T.o) (h1 : ∀ j ≠ T.o, P (T.pa j) → P j) (j : T.I) : P j := by
  by_contra n
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun l => ¬ P l).exists_max_image (fun l => O.valuation (T.ρ l)) ⟨j, by simpa using n⟩
  have hl' := (Finset.mem_filter.1 hl).2
  have e : l ≠ T.o := fun e => hl' (e ▸ h0)
  exact absurd (valuation_radius_lt_parent hT e) (not_lt.2 (hm _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p => hl' (h1 l e p)⟩)))
include h
theorem cl_parent_eq_of_valuation_lt {j : T.I} (hj : j ≠ T.o) {y : K} (hy : O.valuation (y - T.c j) < O.valuation (T.ρ (T.pa j))) :
    cl O π (T.c (T.pa j)) (T.ρ (T.pa j)) (some y) = some (π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j))) := by
  have u := (hT.up j hj).2
  have e : (y - T.c (T.pa j)) / T.ρ (T.pa j) ∈ O := by
    rw [div_mem_valuationSubring_iff_le (hT.ne _).1] at u ⊢
    exact valuation_sub_le_of_le_of_le hy.le (by rw [Valuation.map_sub_swap]; exact u)
  exact cl_some_eq_some_iff.2 ⟨e, (residue_discCoordinate_eq_iff_valuation_lt h (hT.ne _).1 e u).2 hy⟩
theorem cl_parent_eq_of_cl_ne_none {j : T.I} (hj : j ≠ T.o) {x : Option K} (hx : cl O π (T.c j) (T.ρ j) x ≠ none) :
    cl O π (T.c (T.pa j)) (T.ρ (T.pa j)) x = some (π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j))) := by
  cases x with
  | none => exact absurd rfl hx
  | some y => exact cl_parent_eq_of_valuation_lt h hT hj ((not_not.1 fun n => hx ((cl_some_eq_none_iff (hT.ne _).1).2 n)).trans_lt (valuation_radius_lt_parent hT hj))
theorem eq_of_parent_eq_of_cl_eq {j l : T.I} (hj : j ≠ T.o) (hl : l ≠ T.o) (e : T.pa j = T.pa l) {x : Option K} (hx : cl O π (T.c j) (T.ρ j) x ≠ none)
    (hx' : cl O π (T.c (T.pa l)) (T.ρ (T.pa l)) x = some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l)))) : j = l := by
  have u := cl_parent_eq_of_cl_ne_none h hT hj hx
  apply hT.sb
  simp only [rd, hj, hl, if_false]
  rw [e] at u ⊢
  rw [Option.some.inj (u.symm.trans hx')]
theorem existsUnique_region₂ (x : Option K) : ∃! w, In O π T w x := by
  let X : T.I → Prop := fun j => cl O π (T.c j) (T.ρ j) x ≠ none
  have hX : ∀ j ≠ T.o, X j → X (T.pa j) := fun j hj p => by simp [X, cl_parent_eq_of_cl_ne_none h hT hj p]
  have ho : ∀ j, X j → X T.o := discTree_parent_induction hT _ id fun j hj ih p => ih (hX j hj p)
  let r : T.I → T.I → Prop := fun a b => a ≠ T.o ∧ T.pa a = b
  have r0 : ∀ l, Relation.ReflTransGen r l T.o := discTree_parent_induction hT _ .refl fun j hj ih => .head ⟨hj, rfl⟩ ih
  have r1 : ∀ l j, X l → Relation.ReflTransGen r l j → X j := fun l j p q => by
    induction q with
    | refl => exact p
    | tail _ s ih => exact s.2 ▸ hX _ s.1 ih
  refine existsUnique_of_exists_of_unique ?_ ?_
  · by_cases p : X T.o
    · obtain ⟨j, hj, hm⟩ := (Finset.univ.filter X).exists_min_image (fun l => O.valuation (T.ρ l)) ⟨T.o, by simpa using p⟩
      obtain ⟨ξ, e⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hj).2
      refine ⟨some (j, ξ), e, fun l hl (e' : T.pa l = j) => not_not.1 fun n => ?_⟩
      exact absurd (e' ▸ valuation_radius_lt_parent hT hl) (not_lt.2 (hm l (Finset.mem_filter.2 ⟨Finset.mem_univ _, n⟩)))
    · exact ⟨none, not_not.1 p⟩
  · rintro (_ | ⟨j, ξ⟩) (_ | ⟨l, η⟩) p q
    · rfl
    · exact absurd p (ho l (by simp [X, show cl O π (T.c l) (T.ρ l) x = some η from q.1]))
    · exact absurd q (ho j (by simp [X, show cl O π (T.c j) (T.ρ j) x = some ξ from p.1]))
    · have p1 : cl O π (T.c j) (T.ρ j) x = some ξ := p.1
      have q1 : cl O π (T.c l) (T.ρ l) x = some η := q.1
      have xl : X l := by simp [X, q1]
      have r2 : ∀ m, X m → Relation.ReflTransGen r l m := discTree_parent_induction hT _ (fun _ => r0 l) fun m hm ih xm => by
        rcases (ih (hX m hm xm)).cases_tail with e | ⟨n, s, t⟩
        · exact absurd (q.2 m hm e) xm
        · exact eq_of_parent_eq_of_cl_eq h hT t.1 hm t.2 (r1 l n xl s) (cl_parent_eq_of_cl_ne_none h hT hm xm) ▸ s
      have e : j = l := by
        rcases (r2 j (by simp [X, p1])).cases_tail with e | ⟨n, s, t⟩
        · exact e
        · exact absurd (p.2 n t.1 t.2) (r1 l n xl s)
      subst e
      rw [Option.some.inj (p1.symm.trans q1)]
theorem region_one_end_of_not_annulus {w : Option (T.I × k)} (hw : ¬ IsAnnulusDirection π T w) : ∃ j ξ, (∀ x, In O π T w x ↔ cl O π (T.c j) (T.ρ j) x = ξ) ∧ ∀ d : T.I × Option k, rd π T d.1 d.2 = w ↔ d = (j, ξ) := by
  obtain ⟨j, ξ, rfl⟩ := exists_rd_eq (π := π) w
  refine ⟨j, ξ, fun x => ?_, fun d => ⟨fun e => ((ends_of_region_of_rd_eq hT.sb e.symm).resolve_right fun a => hw a.1).symm, by rintro rfl; rfl⟩⟩
  cases ξ with
  | none =>
    obtain rfl : j = T.o := not_not.1 fun n => hw ⟨j, n, rfl⟩
    simp [rd, In]
  | some ξ =>
    refine ⟨fun p => p.1, fun p => ⟨p, fun l hl (e : T.pa l = j) => not_not.1 fun n => hw ⟨l, hl, ?_⟩⟩⟩
    have u := cl_parent_eq_of_cl_ne_none h hT hl n
    subst e
    simp only [rd, hl, if_false]
    rw [Option.some.inj (p.symm.trans u)]
theorem region_two_ends_of_rd_none {l : T.I} (hl : l ≠ T.o) : (∀ x, In O π T (rd π T l none) x ↔ cl O π (T.c (T.pa l)) (T.ρ (T.pa l)) x = some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l))) ∧ cl O π (T.c l) (T.ρ l) x = none) ∧
    ∀ d : T.I × Option k, rd π T d.1 d.2 = rd π T l none ↔ d = (T.pa l, some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l)))) ∨ d = (l, none) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [rd, hl, if_false, In]
    exact ⟨fun p => ⟨p.1, p.2 l hl rfl⟩, fun p => ⟨p.1, fun j hj e => not_not.1 fun n => n (eq_of_parent_eq_of_cl_eq h hT hj hl e n p.1 ▸ p.2)⟩⟩
  · rintro ⟨j, _ | ξ⟩
    · exact ⟨fun e => .inr (by rw [show j = l from hT.sb _ _ e]), fun e => by simp at e; rw [e]⟩
    · simp [rd, hl]
end
theorem reg_of_rg0_rg1_rg2_rg3 (H0 : RationalResidueSumZero) (H1 : ResiduesInResidueClass) (H2 : ValuesInResidueClass) (H3 : ValuesInAnnulus) : RegionValuesAndResidues := by
  intro K _ _ _ k _ _ _ O π h T B hT
  refine ⟨existsUnique_region₂ h hT, fun w => ?_⟩
  by_cases hw : IsAnnulusDirection π T w
  · obtain ⟨l, hl, rfl⟩ := hw
    obtain ⟨a1, a2⟩ := region_two_ends_of_rd_none h hT hl
    have n1 := (hT.ne l).1
    have n2 := (hT.ne (T.pa l)).1
    have b1 := (a2 (_, _)).2 (.inl rfl)
    refine ⟨?_, fun n => absurd ⟨l, hl, rfl⟩ n, fun u u' => ⟨fun g v => ?_, fun g => ?_⟩⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (T.ρ l * T.ρ (T.pa l))
      have hv := congrArg O.valuation hs
      rw [map_mul, map_mul] at hv
      have lt := valuation_radius_lt_parent hT hl
      refine ⟨some (s + T.c l), (a1 _).2 ⟨cl_parent_eq_of_valuation_lt h hT hl ?_, (cl_some_eq_none_iff n1).2 ?_⟩⟩ <;> rw [add_sub_cancel_right]
      · by_contra n
        exact absurd (hv ▸ mul_le_mul' (not_lt.1 n) (not_lt.1 n)) (not_le.2 (mul_lt_mul_of_pos_right lt ((Valuation.pos_iff _).2 n2)))
      · intro n
        exact absurd (hv ▸ mul_le_mul' n n) (not_le.2 (mul_lt_mul_of_pos_left lt ((Valuation.pos_iff _).2 n1)))
    · obtain ⟨b, c1, c2, c3⟩ := H3 K k O π h _ _ _ _ u _ _ n2 n1 (hT.up l hl).1 (hT.up l hl).2 (g _ _ b1) (g l none rfl) fun x p q => v x ((a1 x).2 ⟨p, q⟩)
      refine ⟨b, fun j ξ e => ?_, fun x a p => c3 x a ((a1 x).1 p).1 ((a1 x).1 p).2⟩
      rcases (a2 (j, ξ)).1 e with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> assumption
    · obtain ⟨c1, c2⟩ := H1 K k O π h _ _ u _ (some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l)))) n2 (g _ _ b1)
      obtain ⟨c3, c4⟩ := H1 K k O π h _ _ u _ none n1 (g l none rfl)
      obtain ⟨f1, f2⟩ := H0 K u
      have e := finsum_mem_union_inter' (f := rs u) (s := {x | cl O π (T.c (T.pa l)) (T.ρ (T.pa l)) x = some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l)))})
        (t := {x | cl O π (T.c l) (T.ρ l) x = none}) (f1.inter_of_right _) (f1.inter_of_right _)
      have e0 : {x | cl O π (T.c (T.pa l)) (T.ρ (T.pa l)) x = some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l)))} ∪ {x | cl O π (T.c l) (T.ρ l) x = none} = Set.univ :=
        Set.eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun n => cl_parent_eq_of_cl_ne_none h hT hl n
      rw [e0, finsum_mem_univ, f2, zero_add] at e
      have e2 := finsum_mem_pair (f := fun d : T.I × Option k => rs (u' d.1) d.2) (a := (T.pa l, some (π ((T.c l - T.c (T.pa l)) / T.ρ (T.pa l))))) (b := (l, none)) (by simp)
      simp only [a1, a2]
      exact ⟨Set.mem_of_eq_of_mem (s := (O : Set K)) e (add_mem c1 c3), (congrArg π e).trans (((h.add _ c1 _ c3).trans (congrArg₂ _ c2 c4)).trans e2.symm)⟩
  · obtain ⟨j, ξ, a1, a2⟩ := region_one_end_of_not_annulus h hT hw
    have n1 := (hT.ne j).1
    have b1 := (a2 (_, _)).2 rfl
    have ex : ∃ x, In O π T w x ∧ (w = none → x = none) := by
      cases ξ with
      | none => exact ⟨none, (a1 _).2 rfl, fun _ => rfl⟩
      | some ξ =>
        obtain ⟨a, ha, rfl⟩ := h.sur ξ
        refine ⟨some (a * T.ρ j + T.c j), (a1 _).2 (cl_some_eq_some_iff.2 ?_), fun e => by rw [← b1] at e; simp [rd] at e⟩
        rw [add_sub_cancel_right, mul_div_cancel_right₀ _ n1]
        exact ⟨ha, rfl⟩
    refine ⟨ex.imp fun _ p => p.1, fun _ => ?_, fun u u' => ⟨fun g v => ?_, fun g => ?_⟩⟩
    · by_cases p : ∃ b ∈ B, In O π T w (some b)
      · obtain ⟨b, hb, p⟩ := p
        refine ⟨some b, hw, p, fun e => absurd p ?_, fun b' hb' q => congrArg some (hT.one w b hb b' hb' p q)⟩
        simpa [rd, e] using hT.lv b hb T.o
      · obtain ⟨x, x1, x2⟩ := ex
        exact ⟨x, hw, x1, x2, fun b hb q => absurd ⟨b, hb, q⟩ p⟩
    · obtain ⟨b, c1, c2⟩ := H2 K k O π h _ _ u _ ξ n1 (g _ _ b1) fun x p => v x ((a1 x).2 p)
      refine ⟨b, fun j ξ e => ?_, fun x a p => c2 x a ((a1 x).1 p)⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((a2 (j, ξ)).1 e)
      exact c1
    · simp only [a1, a2, finsum_cond_eq_left]
      exact H1 K k O π h _ _ u _ ξ n1 (g _ _ b1)
end ProPGrothendieck.NodalCurveReduction

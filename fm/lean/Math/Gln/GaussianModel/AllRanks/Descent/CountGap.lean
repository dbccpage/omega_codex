import Gln.GaussianModel.MaassForms.Line.Values.Steps
import Gln.GaussianModel.MaassForms.Descent.TameElements.Oscillation
import Gln.GaussianModel.MaassForms.Curve.MarkedSections

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Line (Problem sol count excess MarksOn)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

def gap (C : Curve Ω G P) (M : Problem Ω G P) (w : ℝ) (E : Divisor G P) (X : Ω.Sub Unit) : ℝ :=
  2 * excess C M w E X + E.mass * rk X - excess C M w E ⊥

def IsValue (C : Curve Ω G P) (M : Problem Ω G P) (w : ℝ) (y : P) (X : Ω.Sub Unit) : Prop :=
  ∀ ε > 0, ∀ᶠ α : Profile G in thin G, gap C M w (α.about y) X ≤ ε * α.mass

variable {C : Curve Ω G P} {T : Frame Ω G P} {M : Problem Ω G P} {w w' ε : ℝ} {E : Divisor G P} {S X Y A : Ω.Sub Unit} {y : P}

@[simp] theorem pow_unit {L : Lin} (X : L.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]

omit [Complete Ω] in
theorem mark_unit : T.mark E X = (T.K E ⊔ X) ⊓ T.K 0 := by
  rw [Frame.mark, pow_unit, pow_unit, sup_inf_assoc_of_le _ (T.K_le E)]

theorem excess_mark (l : S ≤ T.K 0) : exc S (T.mark E X) = exc S (T.K E ⊔ X) := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, mark_unit, inf_comm _ (T.K 0), ← inf_assoc, inf_eq_left.2 l]

theorem marks_eq : T.marks M = sol T M := eq_of_forall_le_iff fun S => by
  simp +contextual [Frame.marks, Line.le_sol, mark_unit]

variable [IsRich Ω]

section
variable [Finite M]

theorem dist_sol (m : T ∈ C.frames) (o : MarksOn T.sitesᶜ M) (x : On T.sitesᶜ X) (l : E.mass ≤ T.width) :
    dist (sol T M ⊔ T.K E) (T.mark E X) = T.unit * gap C M T.width E X := by
  have a : exc (sol T M ⊔ T.K E) (T.mark E X) = T.unit * excess C M T.width E X := by
    rw [← Line.excess_solutionSpace m o x, ← excess_mark (Line.sol_le (T := T) (M := M)), exc, exc, sup_assoc,
      sup_eq_right.2 (show T.K E ≤ T.mark E X by simp [Frame.mark])]
  have b := Line.excess_solutionSpace (E := E) m o (Class.bot _)
  rw [sup_bot_eq, exc, T.rk_K_of_le l] at b
  rw [dist_eq_two_mul_excess, a, T.rk_mark x l, gap]
  simp only [Nat.card_unique, Nat.cast_one]; linarith

variable (C M w) in
theorem mul_dist_le_gap (E : Divisor G P) (X Y) : E.mass * dist X Y ≤ gap C M w E X + gap C M w E Y := by
  have h : excess C M w E ⊥ ≤ excess C M w E (X ⊓ Y) + (E - E).mass + E.mass * exc (X ⊓ Y) ⊥ := Line.excess_le_add
  have k : excess C M w E (X ⊓ Y) ≤ _ := Line.excess_inf_le
  simp only [tsub_self, Divisor.mass_zero, excess_bot₂] at h
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, gap, gap]; linarith

theorem IsValue.unique (h : IsValue C M w y X) (h' : IsValue C M w y Y) : X = Y := by
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨α, a, b, c⟩ := ((h _ (half_pos p)).and ((h' _ (half_pos p)).and thin_mass_pos)).exists
  have := mul_dist_le_gap C M w (α.about y) X Y
  rw [Divisor.mass_about] at this
  exact le_of_mul_le_mul_left (by linarith) c

end

variable {v : C.Var} (k : v.IsMarking M)
include k

omit [IsRich Ω] in
theorem exists_frame_off (w : ℝ) : ∃ T ∈ v.frames, T.width = w ∧ MarksOn T.sitesᶜ M := by
  have := k.finite.to_subtype
  obtain ⟨R, c, o⟩ := Line.exists_marksOn M
  obtain ⟨T, m, e, d⟩ := v.exists_frame w c
  exact ⟨T, m, e, o.compl d⟩

omit [IsRich Ω] in
theorem dom_step (o : MarksOn T.sitesᶜ M) (w) : v.dom T (v.markedStep M ⊤ w) :=
  ⟨v.mem_field_of_bdl (v.bdl_stepm_of_field k (Class.top _) w), v.on_stepm k (Class.top _) (Class.top _) o w⟩

omit [IsRich Ω] k in
theorem Γ_top_marks (m : T ∈ v.frames) : v.Γ T ⊤ ⊓ T.marks M = sol T M := by
  rw [v.Γ_const m (Class.top _) (Class.top _), marks_eq, pow_unit, top_inf_eq, inf_eq_right.2 Line.sol_le]

omit [IsRich Ω] in
theorem Γ_step_marks (m : T ∈ v.frames) (o : MarksOn T.sitesᶜ M) : v.Γ T (v.markedStep M ⊤ T.width) ⊓ T.marks M = sol T M := by
  rw [v.Γ_markedStep k m o (Class.top _) le_rfl, Γ_top_marks m]

theorem h0m_top (w) : v.h0m M ⊤ w = count C M w := by
  have := k.finite.to_subtype
  obtain ⟨T, m, rfl, o⟩ := exists_frame_off k w
  refine mul_left_cancel₀ T.unit_pos.ne' ?_
  rw [← v.rk_Γ_marks k m o (Class.top _), Γ_top_marks m, Line.rk_sol m.1 o]

theorem height_step_eq_rank_sub_count (w) : v.htm M (v.markedStep M ⊤ w) = w * rk (v.markedStep M ⊤ w) - count C M w := by
  rw [← h0m_top k, ← v.h0m_stepm_of_le k (Class.top _) le_rfl, v.h0m_stepm_of_ge k (Class.top _) le_rfl]; ring

theorem h0m_step (l : w ≤ w') : v.h0m M (v.markedStep M ⊤ w) w' = count C M w + (w' - w) * rk (v.markedStep M ⊤ w) := by
  rw [v.h0m_stepm_of_ge k (Class.top _) l, height_step_eq_rank_sub_count k]; ring

theorem ht_step (p : 0 ≤ w) : v.ht (v.markedStep M ⊤ w) ≤ w := by
  have := k.finite.to_subtype
  have b := v.bdl_stepm_of_field k (Class.top _) w
  refine (v.ht_le b.1 (.of_forall fun w' => ?_)).2
  have h := v.h0m_mono k b.1 b.1 (Set.empty_subset M) le_rfl w'
  have l := v.mul_rk_sub_h0m_le_markedHeight k b w'
  rw [v.h0m_empty] at h
  rw [height_step_eq_rank_sub_count k] at l
  nlinarith [rk_le_one (v.markedStep M ⊤ w), Line.count_nonneg (C := C) (M := M) (D := w)]

theorem gap_step (w) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y, (∀ m ∈ M, Disjoint (α.about y) m.1) →
    gap C M w (α.about y) (v.val y (v.markedStep M ⊤ w)) ≤ ε * α.mass := by
  have := k.finite.to_subtype
  obtain ⟨T, m, rfl, o⟩ := exists_frame_off k w
  have a := dom_step k o T.width
  have t : Tendsto (fun α : Profile G => T.width - α.mass) (thin G) (𝓝[≤] T.width) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_mass_thin.const_sub T.width, by simp⟩
  filter_upwards [v.jets_Γ_val a.1 (show 0 < ε / 4 by positivity),
    ((continuous_rk.tendsto _).comp ((v.tendsto_markedStep_left k (Class.top _) _).comp t)).eventually_const_le (sub_lt_self _ (half_pos p))] with α j r y d
  have h₁ : excess C M T.width (α.about y) (v.val y (v.markedStep M ⊤ T.width)) ≤ ε / 4 * α.mass := by
    refine le_trans ?_ (j T m a.2 y)
    rw [Frame.jets, le_div_iff₀' T.unit_pos, ← Line.excess_solutionSpace m.1 o ((v.val y).on a.1 a.2), ← excess_mark Line.sol_le, ← Γ_step_marks k m o]
    exact excess_mono₃ inf_le_left le_rfl
  have h₂ := v.h0m_mono k (dom_step k o (T.width - α.mass)).1 (Class.top _) subset_rfl le_top T.width
  rw [h0m_step k (by simp), h0m_top k] at h₂
  rw [gap, Line.excess_bot d, (v.val y).rk_eq a.1, Divisor.mass_about]
  simp only [Function.comp] at r
  nlinarith [α.mass_nonneg]

theorem isValue_step (w) (u : Line.Unmarked M y) : IsValue C M w y (v.val y (v.markedStep M ⊤ w)) := fun ε p => by
  have := k.finite.to_subtype
  filter_upwards [gap_step k w p, u.thin] with α h d using h y d

theorem oscLe_step {α : Profile G} {c : ℝ} (p : 0 < α.mass)
    (h : ∃ᶠ y in far G P, v.Rational y ∧ gap C M w (α.about y) (v.val y (v.markedStep M ⊤ w)) ≤ c) : Maass.Descent.HalfOscillationLe v (v.markedStep M ⊤ w) α c := by
  have := k.finite.to_subtype
  have b := v.bdl_stepm_of_field k (Class.top _) w
  refine .of_sections b p (v.htm M (v.markedStep M ⊤ w)) ((eventually_ge_atTop 0).mono fun w' q η e => ?_).frequently
  obtain ⟨T, m, rfl, o⟩ := exists_frame_off k w'
  obtain ⟨U, u, rfl, o'⟩ := exists_frame_off k w
  have a := dom_step k o U.width
  set A := v.markedStep M ⊤ U.width
  have s : v.const (v.Γ T A ⊓ T.marks M) := by
    rw [marks_eq]
    exact v.const.inf (v.const_Γ ..) (v.const.inf (Curve.Ground.const_K_zero m) (v.const.iInf_mem fun z => v.const.iInf_mem fun i =>
      v.const.sup (Curve.Ground.const_K m (k.div z i)) (k.const z i)))
  refine ⟨T, m, rfl, a.2, _, s, ?_, le_add_of_le_of_nonneg (isClosed_Iic.mem_of_frequently_of_tendsto ?_
    (Maass.Descent.Oscillation.tendsto_jets m a s α)) e.le⟩
  · have := v.h0_le_add a.1 q
    rw [v.h0_of_nonpos _ le_rfl] at this
    rw [excess_of_ge₂ inf_le_left, v.rk_Γ m a, v.rk_Γ_marks k m o a, ← mul_sub, mul_div_cancel_left₀ _ T.unit_pos.ne']
    linarith [v.mul_rk_sub_h0m_le_markedHeight k b T.width]
  refine (h.and_eventually (k.finite.eventually_all.2 fun z _ => Divisor.eventually_disjoint α z.1)).mono fun y ⟨⟨r, g⟩, d⟩ => ?_
  have n : v.IsMarking {(α.about y, v.val y A)} := ⟨by simp, by simpa using r.div α, by simpa using v.const_val r a.1⟩
  have key {T} (m : T ∈ v.frames) (o : MarksOn T.sitesᶜ M) : T.jets (α.about y) (v.Γ T A ⊓ T.marks M) (v.val y A) =
      v.h0m M A T.width - v.h0m (M ∪ {(α.about y, v.val y A)}) A T.width := by
    have a := dom_step k o U.width
    have n' : v.IsMarking (M ∪ {(α.about y, v.val y A)}) :=
      ⟨k.finite.union n.finite, fun z i => i.elim (k.div z) (n.div z), fun z i => i.elim (k.const z) (n.const z)⟩
    rw [Frame.jets, div_eq_iff T.unit_pos.ne', mul_comm, mul_sub, ← v.rk_Γ_marks k m o a,
      ← v.rk_Γ_marks n' m (fun z i => i.elim (o z) fun e => e ▸ (v.val y).on a.1 a.2) a, marks_eq, marks_eq,
      excess_mark (inf_le_right.trans Line.sol_le), excess_eq_rank_sub_rank_inf₂, Set.union_singleton, Line.sol_insert, inf_assoc]
  have cost := v.cost_markedHeight_union_sub_h0m_mem_Icc k n (r.div α) (fun z i => (d z i).symm) (by simp) b
  have h₁ := (cost T.width).1
  have h₂ := (cost U.width).2
  rw [← key m o] at h₁
  have h₃ : v.h0m M A (U.width - (α.about y).mass) = _ := (v.h0m_stepm_of_le k (Class.top _) (by simp)).trans (h0m_top k _)
  rw [← key u o', Γ_step_marks k u o', Frame.jets, excess_mark (Line.sol_le (M := M)), Line.excess_solutionSpace (Y := v.val y A) u.1 o' ((v.val y).on a.1 (dom_step k o' _).2),
    mul_div_cancel_left₀ _ U.unit_pos.ne', h₃] at h₂
  rw [gap, Line.excess_bot d, (v.val y).rk_eq a.1] at g
  have : 0 ≤ excess C M U.width (α.about y) (v.val y A) := Line.excess_nonneg
  exact Set.mem_Iic.2 (by linarith [height_step_eq_rank_sub_count k U.width])

end Grand.Descent

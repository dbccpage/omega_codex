import Gln.GaussianModel.AllRanks.ShtukaField.Formula
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv Function

variable {k Ω Ω' Ω'' : Lin} [Sited k] [Sited Ω] [Sited Ω'] [Sited Ω''] {B B' Λ Λ' ι : Type} [Finite ι] {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'}
  {j'' : SitedFieldEmbedding k Ω''} {T : B → Λ → Ω.Sub Unit} {T' : B → Λ → Ω'.Sub Unit} {T'' : B → Λ → Ω''.Sub Unit} {X : Ω.Sub ι} {Y Y' : Ω'.Sub ι}

theorem invariants_const (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) (C : k.Sub ι) : invariants j T (j C) := fun _ _ => ⟨.const C, by simpa⟩

theorem invariants_le {F : SubField Ω} (c : ∀ {ι : Type} [Finite ι] (C : k.Sub ι), F (j C)) (m : ∀ b l, F (T b l)) : invariants j T ≤ F :=
  fun _ _ X x => F.closed.of_dist fun ε p => let ⟨e, a⟩ := x ε p; let ⟨g, b⟩ := (e.eventually_gap j T X).exists
    ⟨e.eval j T g, F.relImage (c _) (F.directSumSub_mem fun _ => F.perm_mem _ (m ..)), b ▸ a⟩

theorem invariants_relabel_le (f : B' → B) (h : B' → Λ' → Λ) : (invariants j fun b l => T (f b) (h b l)) ≤ invariants j T :=
  fun _ _ _ x ε p => let ⟨e, a⟩ := x ε p; ⟨e.relabel f h, a⟩

theorem invariants_emb (i : SitedFieldEmbedding Ω Ω') : invariants (i.comp j) (fun b l => i (T b l)) (i X) ↔ invariants j T X := by
  simp only [invariants_iff, Formula.gap_emb]

def SameCounts (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) (j' : SitedFieldEmbedding k Ω') (T' : B → Λ → Ω'.Sub Unit) : Prop :=
  ∀ t : RankTest k B Λ, t.value j' T' = t.value j T

theorem eq_of_gap (y : ∀ e : Formula k B Λ ι, e.gap j' T' Y = e.gap j T X)
    (m : ∀ ε > 0, ∃ e : Formula k B Λ ι, e.gap j T X < ε ∧ e.gap j' T' Y' < ε) : Y = Y' :=
  eq_of_forall_dist_le fun ε p => let ⟨e, a, b⟩ := m _ (half_pos p); by linarith [e.dist_le_gap j' T' Y Y', y e]

theorem Layout.abs_solCount_sub_le (P : Layout B Λ) (e : Formula k B Λ P.Slots) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) (C : Ω.Sub P.Slots) :
    |solCount P.frame C (P.kernels T) - (Formula.inf ⟨P, relOfMat 1⟩ e).rank j T| ≤ e.gap j T C := by
  obtain ⟨g, a, b, c⟩ := ((eventually_solCount P.frame C (P.kernels T)).fresh_inl.and
    ((e.eventually_gap j T C).fresh_inr.and ((Formula.inf ⟨P, relOfMat 1⟩ e).eventually_rank j T))).exists
  rw [← a, ← b, ← c, Formula.eval_inf]
  exact (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simp [Formula.eval]))

namespace SameCounts

protected theorem refl (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) : SameCounts j T j T := fun _ => rfl
theorem of_emb (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) (i : SitedFieldEmbedding Ω Ω') : SameCounts j T (i.comp j) fun b l => i (T b l) := fun t => t.value_map ..

variable (h : SameCounts j T j' T')
include h

protected theorem symm : SameCounts j' T' j T := fun t => (h t).symm
protected theorem trans (h' : SameCounts j' T' j'' T'') : SameCounts j T j'' T'' := fun t => (h' t).trans (h t)

theorem relabel (f : B' → B) (m : B' → Λ' → Λ) : SameCounts j (fun b l => T (f b) (m b l)) j' fun b l => T' (f b) (m b l) := fun t => h (t.relabel f m)

theorem rank (e : Formula k B Λ ι) : e.rank j' T' = e.rank j T := by simp only [Formula.rank, h _]
theorem apart (e e' : Formula k B Λ ι) : e.apart e' j' T' = e.apart e' j T := by simp only [Formula.apart, h.rank]

theorem gap_le (m : ∀ ε > 0, ∃ e : Formula k B Λ ι, e.gap j T X < ε ∧ e.gap j' T' Y < ε) (e : Formula k B Λ ι) : e.gap j' T' Y ≤ e.gap j T X :=
  le_of_forall_pos_le_add fun ε p => let ⟨e', a, b⟩ := m _ (half_pos p)
    by linarith [e'.gap_le_apart e j' T' Y, h.apart e' e, e'.apart_le_gap e j T X]

variable [Complete Ω']

theorem exists_gap_eq (x : invariants j T X) : ∃ Y, ∀ e : Formula k B Λ ι, e.gap j' T' Y = e.gap j T X := by
  obtain ⟨a, d, p, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose e small using fun m => x (a m) (p m)
  have (m : ℕ) : ∃ Y, ∀ l, (e l).gap j' T' Y ≤ a m + a l := by
    obtain ⟨g, b⟩ := (eventually_countable_forall.2 fun l => ((e m).eventually_apart (e l) j' T').fresh_curry).exists
    refine ⟨(e m).eval j' T' g, fun l => (atFresh_eq (b l)).trans_le ?_⟩
    linarith [h.apart (e m) (e l), (e m).apart_le_gap (e l) j T X, small m, small l]
  choose Y y using this
  obtain ⟨Z, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := Y) (4 * a ·)
    (fun m l o => by linarith [(e m).dist_le_gap j' T' (Y m) (Y l), y m m, y l m, d.antitone o]) (by simpa using z.const_mul 4)
  have m (ε : ℝ) (p : 0 < ε) : ∃ e : Formula k B Λ ι, e.gap j T X < ε ∧ e.gap j' T' Z < ε := by
    obtain ⟨m, b, c⟩ := ((z.eventually_lt_const (u := ε / 4) (by positivity)).and (Metric.tendsto_nhds.1 t _ (half_pos p))).exists
    exact ⟨e m, by linarith [small m], by linarith [(e m).gap_le_dist j' T' Z (Y m), y m m, dist_comm Z (Y m)]⟩
  exact ⟨Z, fun e => (h.gap_le m e).antisymm (h.symm.gap_le (fun ε p => (m ε p).imp fun _ => And.symm) e)⟩

theorem exists_emb : ∃ σ : PartialFieldEmb (invariants j T) Ω', ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, invariants j T X →
    ∀ e : Formula k B Λ ι, e.gap j' T' (σ X) = e.gap j T X := by
  have (ι : Type) [Finite ι] (X : Ω.Sub ι) : ∃ Y, invariants j T X → ∀ e : Formula k B Λ ι, e.gap j' T' Y = e.gap j T X := by
    by_cases x : invariants j T X
    exacts [(h.exists_gap_eq x).imp fun _ y _ => y, ⟨⊥, fun y => (x y).elim⟩]
  choose F f using this
  refine ⟨⟨⟨⟨fun X => F _ X, fun {_ _ X Y} x y => ?_, fun m X x => ?_, fun m X x => ?_⟩, fun {_ _ X} x => ?_⟩, fun π X x => ?_⟩, f _ _⟩
  · refine eq_of_gap (f _ _ (Class.inf _ x y)) fun ε p => ?_
    obtain ⟨e, a⟩ := x _ (half_pos p); obtain ⟨e', b⟩ := y _ (half_pos p)
    exact ⟨e.inf e', (e.gap_inf_le ..).trans_lt (by linarith), (e.gap_inf_le ..).trans_lt (by linarith [f _ X x e, f _ Y y e'])⟩
  · exact eq_of_gap (f _ _ (Class.map _ x)) fun ε p => let ⟨e, a⟩ := x ε p
      ⟨_, (e.gap_map_le ..).trans_lt a, (e.gap_map_le ..).trans_lt ((f _ X x e).trans_lt a)⟩
  · exact eq_of_gap (f _ _ (Class.comap _ x)) fun ε p => let ⟨e, a⟩ := x ε p
      ⟨_, (e.gap_comap_le ..).trans_lt a, (e.gap_comap_le ..).trans_lt ((f _ X x e).trans_lt a)⟩
  · refine eq_of_forall_dist_le fun ε p => ?_
    obtain ⟨e, a⟩ := x _ (half_pos p)
    refine (dist_triangle_right (rk (F _ X)) _ (e.rank j T)).trans ?_
    have := e.abs_rank_sub_le j' T' (F _ X)
    rw [f _ X x, h.rank] at this
    simp only [Real.dist_eq]; linarith [e.abs_rank_sub_le j T X]
  · exact eq_of_gap (f _ _ (SubField.perm_mem _ π x)) fun ε p => let ⟨e, a⟩ := x ε p
      ⟨e.move π, by rwa [e.gap_move], (e.gap_move ..).trans_lt ((f _ X x e).trans_lt a)⟩

def emb : PartialFieldEmb (invariants j T) Ω' := h.exists_emb.choose

theorem gap_emb (x : invariants j T X) (e : Formula k B Λ ι) : e.gap j' T' (h.emb X) = e.gap j T X := h.exists_emb.choose_spec x e

theorem emb_eq (m : ∀ ε > 0, ∃ e : Formula k B Λ ι, e.gap j T X < ε ∧ e.gap j' T' Y < ε) : h.emb X = Y :=
  eq_of_gap (h.gap_emb fun ε p => (m ε p).imp fun _ => And.left) m

theorem emb_eq_of_le (x : invariants j T X) (l : ∀ e : Formula k B Λ ι, e.gap j' T' Y ≤ e.gap j T X) : h.emb X = Y :=
  h.emb_eq fun ε p => (x ε p).imp fun e a => ⟨a, (l e).trans_lt a⟩

@[simp] theorem emb_const (C : k.Sub ι) : h.emb (j C) = j' C := h.emb_eq fun _ _ => ⟨.const C, by simpa⟩

theorem emb_mem (x : invariants j T X) : invariants j' T' (h.emb X) := by simpa only [invariants_iff, h.gap_emb x] using x

theorem emb_emb [Complete Ω''] (h' : SameCounts j' T' j'' T'') (x : invariants j T X) : h'.emb (h.emb X) = (h.trans h').emb X :=
  h'.emb_eq_of_le (h.emb_mem x) fun e => by rw [h.gap_emb x, gap_emb _ x]

omit h in
theorem emb_self [Complete Ω] (h : SameCounts j T j T) (x : invariants j T X) : h.emb X = X := h.emb_eq_of_le x fun _ => le_rfl

theorem range_emb [Complete Ω] : h.emb.range = invariants j' T' :=
  le_antisymm (h.emb.range_le.2 fun _ _ _ => h.emb_mem) fun _ _ Y y => by
    simpa only [emb_emb _ _ y, emb_self _ y] using h.emb.range_self (h.symm.emb_mem y)

theorem solCount_emb (P : Layout B Λ) {C : Ω.Sub P.Slots} (c : invariants j T C) :
    solCount P.frame (h.emb C) (P.kernels T') = solCount P.frame C (P.kernels T) := eq_of_forall_dist_le fun ε p => by
  obtain ⟨e, a⟩ := c _ (half_pos p)
  have := P.abs_solCount_sub_le e j' T' (h.emb C)
  rw [h.gap_emb c, h.rank] at this
  exact (dist_triangle_right ..).trans ((add_le_add this (P.abs_solCount_sub_le e j T C)).trans (by linarith))

end SameCounts

theorem SameCounts.over {Ω : Lin} [Tensor Ω] [Complete Ω'] {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} (h : SameCounts j T j' T') :
    SameCounts (invariants j T).incl T h.emb.toSitedFieldEmbedding T' := fun t => h.solCount_emb t.toLayout (SubField.incl_mem ..)

end Grand

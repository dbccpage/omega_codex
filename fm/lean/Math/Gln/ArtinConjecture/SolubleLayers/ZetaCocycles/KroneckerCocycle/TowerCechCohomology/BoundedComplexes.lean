import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Filter Topology
namespace ArtinSoluble.Z.K.TowerCechCohomology
variable {I I' T A : Type} [AddCommGroup A] {p : ℕ} [hp : Fact p.Prime] {r : ℕ}

structure Cx (S : List I → Set A) : Prop where
  zero : ∀ s, 0 ∈ S s
  sub : ∀ s, ∀ a ∈ S s, ∀ b ∈ S s, a - b ∈ S s
  mono : ∀ {s t}, s ⊆ t → S s ⊆ S t

def Cx.grp {S : List I → Set A} (h : Cx S) (s : List I) : AddSubgroup A :=
  .ofSub (S s) ⟨0, h.zero s⟩ (by simpa only [sub_eq_add_neg] using h.sub s)

theorem exactAt_of_sub {S N : List I → Set A} (hS : Cx S) (hN : Cx N) (f : I' → I)
    (row : ∀ s j, s.length + j = r → ExactAt (fun t => S (s ++ t.map f)) (fun t => N (s ++ t.map f)) j) : ExactAt S N r := by
  have m {s s' : List I} {t t' : List I'} (a : s ⊆ s') (b : t ⊆ t') : s ++ t.map f ⊆ s' ++ t'.map f :=
    List.append_subset.2 ⟨List.subset_append_of_subset_left _ a, List.subset_append_of_subset_right _ (List.map_subset f b)⟩
  have := exactAt_of_double (S := fun s t => hS.grp (s ++ t.map f)) (N := fun s t => hN.grp (s ++ t.map f)) r
    (fun _ _ _ _ a b => hS.mono (m a b)) (fun _ _ _ _ a b => hN.mono (m a b)) row fun (x :: t) i _ _ =>
      by refine exactAt_of_cone (f x) (fun s => ?_) (fun s => ?_) i; exacts [hS.mono (by simp), hN.mono (by simp)]
  simp only [List.map_nil, List.append_nil] at this
  exact this

def sm (a : ℂ_[p]) (V : Set T) : AddSubgroup (T → ℂ_[p]) where
  carrier := {F | ∀ x ∈ V, ‖F x‖ ≤ ‖a‖}
  zero_mem' := by simp
  add_mem' f g x h := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (f x h) (g x h))
  neg_mem' := by simp

variable {S S' W : List I → Set (T → ℂ_[p])} {V : List I → Set T} {a : ℂ_[p]}

theorem cx_setOf_norm_le (h : ∀ {s t}, s ⊆ t → V t ⊆ V s) (a : ℂ_[p]) : Cx fun s => {F : T → ℂ_[p] | ∀ x ∈ V s, ‖F x‖ ≤ ‖a‖} :=
  ⟨fun s => (sm a (V s)).zero_mem, fun s _ f _ g => (sm a (V s)).sub_mem f g, fun l _ f x hx => f x (h l hx)⟩

variable (S S' V r a) in
def BEx : Prop := ∀ b ≠ 0, ∀ c : List I → T → ℂ_[p], (∀ s, s.length = r → c s ∈ S s ∧ c s ∈ sm b (V s)) →
  (∀ s, s.length = r + 1 → cob c s ∈ sm a (V s)) →
  ∃ u : List I → T → ℂ_[p], (∀ s, s.length + 1 = r → u s ∈ S' s ∧ u s ∈ sm b (V s)) ∧ ∀ s, s.length = r → c s - cob u s ∈ sm a (V s)

theorem bEx_of_ne (hS : Cx S) (hV : ∀ {s t}, s ⊆ t → V t ⊆ V s)
    (cl : ∀ s (F : T → ℂ_[p]), (∀ ε > 0, ∃ G ∈ S s, ∀ x ∈ V s, ‖F x - G x‖ ≤ ε) → F ∈ S' s)
    (h : ∀ a ≠ 0, BEx r S S V a) (a : ℂ_[p]) : BEx r S S' V a := by
  intro b b0 c hc z
  rcases ne_or_eq a 0 with a0 | rfl
  · exact (h a a0 b b0 c hc z).imp fun u h => ⟨fun s l => (h.1 s l).imp_left fun m => cl s _ fun ε e => ⟨_, m, by simp [e.le]⟩, h.2⟩
  obtain ⟨q, q0, q1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  have ne (m : ℕ) : b * q ^ m ≠ 0 := mul_ne_zero b0 (pow_ne_zero m (norm_pos_iff.1 q0))
  let P (m : ℕ) := {u : List I → T → ℂ_[p] // (∀ s, s.length + 1 = r → u s ∈ S s ∧ u s ∈ sm b (V s)) ∧
    ∀ s, s.length = r → c s - cob u s ∈ sm (b * q ^ m) (V s)}
  have step (m : ℕ) (u : P m) : ∃ v : P (m + 1), ∀ s, s.length + 1 = r → ∀ x ∈ V s, dist (u.1 s x) (v.1 s x) ≤ ‖b‖ * ‖q‖ ^ m := by
    obtain ⟨v, h1, h2⟩ := h _ (ne (m + 1)) _ (ne m) (fun s => c s - cob u.1 s)
      (fun s l => ⟨hS.sub s _ (hc s l).1 _ (cob_mem (S := hS.grp s) fun t sub e => hS.mono sub (u.2.1 t (e.trans l)).1), u.2.2 s l⟩)
      fun s l x hx => by rw [cob_sub, cob_cob, sub_zero]; exact (z s l x hx).trans (by rw [norm_zero]; positivity)
    exact ⟨⟨fun s => u.1 s + v s, fun s l => ⟨(hS.grp s).add_mem (u.2.1 s l).1 (h1 s l).1, add_mem (u.2.1 s l).2 fun x hx =>
      ((h1 s l).2 x hx).trans (by simpa using mul_le_of_le_one_right (norm_nonneg b) (pow_le_one₀ q0.le q1.le))⟩,
      by simpa only [cob_add, sub_sub] using h2⟩, fun s l x hx => by simpa using (h1 s l).2 x hx⟩
  choose next hn using step
  obtain ⟨u, hu⟩ : ∃ u : ∀ m, P m, ∀ s, s.length + 1 = r → ∀ x ∈ V s, ∀ m, dist ((u m).1 s x) ((u (m + 1)).1 s x) ≤ ‖b‖ * ‖q‖ ^ m :=
    ⟨Nat.rec ⟨fun _ => 0, fun s _ => ⟨hS.zero s, zero_mem _⟩, fun s l => by simpa using (hc s l).2⟩ next, fun s l x hx m => hn m _ s l x hx⟩
  choose! v hv using fun s l x hx => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun m => (u m).1 s x) _ _ q1 (hu s l x hx))
  have t : Tendsto (fun m : ℕ => ‖b‖ * ‖q‖ ^ m) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul ‖b‖
  have near (ε : ℝ) (e : 0 < ε) : ∃ m, ‖b * q ^ m‖ ≤ ε ∧ ∀ s, s.length + 1 = r → ∀ x ∈ V s, ‖v s x - (u m).1 s x‖ ≤ ε :=
    ((t.eventually_le_const e).and ((t.div_const (1 - ‖q‖)).eventually_le_const ((zero_div _).trans_lt e))).exists.imp fun m h =>
      ⟨by simpa using h.1, fun s l x hx => (dist_eq_norm' _ _).ge.trans
        ((dist_le_of_le_geometric_of_tendsto (f := fun m => (u m).1 s x) _ _ q1 (hu s l x hx) (hv s l x hx) m).trans h.2)⟩
  refine ⟨v, fun s l => ⟨cl s _ fun ε e => let ⟨m, h⟩ := near ε e; ⟨_, ((u m).2.1 s l).1, h.2 s l⟩,
    fun x hx => le_of_tendsto' (hv s l x hx).norm fun m => ((u m).2.1 s l).2 x hx⟩, fun s l x hx => le_of_forall_gt fun ε e => ?_⟩
  obtain ⟨a, a0, a1⟩ := NormedField.exists_norm_lt ℂ_[p] (norm_zero.ge.trans_lt e)
  obtain ⟨m, h1, h2⟩ := near _ a0
  have := (sm a (V s)).sub_mem (x := c s - cob (u m).1 s) (fun x hx => ((u m).2.2 s l x hx).trans h1)
    (cob_mem (c := fun t => v t - (u m).1 t) (s := s) fun t sub e x hx => h2 t (e.trans l) x (hV sub hx))
  rw [cob_sub, sub_sub_sub_cancel_right] at this
  exact (this x hx).trans_lt a1

theorem BEx.exact [Finite I] (h : BEx r S S' V a) (bd : ∀ s, ∀ F ∈ S s, ∃ b, ∀ x ∈ V s, ‖F x‖ ≤ b) (c : List I → T → ℂ_[p])
    (hc : ∀ s, s.length = r → c s ∈ S s) (z : ∀ s, s.length = r + 1 → cob c s ∈ sm a (V s)) :
    ∃ u : List I → T → ℂ_[p], (∀ s, s.length + 1 = r → u s ∈ S' s) ∧ ∀ s, s.length = r → c s - cob u s ∈ sm a (V s) := by
  choose f hf using fun s : List.Vector I r => bd _ _ (hc s.1 s.2)
  obtain ⟨M, hM⟩ := Finite.exists_le f
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm ℂ_[p] (max 0 M)
  rw [max_lt_iff] at hb
  exact (h b (norm_pos_iff.1 hb.1) c (fun s l => ⟨hc s l, fun x hx => (hf ⟨s, l⟩ x hx).trans ((hM _).trans hb.2.le)⟩) z).imp
    fun u h => ⟨fun s l => (h.1 s l).1, h.2⟩

theorem BEx.descend (h : BEx r S S' V a) (hV : ∀ {s t}, s ⊆ t → V t ⊆ V s) (hW : Cx W) (ρ : ℂ_[p] →+ ℂ_[p]) (hρ : ∀ x, ‖x‖ ≤ ‖a‖ → ‖ρ x‖ ≤ ‖a‖) (E : Set T)
    (fix : ∀ s, ∀ F ∈ W s, ∀ x ∈ V s ∩ E, ρ (F x) = F x ∧ ‖F x‖ ≤ 1) (norm : ∀ s, ∀ F ∈ W s, ∀ a, F ∈ sm a (V s ∩ E) → F ∈ sm a (V s))
    (ret : ∀ s, ∀ F ∈ S' s, F ∈ sm 1 (V s) → ∃ G ∈ W s, ∀ x ∈ V s ∩ E, G x = ρ (F x)) (c : List I → T → ℂ_[p])
    (hc : ∀ s, s.length = r → c s ∈ S s ∧ c s ∈ W s) (z : ∀ s, s.length = r + 1 → cob c s ∈ sm a (V s)) :
    ∃ u : List I → T → ℂ_[p], (∀ s, s.length + 1 = r → u s ∈ W s) ∧ ∀ s, s.length = r → c s - cob u s ∈ sm a (V s) := by
  obtain ⟨u, h1, h2⟩ := h 1 one_ne_zero c (fun s l => ⟨(hc s l).1, norm s _ (hc s l).2 1 fun x hx => (fix s _ (hc s l).2 x hx).2.trans norm_one.ge⟩) z
  choose! v hv e using fun s l => ret s _ (h1 s l).1 (h1 s l).2
  refine ⟨v, hv, fun s l => norm s _ (hW.sub s _ (hc s l).2 _ (cob_mem (S := hW.grp s) fun t sub e => hW.mono sub (hv t (e.trans l)))) a
    fun x hx => le_trans (congrArg _ ?_).le (hρ _ (h2 s l x hx.1))⟩
  simp only [Pi.sub_apply, cob_apply, map_sub, map_cob, (fix s _ (hc s l).2 x hx).1]
  exact congrArg _ (cob_congr fun t sub k => e t (k.trans l) x ⟨hV sub hx.1, hx.2⟩)

end ArtinSoluble.Z.K.TowerCechCohomology

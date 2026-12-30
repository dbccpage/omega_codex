import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
variable {k M H V : Type} [NontriviallyNormedField k]

theorem exists_of_graph [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V] (G : Submodule k (M × V)) (h : ∀ x ∈ G, x.1 = 0 → x.2 = 0) :
    ∃ L : M →ₗ[k] V, ∀ x ∈ G, L x.1 = x.2 := by
  obtain ⟨L, e⟩ := G.toLinearPMap.toFun.exists_extend
  refine ⟨L, fun x m => ?_⟩
  rw [← G.toLinearPMap_graph_eq h, LinearPMap.mem_graph_iff] at m
  obtain ⟨y, a, b⟩ := m
  rw [← a, ← b]; exact LinearMap.congr_fun e y

theorem exists_completion [AddCommGroup M] [Module k M] (q : Seminorm k M) (na : IsNonarchimedean q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace k H) (_ : IsUltrametricDist H) (_ : CompleteSpace H) (c : M →ₗ[k] H), ∀ x, ‖c x‖ = q x := by
  let _ : SeminormedAddCommGroup M := q.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace k M := ⟨fun a x => (map_smul_eq_mul q a x).le⟩
  refine ⟨UniformSpace.Completion M, inferInstance, inferInstance, IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b => ?_, inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := k)).toLinearMap, fun x => UniformSpace.Completion.norm_coe x⟩
  refine UniformSpace.Completion.induction_on₂ a b (isClosed_le (by fun_prop) (by fun_prop)) fun a b => ?_
  simp only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe]; exact na a b

theorem exists_banach [AddCommGroup M] [Module k M] (P : ℝ → M → Prop) (zero : ∀ B, P B 0) (add : ∀ {B x y}, P B x → P B y → P B (x + y))
    (smul : ∀ {B B' x} {c : k}, 0 < B → P B x → c ≠ 0 → ‖c‖ * B ≤ B' → P B' (c • x)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace k H) (_ : IsUltrametricDist H) (_ : CompleteSpace H) (c : M →ₗ[k] H) (S : Submodule k M),
      (∀ B > 0, ∀ x, P B x → x ∈ S ∧ ‖c x‖ ≤ B) ∧ ∀ x ∈ S, ‖c x‖ < 1 → P 1 x := by
  let A (x) := {B | 0 < B ∧ P B x}
  have mono {B B' x} (h : B ∈ A x) (l : B ≤ B') : B' ∈ A x := ⟨h.1.trans_le l, by simpa using smul (B' := B') h.1 h.2 one_ne_zero (by simpa)⟩
  have ad {B x y} (h : B ∈ A x) (h' : B ∈ A y) : B ∈ A (x + y) := ⟨h.1, add h.2 h'.2⟩
  have sm {B x} {c : k} (h : B ∈ A x) (c0 : c ≠ 0) : ‖c‖ * B ∈ A (c • x) := ⟨mul_pos (norm_pos_iff.2 c0) h.1, smul h.1 h.2 c0 le_rfl⟩
  let S : Submodule k M :=
    { carrier := {x | (A x).Nonempty}, zero_mem' := ⟨1, one_pos, zero _⟩
      add_mem' := fun ⟨B, h⟩ ⟨B', h'⟩ => ⟨_, ad (mono h (le_max_left B B')) (mono h' (le_max_right _ _))⟩
      smul_mem' := fun c x ⟨B, h⟩ => (eq_or_ne c 0).elim (fun e => ⟨1, one_pos, by simp [e, zero]⟩) fun c0 => ⟨_, sm h c0⟩ }
  have le {B x} (h : B ∈ A x) : sInf (A x) ≤ B := csInf_le ⟨0, fun _ h => h.1.le⟩ h
  have lt {B x} (m : x ∈ S) (h : sInf (A x) < B) : B ∈ A x := have ⟨_, a, b⟩ := exists_lt_of_csInf_lt m h; mono a b.le
  have nn (x) : 0 ≤ sInf (A x) := Real.sInf_nonneg fun _ h => h.1.le
  have z : sInf (A 0) = 0 := (nn _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun B h => le ⟨h, zero _⟩)
  have na : IsNonarchimedean fun x : S => sInf (A x) := fun x y =>
    le_of_forall_gt_imp_ge_of_dense fun B h => le (ad (lt x.2 (max_lt_iff.1 h).1) (lt y.2 (max_lt_iff.1 h).2))
  obtain ⟨H, i1, i2, i3, i4, c, e⟩ := exists_completion (k := k) (.ofSMulLE (fun x : S => sInf (A x)) z
    (fun x y => (na x y).trans (max_le_add_of_nonneg (nn _) (nn _))) fun c x => by
      by_cases c0 : c = 0
      · simp [c0, z]
      have pos := norm_pos_iff.2 c0
      exact (div_le_iff₀' pos).1 (le_csInf x.2 fun B h => (div_le_iff₀' pos).2 (le (sm h c0)))) na
  obtain ⟨c, rfl⟩ := c.exists_extend
  exact ⟨H, i1, i2, i3, i4, c, S, fun B b x h => ⟨⟨B, b, h⟩, (e ⟨x, B, b, h⟩).trans_le (le ⟨b, h⟩)⟩, fun x m h => (lt m ((e ⟨x, m⟩).ge.trans_lt h)).2⟩

variable [NormedAddCommGroup H] [NormedSpace k H] [IsUltrametricDist H] [NormedAddCommGroup V] [NormedSpace k V]
theorem extend_one (G : Submodule k (H × V)) {C : ℝ} (h : ∃ c ∈ Set.Ioo 0 C, ∀ a ∈ G, ‖a.2‖ ≤ c * ‖a.1‖) (x : H) :
    ∃ G' : Submodule k (H × V), (∃ c ∈ Set.Ioo 0 C, ∀ a ∈ G', ‖a.2‖ ≤ c * ‖a.1‖) ∧ G ≤ G' ∧ x ∈ closure (Prod.fst '' (G' : Set (H × V))) := by
  by_cases m : x ∈ closure (Prod.fst '' (G : Set (H × V)))
  · exact ⟨G, h, le_rfl, m⟩
  obtain ⟨c, ⟨c0, cC⟩, h⟩ := h
  obtain ⟨d, cd, dC⟩ := exists_between cC
  have d0 := c0.trans cd
  have ne := G.nonempty.image Prod.fst
  obtain ⟨_, ⟨b, hb, rfl⟩, lt⟩ := (Metric.infDist_lt_iff ne).1 (lt_mul_left ((Metric.infDist_pos_iff_notMem_closure ne).1 m) ((one_lt_div c0).2 cd))
  rw [div_mul_eq_mul_div, lt_div_iff₀' c0, dist_eq_norm] at lt
  refine ⟨G ⊔ k ∙ (x - b.1, 0), ⟨d, ⟨d0, dC⟩, fun _ hs => ?_⟩, le_sup_left,
    subset_closure ⟨_, Submodule.add_mem_sup hb (Submodule.mem_span_singleton_self _), add_sub_cancel _ _⟩⟩
  obtain ⟨a, ha, _, ht, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ht
  have key : c * ‖t • (x - b.1)‖ ≤ d * ‖a.1 + t • (x - b.1)‖ := by
    by_cases t0 : t = 0
    · simp only [t0, zero_smul, norm_zero, mul_zero]; positivity
    rw [show a.1 + t • (x - b.1) = t • (x - (b - t⁻¹ • a).1) by simp [smul_sub, t0]; abel, norm_smul, norm_smul, mul_left_comm c, mul_left_comm d]
    exact mul_le_mul_of_nonneg_left (lt.le.trans (mul_le_mul_of_nonneg_left
      ((Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ (G.sub_mem hb (G.smul_mem _ ha)))).trans_eq (dist_eq_norm _ _)) d0.le)) (norm_nonneg _)
  have u := IsUltrametricDist.norm_add_le_max (a.1 + t • (x - b.1)) (-(t • (x - b.1)))
  rw [add_neg_cancel_right, norm_neg] at u
  simp only [Prod.smul_mk, smul_zero, Prod.snd_add, add_zero, Prod.fst_add]
  rcases le_max_iff.1 u with u | u
  · exact (h a ha).trans (by gcongr)
  · exact (h a ha).trans (le_trans (by gcongr) key)

theorem exists_extension [CompleteSpace H] [CompleteSpace V] (G : Submodule k (H × V)) (h : ∀ a ∈ G, ‖a.1‖ < 1 → ‖a.2‖ ≤ 1) {X : Set H} (hX : X.Countable) :
    ∃ (L : H →ₗ[k] V) (S : Submodule k H), IsClosed (S : Set H) ∧ X ⊆ S ∧ (∀ a ∈ G, L a.1 = a.2) ∧ ContinuousOn L S ∧ ∃ C > 0, ∀ x ∈ S, ‖L x‖ ≤ C * ‖x‖ := by
  obtain ⟨x, hx⟩ := Set.countable_iff_exists_subset_range.1 hX
  obtain ⟨t, t1⟩ := NormedField.exists_one_lt_norm k
  have t0 := one_pos.trans t1
  have h0 : ∃ c ∈ Set.Ioo 0 (3 * ‖t‖), ∀ a ∈ G, ‖a.2‖ ≤ c * ‖a.1‖ := ⟨2 * ‖t‖, ⟨by positivity, by linarith⟩, fun a m => le_of_not_gt fun lt => by
    obtain ⟨d, d0, u, l, -⟩ := rescale_to_shell t1 (mul_pos two_pos t0) (norm_pos_iff.1 (lt.trans_le' (by positivity)))
    rw [mul_div_cancel_right₀ _ t0.ne'] at l
    refine one_lt_two.not_ge (l.trans (h _ (G.smul_mem d m) ?_))
    rw [norm_smul] at u; rw [Prod.smul_fst, norm_smul]
    nlinarith [mul_lt_mul_of_pos_left lt (norm_pos_iff.2 d0)]⟩
  choose! f f1 f2 f3 using fun G : Submodule k (H × V) => extend_one G (C := 3 * ‖t‖)
  let g (n : ℕ) : Submodule k (H × V) := Nat.rec G (fun n G => f G (x n)) n
  have b (n) : ∃ c ∈ Set.Ioo 0 (3 * ‖t‖), ∀ a ∈ g n, ‖a.2‖ ≤ c * ‖a.1‖ := Nat.rec h0 (fun n ih => f1 _ ih _) n
  let T := (⨆ n, g n).topologicalClosure
  have le (n) : g n ≤ T := (le_iSup g n).trans (Submodule.le_topologicalClosure _)
  have B : (T : Set (H × V)) ⊆ {a | ‖a.2‖ ≤ 3 * ‖t‖ * ‖a.1‖} := closure_minimal (fun a m => by
    obtain ⟨n, m⟩ := (Submodule.mem_iSup_of_directed g (monotone_nat_of_le_succ fun n => f2 _ (b n) _).directed_le).1 m
    obtain ⟨c, l, h⟩ := b n
    exact (h a m).trans (mul_le_mul_of_nonneg_right l.2.le (norm_nonneg _))) (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨L, e⟩ := exists_of_graph T fun a m z => by simpa [z] using B m
  let π : T →L[k] H := ContinuousLinearMap.fst k H V ∘L T.subtypeL
  have bd : ∀ x ∈ LinearMap.range π.toLinearMap, ‖L x‖ ≤ 3 * ‖t‖ * ‖x‖ := by rintro _ ⟨a, rfl⟩; exact (congrArg norm (e _ a.2)).trans_le (B a.2)
  have cl : IsClosed (Set.range π) := (π.antilipschitz_of_bound (K := 3 * ‖t‖₊) fun a =>
    max_le (le_mul_of_one_le_left (norm_nonneg _) (by push_cast; linarith)) (B a.2)).isClosed_range π.uniformContinuous
  refine ⟨L, LinearMap.range π.toLinearMap, cl, hx.trans (Set.range_subset_iff.2 fun n => ?_), fun a m => e a (le 0 m), ?_, _, by positivity, bd⟩
  · exact closure_minimal (t := Set.range π) (Set.image_subset_iff.2 fun a m => ⟨⟨a, le (n + 1) m⟩, rfl⟩) cl (f3 _ (b n) (x n))
  · exact ((lipschitzOnWith_iff_norm_sub_le (C := 3 * ‖t‖₊)).2 fun a ha b hb => by rw [← map_sub]; exact bd _ (sub_mem ha hb)).continuousOn

variable {J : Type} [LinearOrder J] [Fintype J]
def rk (j : J) : ℕ := (Finset.univ.filter (· < j)).card
theorem rk_mono : StrictMono (rk (J := J)) := fun i j h =>
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a m => by simp at m ⊢; exact m.trans h).2 ⟨i, by simpa, by simp⟩)
theorem rk_lt (j : J) : rk j < Fintype.card J := Finset.card_lt_univ_of_notMem (x := j) (by simp)

def ins (o : J → ℕ) (j : J) (a : Option J) : k := a.elim 1 fun i => if i < j ∧ o j < o i then 1 else 0

theorem exists_pos_embedding_ins (o : J → ℕ) : ∃ o' : J ↪ ℕ, (∀ j, 0 < o' j) ∧ ins (k := k) o = ins o' := by
  let f (j) := o j * Fintype.card J + rk j + 1
  have lt {i j} (h : o j < o i) : f j < f i := by have := rk_lt j; simp only [f]; nlinarith [Nat.zero_le (rk i)]
  have ge {i j} (l : i < j) (h : ¬o j < o i) : f i < f j := by have := rk_mono l; have := Nat.mul_le_mul_right (Fintype.card J) (not_lt.1 h); simp only [f]; omega
  refine ⟨⟨f, .of_lt_imp_ne fun i j l => (em (o j < o i)).elim (fun h => (lt h).ne') fun h => (ge l h).ne⟩, fun _ => Nat.succ_pos _, funext₂ fun j a => ?_⟩
  cases a
  exacts [rfl, if_congr (and_congr_right fun l => ⟨lt, not_imp_not.1 fun h => (ge l h).asymm⟩) rfl rfl]

theorem tendsto_forest (m : ℕ → MultilinearMap k (fun _ : J => Option J → k) V) {v : V} (h : ∀ o : J ↪ ℕ, Tendsto (m · (ins o)) atTop (𝓝 v))
    {par : J → Option J} (ok : ∀ j i, par j = some i → i < j) :
    Tendsto (m · fun j => Pi.single (par j) 1) atTop (𝓝 (if par = fun _ => none then v else 0)) := by
  let w (S : Finset J) (o : J → ℕ) (j : J) : Option J → k := if j ∈ S then Pi.single (par j) 1 else ins o j
  suffices ∀ S : Finset J, (∀ i ∈ S, ∀ j, i < j → j ∈ S) → ∀ o, Tendsto (m · (w S o)) atTop (𝓝 (if ∀ j ∈ S, par j = none then v else 0)) by
    simpa [w, funext_iff] using this .univ (by simp) 0
  intro S
  induction S using Finset.induction_on_min with
  | empty => intro _ o; obtain ⟨o', -, e⟩ := exists_pos_embedding_ins (k := k) o; simpa [w, e] using h o'
  | insert j S lt ih =>
    intro up o₀
    obtain ⟨o, pos, e⟩ := exists_pos_embedding_ins (k := k) o₀
    have jS : j ∉ S := fun h => (lt j h).false
    replace ih (n : ℕ) := ih (by grind) (Function.update o j n)
    have E (n) : w S (Function.update o j n) = Function.update (w S o) j fun a => a.elim 1 fun i => if i < j ∧ n < o i then 1 else 0 := by
      have := up j (Finset.mem_insert_self _ _)
      ext i (_ | a) <;> simp only [w, Function.update_apply, ite_apply, ins, Option.elim] <;> clear ih h e pos ok up <;> grind
    rw [show w (insert j S) o₀ = Function.update (w S o) j (Pi.single (par j) 1) by ext1 i; by_cases h : i = j <;> simp [w, e, h]]
    simp only [E, Finset.forall_mem_insert] at ih ⊢
    rcases q : par j with _ | i
    · simp only [true_and]
      refine (ih (Finset.univ.sup o)).congr fun n => ?_
      congr 2; ext (_ | a)
      · simp
      · simp [(Finset.le_sup (f := o) (Finset.mem_univ a)).not_gt]
    · have := (ih (o i - 1)).sub (ih (o i))
      simp only [sub_self, ← MultilinearMap.map_update_sub, reduceCtorEq, false_and, if_false] at this ⊢
      refine this.congr fun n => ?_
      congr 2; ext (_ | a)
      · simp
      by_cases ai : a = i
      · simp [ai, ok j i q, pos]
      have := o.injective.ne ai
      simp [ai, show o i - 1 < o a ↔ o i < o a by omega]
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals

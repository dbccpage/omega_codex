import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.LocalBound
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Density

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Support Set Filter Topology

class Values.IsComplete (E : Type*) [Values E] : Prop where
  out {x : ℕ → E} {C : E} : (∀ i j, i ≤ j → |x j - x i| ≤ (i + 1 : ℝ)⁻¹ • C) → ∃ y, ∀ i : ℕ, |y - x i| ≤ (i + 1 : ℝ)⁻¹ • C

instance : Values.IsComplete ℝ where
  out {x C} h :=
    (cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := x) _ (fun i j l => (abs_sub_comm ..).trans_le (h i j l))
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C))).imp fun _ t i =>
      le_of_tendsto (t.sub_const _).abs (eventually_atTop.2 ⟨i, h i⟩)

namespace Half
variable {n j : ℕ} {P β : Type} [Divisors P] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) {c : P → Chain n} {w : ℝ}
  {u v : P → ℝ} {l m : Multiset (P → ℝ)} {K : Set (Fin (j + 1) → Fin n → 𝔸)}

theorem proper_add (h : S.Proper (u ::ₘ l)) (k : S.Proper (v ::ₘ l)) : S.Proper ((u + v) ::ₘ l) := by
  obtain ⟨a, x, R, Y, s, A⟩ := h.vertical
  obtain ⟨b, y, T, Z, t, B⟩ := k.vertical
  obtain ⟨d, m, x, y⟩ := S.directed a x b y
  refine ⟨Multiset.forall_mem_cons.2 ((Multiset.forall_mem_cons.1 h.div).imp_left (·.add (k.div v (by simp)))), d, m, |R| + |T|, _, s.abs.add t.abs, fun p => ?_⟩
  have le (R : ℝ) (Z : P → ℝ) : |(R • S.band + Z) p| ≤ |R| * S.band p + |Z p| := by
    dsimp; grw [abs_add_le, abs_mul, abs_of_nonneg (S.band_nonneg p)]
  have e := abs_le.1 (le R Y)
  have f := abs_le.1 (le T Z)
  have g : ((|R| + |T|) • S.band + (|Y| + |Z|)) p = (|R| + |T|) * S.band p + (|Y p| + |Z p|) := rfl
  specialize A p
  specialize B p
  simp only [Multiset.mem_cons, exists_eq_or_imp] at A B ⊢
  obtain A | A | ⟨q, m, A⟩ := A
  exacts [.inl (by linarith [x p]), B.imp (fun _ => by linarith [y p]) (.imp (fun _ => (abs_add_le ..).trans (by linarith))
    (.imp fun _ => .imp_right fun _ => by linarith)), .inr (.inr ⟨q, m, by linarith⟩)]

theorem deg_sum (d : ∀ u ∈ l, S.IsDiv u) (s : Finset β) {u : β → P → ℝ} (h : ∀ b, S.Proper (u b ::ₘ l)) :
    S.Proper ((∑ b ∈ s, u b) ::ₘ l) ∧ I.deg ((∑ b ∈ s, u b) ::ₘ l) = ∑ b ∈ s, I.deg (u b ::ₘ l) := by
  induction s using Finset.cons_induction with
  | empty =>
    have N : S.Null (0 ::ₘ l) := null_of_small .zero (by simp)
    have D := Multiset.forall_mem_cons.2 ⟨IsDiv.zero, d⟩
    exact ⟨⟨D, N.vertical⟩, I.null D N⟩
  | cons b s _ ih => simpa only [Finset.sum_cons, ← ih.2] using ⟨proper_add (h b) ih.1, I.add (h b) ih.1⟩

omit [Divisors P] in
theorem factors_succ (g : Fin (j + 1) → Test (Fin n) ℝ) : factors c w .univ g = halves c w (g 0) ::ₘ factors c w .univ fun i : Fin j => g i.succ := by
  simp [factors]

theorem proper_weaken (h : S.Proper l) (d : ∀ u ∈ m, S.IsDiv u) : S.Proper (m + l) :=
  ⟨fun u x => (Multiset.mem_add.1 x).elim (d u) (h.div u), isLower_vertical h.vertical (.of_subset fun _ => by simp +contextual)⟩

variable [HasField n] (h : Leg S c w)
include h

theorem deg_factors_sum [Fintype β] (d : ∀ u ∈ l, S.IsDiv u) {g : Fin j → β → Test (Fin n) ℝ}
    (V : ∀ b : Fin j → β, S.Proper (factors c w .univ (fun i => g i (b i)) + l)) : S.Proper (factors c w .univ (fun i => ∑ b, g i b) + l) ∧
    I.deg (factors c w .univ (fun i => ∑ b, g i b) + l) = ∑ b : Fin j → β, I.deg (factors c w .univ (fun i => g i (b i)) + l) := by
  induction j generalizing l with
  | zero => simpa [factors] using V finZeroElim
  | succ j ih =>
    have H (a : β) := ih (g := fun i => g i.succ) (Multiset.forall_mem_cons.2 ⟨h.isDiv (g 0 a), d⟩) fun b => by
      simpa [factors_succ] using V (Fin.cons a b)
    simp only [Multiset.add_cons] at H
    rw [← (Fin.consEquiv fun _ => β).sum_comp]
    simpa [factors_succ, Fintype.sum_prod_type, (H _).2] using deg_sum I (by simpa [factors, or_imp, forall_and, h.isDiv, -map_sum]) .univ (H · |>.1)

omit h [HasField n] in
theorem tensors_mono {K'} (s : K ⊆ K') : tensors I c w l K ≤ tensors I c w l K' :=
  Submodule.span_mono fun _ => .imp fun _ => .imp_left fun h v z => s (h v z)

theorem tensors_empty (d : ∀ u ∈ l, S.IsDiv u) : tensors (ι := Fin (j + 1)) I c w l ∅ = ⊥ := Submodule.span_eq_bot.2 fun _ ⟨g, s, e⟩ => by
  obtain ⟨i, z⟩ := (tensor_cases g).elim id fun all => ⟨0, Test.ext fun y => by_contra fun z => (all 0 y z).elim fun v e => s v e.1⟩
  exact e ▸ (deg_of_zero h d z).2

theorem tame_compact (d : ∀ u ∈ l, S.IsDiv u) (k : IsCompact K) (s : K ⊆ domain S c w l) : Tame I c w l K := by
  obtain ⟨β, _, ω, pos, le, one, loc⟩ := exists_partition k fun v m => exists_tame I h (s m)
  have T (b : Fin (j + 1) → β) : Tame I c w l {v | tensor (ω ∘ b) v ≠ 0 ∧ v ∈ K} := by
    obtain e | ⟨v, z, m⟩ := eq_empty_or_nonempty {v | tensor (ω ∘ b) v ≠ 0 ∧ v ∈ K}
    · refine e ▸ ⟨fun {g} s => ?_, fun _ => ⟨0, fun m _ dom z mem => ?_⟩⟩
      · obtain ⟨i, z⟩ := (tensor_cases g).elim id fun all => ⟨0, Test.ext fun y => by_contra fun z => (all 0 y z).elim fun v e => s v e.1⟩
        exact (deg_of_zero (I := I) h d z).1
      · rw [tensors_empty I h fun u x => (Multiset.mem_add.1 x).elim (dom u · |>.isDiv) (d u)] at mem
        simp [show z = 0 from mem]
    obtain ⟨U, t, s⟩ := loc b v m z
    exact ⟨fun m => t.proper fun v z => s v (m v z).1, fun c => (t.le c).imp fun _ b m x y z mem => b m x y z (tensors_mono I (fun v m => s v m.1) mem)⟩
  have mul (b : Fin (j + 1) → β) (g : Fin (j + 1) → Test (Fin n) ℝ) : tensor (fun i => (ω (b i)).mul (g i)) = tensor (ω ∘ b) * tensor g :=
    funext fun _ => Finset.prod_mul_distrib
  have sub {g} (s : ∀ v, tensor g v ≠ 0 → v ∈ K) (b : Fin (j + 1) → β) (v) (z : tensor (fun i => (ω (b i)).mul (g i)) v ≠ 0) :=
    (mul_ne_zero_iff.1 (mul b g ▸ z)).imp_right (s v)
  have key {g m} (s : ∀ v, tensor g v ≠ 0 → v ∈ K) (dm : ∀ u ∈ m, S.IsDiv u) : S.Proper (factors c w .univ g + (m + l)) ∧
      I.deg (factors c w .univ g + (m + l)) = ∑ b : Fin (j + 1) → β, I.deg (factors c w .univ (fun i => (ω (b i)).mul (g i)) + (m + l)) := by
    have D : ∀ u ∈ m + l, S.IsDiv u := fun u x => (Multiset.mem_add.1 x).elim (dm u) (d u)
    obtain ⟨i, z⟩ | all := tensor_cases g
    · exact (deg_of_zero (I := I) h D z).imp_right fun e => (Prod.mk_eq_zero.1 e).2.trans
        (Finset.sum_eq_zero fun b _ => (Prod.mk_eq_zero.1 (deg_of_zero (i := i) h D (by ext; simp [z])).2).2).symm
    have e (i : Fin (j + 1)) : ∑ b, (ω b).mul (g i) = g i := Test.ext fun y => by
      by_cases z : g i y = 0
      · simp [z]
      · obtain ⟨v, ne, rfl⟩ := all i y z
        simp [← Finset.sum_mul, one v (s v ne)]
    simpa only [e] using deg_factors_sum I h D (g := fun i b => (ω b).mul (g i)) fun b => add_left_comm m _ l ▸ proper_weaken ((T b).proper (sub s b)) dm
  refine ⟨fun s => by simpa using (key (m := 0) s (by simp)).1, fun cH => ?_⟩
  choose B hB using fun b => (T b).le cH
  refine ⟨∑ b, B b, fun m card dom z mem ε hε small => ?_⟩
  obtain ⟨y, e, H⟩ : ∃ y : _ → E, z.2 = ∑ b, y b ∧ ∀ b, (tensor (ω ∘ b) * z.1, y b) ∈ tensors I c w (m + l) {v | tensor (ω ∘ b) v ≠ 0 ∧ v ∈ K} := by
    clear small
    induction mem using Submodule.span_induction with
    | mem z x =>
      obtain ⟨g, s, rfl⟩ := x
      exact ⟨_, (key s fun u x => (dom u x).isDiv).2, fun b => Submodule.subset_span ⟨_, sub s b, by rw [mul]⟩⟩
    | zero => exact ⟨0, by simp, fun _ => by simpa using! zero_mem _⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨y, e, a⟩, y', e', b⟩ := And.intro a b
      exact ⟨y + y', by simp [e, e', Finset.sum_add_distrib], fun i => by simpa [mul_add] using add_mem (a i) (b i)⟩
    | smul t _ _ a =>
      obtain ⟨y, e, a⟩ := a
      exact ⟨t • y, by simp [e, Finset.smul_sum], fun i => by simpa using Submodule.smul_mem _ t (a i)⟩
  rw [e, Finset.smul_sum]
  refine (Finset.le_sum_of_subadditive abs abs_zero.le abs_add_le ..).trans (Finset.sum_le_sum fun b _ => hB b m card dom _ (H b) ε hε fun v => ?_)
  exact (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((Finset.abs_prod ..).trans_le (Finset.prod_le_one₀ (by simp) fun i _ =>
    (abs_of_nonneg (pos ..)).trans_le ((Finset.single_le_sum (fun b _ => pos b (v i)) (Finset.mem_univ _)).trans (le _))))).trans (small v))

variable (c w) in
structure IsMeasure (l : Multiset (P → ℝ)) (ν : ((Fin (j + 1) → Fin n → 𝔸) → ℝ) →ₗ[ℝ] E) : Prop where
  bounded : IsBounded (domain S c w l) ν
  eq {K : Set (Fin (j + 1) → Fin n → 𝔸)} : (∀ u ∈ l, S.IsDiv u) → IsCompact K → K ⊆ domain S c w l → ∀ z ∈ tensors I c w l K, ν z.1 = z.2

omit h [HasField n] in
theorem exists_tensors {K' f} (k : IsCompact K) (s : K ⊆ interior K') (hf : IsWeight K f) (c w l) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ tensors I c w l K', IsWeight K' z.1 ∧ ∀ v, |f v - z.1 v| ≤ ε := by
  obtain ⟨_, ⟨⟨z, m, rfl⟩, a⟩, b⟩ := exists_near (G := (· = K')) k hf (fun v m => ⟨_, mem_interior_iff_mem_nhds.1 (s m), rfl⟩) hε
    (R := (tensors I c w l K').map (.fst ..) ⊓ onSet K') fun U g e s => ⟨⟨_, Submodule.subset_span ⟨g, e ▸ s, rfl⟩, rfl⟩, tensor_mem (e ▸ s)⟩
  exact ⟨z, m, a, b⟩

theorem exists_isMeasure [Values.IsComplete E] (l j) : ∃ ν, IsMeasure (j := j) I c w l ν := by
  by_cases d : ∀ u ∈ l, S.IsDiv u
  swap
  · exact ⟨0, .zero, fun x => (d x).elim⟩
  have bound {K : Set (Fin (j + 1) → Fin n → 𝔸)} (k : IsCompact K) (s : K ⊆ domain S c w l) :
      ∃ B, ∀ z ∈ tensors I c w l K, ∀ ε : ℝ, 0 < ε → (∀ v, |z.1 v| ≤ ε) → |z.2| ≤ ε • B :=
    ((tame_compact I h d k s).le (.of_convex .zero)).imp fun B b => zero_add l ▸ b 0 (by simp) (by simp)
  let R : Submodule ℝ (((Fin (j + 1) → Fin n → 𝔸) → ℝ) × E) :=
    { carrier := {y | ∃ K, IsCompact K ∧ K ⊆ domain S c w l ∧ ∃ (A : ℝ) (C : E), ∀ i : ℕ, ∃ z ∈ tensors I c w l K,
        (∀ v, |y.1 v - z.1 v| ≤ (i + 1 : ℝ)⁻¹ * A) ∧ |y.2 - z.2| ≤ (i + 1 : ℝ)⁻¹ • C}
      zero_mem' := ⟨∅, by simp, by simp, 0, 0, fun _ => ⟨0, by simp⟩⟩
      add_mem' := fun ⟨K, k, s, A, C, H⟩ ⟨K', k', s', A', C', H'⟩ => ⟨_, k.union k', union_subset s s', A + A', C + C', fun i =>
        have ⟨z, m, a, b⟩ := H i
        have ⟨z', m', a', b'⟩ := H' i
        ⟨z + z', add_mem (tensors_mono I subset_union_left m) (tensors_mono I subset_union_right m'),
          fun v => by dsimp; grw [add_sub_add_comm, abs_add_le, a, a', mul_add], by dsimp; grw [add_sub_add_comm, abs_add_le, b, b', smul_add]⟩⟩
      smul_mem' := fun t _ ⟨K, k, s, A, C, H⟩ => ⟨K, k, s, |t| * A, |t| • C, fun i =>
        have ⟨z, m, a, b⟩ := H i
        ⟨t • z, Submodule.smul_mem _ t m, fun v => by dsimp; grw [← mul_sub, abs_mul, a, mul_left_comm],
          by dsimp; grw [← smul_sub, Values.abs_smul_le, b, smul_comm]⟩⟩ }
  have graph (y) (m : y ∈ R) (e : y.1 = 0) : y.2 = 0 := by
    obtain ⟨K, k, s, A, C, H⟩ := m
    obtain ⟨B, hB⟩ := bound k s
    refine Values.eq_zero (y := |C + max A 1 • B|) fun ε hε => ?_
    obtain ⟨i, lt⟩ := exists_nat_one_div_lt hε
    obtain ⟨z, m, a, b⟩ := H i
    grw [← sub_add_cancel y.2 z.2, abs_add_le, b, hB z m ((i + 1 : ℝ)⁻¹ * max A 1) (by positivity) fun v => by grw [← le_max_left, ← a v]; simp [e],
      mul_smul, ← smul_add]
    exact smul_le_smul (by simpa using lt.le) (le_abs_self _) (by positivity) (abs_nonneg _)
  obtain ⟨ν, hν⟩ := R.toLinearPMap.toFun.exists_extend
  have eq {y} (m : y ∈ R) : ν y.1 = y.2 := by
    obtain ⟨x, a, b⟩ := R.toLinearPMap.mem_graph_iff.1 ((R.toLinearPMap_graph_eq graph).ge m)
    exact a ▸ b ▸ LinearMap.congr_fun hν x
  refine ⟨ν, fun K s k => ?_, fun _ k s z m => eq ⟨_, k, s, 0, 0, fun _ => ⟨z, m, by simp⟩⟩⟩
  obtain ⟨K', k', sub, s⟩ := exists_compact_between k isOpen_domain s
  obtain ⟨B, hB⟩ := bound k' s
  refine ⟨(2 : ℝ) • B + (2 : ℝ) • B, fun f hf le => ?_⟩
  choose z m _ near using fun i : ℕ => exists_tensors I k sub hf c w l (ε := (i + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨y, lim⟩ := Values.IsComplete.out (x := (z · |>.2)) (C := (2 : ℝ) • B) fun i k o => by
    rw [smul_smul]
    exact hB _ (sub_mem (m k) (m i)) _ (by positivity) fun v => by dsimp; grw [abs_sub_le _ (f v), abs_sub_comm, near, near, ← o, mul_two]
  grw [show ν f = y from eq (y := (f, y)) ⟨K', k', s, 1, _, fun i => ⟨_, m i, by simpa using near i, lim i⟩⟩, ← sub_add_cancel y (z 0).2, abs_add_le, lim,
    hB _ (m 0) 2 two_pos fun v => by grw [← sub_sub_cancel (f v) ((z 0).1 v), abs_sub, near, le]; norm_num]
  simp

theorem exists_bound_cons (d : ∀ u ∈ l, S.IsDiv u) (k : IsCompact K) (s : K ⊆ domain S c w l) (H) :
    ∃ C, ∀ u ν f, S.Dom H u → IsMeasure I c w (u ::ₘ l) ν → IsWeight K f → (∀ v, |f v| ≤ 1) → |ν f| ≤ C := by
  by_cases cH : S.Convex H
  swap
  · exact ⟨0, fun _ _ _ d => (cH d.convex).elim⟩
  obtain ⟨K', k', sub, s⟩ := exists_compact_between k isOpen_domain s
  obtain ⟨B, hB⟩ := (tame_compact I h d k' s).le cH
  refine ⟨B, fun u ν f dom M hf le => ?_⟩
  have s' : K' ⊆ domain S c w (u ::ₘ l) := fun v m => (s m).imp fun g => .imp_right fun V => by simpa using proper_cons V dom.isDiv
  obtain ⟨C, hC⟩ := M.bounded K' s' k'
  refine sub_nonpos.1 (Values.archimedean (y := C + B) fun ε hε => ?_)
  obtain ⟨z, m, wz, near⟩ := exists_tensors I k sub hf c w (u ::ₘ l) hε
  have := ((hf.mono (sub.trans interior_subset)).sub wz).abs_le hC hε.le near
  rw [map_sub, M.eq (Multiset.forall_mem_cons.2 ⟨dom.isDiv, d⟩) k' s' z m] at this
  grw [← sub_add_cancel (ν f) z.2, abs_add_le, this, hB {u} le_rfl (by simpa) z m (1 + ε) (by positivity) fun v => by
    grw [← sub_sub_cancel (f v) (z.1 v), abs_sub, near, le]]
  exact le_of_eq (by module)

end Half
end FormsAsCovers.Boundary

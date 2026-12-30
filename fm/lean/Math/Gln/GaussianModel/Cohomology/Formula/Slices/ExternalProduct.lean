import Gln.GaussianModel.Cohomology.Formula.Slices.Bogomolov

namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Filter Finset Function
open RamanujanBound (IsHard)
variable {R N J ι : Type} [OpField R] [Ring N] [Norm N] [Neumann N] {ρ : R →+* N} {F : Set Site} {G : (R → ℝ) → ℝ} {A C X : Submodule N N}

theorem IsGain.le_add {z : J → R} {P} (h : IsGain F z P G) (a : Definable (allWords ρ F z) A) (c : Definable (allWords ρ F z) C) (w : Definable (allWords ρ F z) X)
    (dist : A ⊓ (C ⊔ X) ≤ A ⊓ X ⊔ C) :
    G (fun f => exc (img A (ρ f)) C) ≤ G (fun f => exc (img A (ρ f)) (C ⊔ X)) + G fun f => exc (img (A ⊓ X) (ρ f)) C := by
  induction h with
  | add _ _ p q => linarith
  | @single r f h i =>
    have k {U} := h.keeps (ρ := ρ) (U := U) le_rfl
    have e : exc (img A (ρ f)) (C ⊔ X) = exc (img A (ρ f)) (A ⊓ X ⊔ C) := (relDim_mono le_rfl (sup_le (inf_le_right.trans le_sup_right) le_sup_left)).antisymm
      ((relDim_mono le_rfl ((inf_le_inf_right _ (mem_keeping.1 (k a))).trans dist)).trans_eq relDim_inf_self)
    simp only [e, ← mul_add]
    rcases lt_or_ge 0 r with p | p
    · rw [← rank_sup_of_idem (by rw [← map_mul, i (.inr p)]) (k (a.inf w)) (k c), sup_inf_self]
    have := add_le_rank (U := A ⊔ C) le_sup_right (sup_le_sup_right inf_le_left _) (k ((a.inf w).sup c))
    rw [rank_sup (k c) le_rfl, rank_sup (k c) le_rfl, rank_sup (k c) le_sup_right] at this
    exact mul_le_mul_of_nonpos_left this p

variable {S : ι → Set Site} {z : ι → J → R} {x y : ι → R} {lo hi η δ : ℝ} {m : ℕ} {W : ι → ℕ → Submodule N N}

variable (ρ F S z x y lo η δ m W) in
structure Chains : Prop where
  formula (i k) : IsFormula (allWords ρ F (uncurry z)) (W i (k + 1)) (W i k)
  thin (i) : ∀ k < m, Between (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (lo + k * η) (lo + ↑(k + 1) * η) δ (W i (k + 1)) (W i k)
  idem (i k) : ∃ E : N, E * E = E ∧ N ∙ E = W i k ∧ ∀ j ≠ i, E ∈ off ρ (S j) ∧ ∀ l, E ∈ keeping (W j l)

omit [Norm N] [Neumann N] in
theorem mem_span_idem {E v : N} (i : E * E = E) : v ∈ N ∙ E ↔ v * E = v :=
  Submodule.mem_span_singleton.trans ⟨by rintro ⟨a, rfl⟩; rw [smul_eq_mul, mul_assoc, i], fun h => ⟨v, h⟩⟩

variable [Fintype ι] [DecidableEq ι]

namespace Chains
variable (w : Chains ρ F S z x y lo η δ m W)
include w

theorem between (h : IsReps F S z x y) (a : ι → ℕ) {i} (l : a i < m) :
    Between (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (lo + a i * η) (lo + ↑(a i + 1) * η) δ (⨅ j, W j (a j + 1)) (⨆ j, W j (a j)) := by
  have key (s : Finset ι) : SubBounded (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (lo + a i * η) δ (W i (a i + 1)) (s.sup (fun j => W j (a j)) ⊔ W i (a i)) ∧
      Bounded (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (lo + ↑(a i + 1) * η) δ (s.inf (fun j => W j (a j + 1)) ⊓ W i (a i + 1)) (W i (a i)) := by
    induction s using Finset.induction with
    | empty => simpa only [sup_empty, inf_empty, bot_sup_eq, top_inf_eq] using! w.thin i _ l
    | insert j s n k =>
      rw [sup_insert, inf_insert, sup_assoc, inf_assoc]
      rcases eq_or_ne i j with rfl | ne
      · rwa [sup_eq_right.2 le_sup_right, inf_eq_right.2 inf_le_right]
      constructor
      · obtain ⟨E, idem, e, o⟩ := w.idem j (a j)
        have m := sub_mem (one_mem _) (o i ne).1
        have keep := keeping_sup (sup_induction (p := (E ∈ keeping ·)) (s := s) (f := fun j => W j (a j)) (mem_keeping.2 img_bot.le) (fun _ p _ => keeping_sup p)
          fun b m => (o b (ne_of_mem_of_not_mem m n)).2 _) ((o i ne).2 (a i))
        convert k.1.pre (mem_words m) (commute_off m (h.rep i).isHom_x.lies).symm (commute_off m (h.rep i).isHom_y.lies).symm (sub_mem (one_mem _) ((o i ne).2 _)) using 1
        rw [← e]
        exact le_antisymm (sup_le (fun v m => by simp [mul_sub, (mem_span_idem idem).1 m]) (sub_mem (one_mem _) keep))
          fun v m => Submodule.mem_sup.2 ⟨v * E, Submodule.mem_span_singleton.2 ⟨v, rfl⟩, v * (1 - E), m, by noncomm_ring⟩
      obtain ⟨E, idem, e, o⟩ := w.idem j (a j + 1)
      have m := (o i ne).1
      have keep := keeping_inf (inf_induction (p := (E ∈ keeping ·)) (s := s) (f := fun j => W j (a j + 1)) (mem_keeping.2 le_top) (fun _ p _ => keeping_inf p)
        fun b m => (o b (ne_of_mem_of_not_mem m n)).2 _) ((o i ne).2 (a i + 1))
      convert k.2.img (mem_words m) (commute_off m (h.rep i).isHom_x.lies).symm (commute_off m (h.rep i).isHom_y.lies).symm ((o i ne).2 _) using 1
      rw [← e]
      exact le_antisymm (fun v m => ⟨v, m.2, (mem_span_idem idem).1 m.1⟩) (le_inf ((img_mono le_top).trans_eq img_top) (mem_keeping.1 keep))
  have := key univ
  rw [sup_univ_eq_iSup, inf_univ_eq_iInf, sup_eq_left.2 (le_iSup (fun j => W j (a j)) i), inf_eq_left.2 (iInf_le (fun j => W j (a j + 1)) i)] at this
  exact ⟨fun X d l => this.1 X d (l.trans (iInf_le _ i)), fun X d l => this.2 X d (iSup_le_iff.1 l i)⟩

theorem le_of_boxes (hG : IsGain F (uncurry z) False G) {c : ℝ} (c0 : 0 ≤ c)
    (unit : ∀ a : ι → ℕ, (∀ i, a i < m) → G (fun f => exc (img (⨅ i, W i (a i + 1)) (ρ f)) (⨆ i, W i (a i))) ≤ c) (n : ℕ) (a b : ι → ℕ)
    (l : ∀ i, a i < b i ∧ b i ≤ m) (size : ∑ i, (b i - a i) < n) : G (fun f => exc (img (⨅ i, W i (b i)) (ρ f)) (⨆ i, W i (a i))) ≤ 2 ^ n * c := by
  induction n generalizing a b with
  | zero => omega
  | succ n k =>
    by_cases! e : ∀ i, b i = a i + 1
    · obtain rfl := funext e
      exact (unit a fun i => (l i).2).trans (le_mul_of_one_le_left c0 (one_le_pow₀ one_le_two))
    obtain ⟨i, e⟩ := e
    have mono (i) : Monotone (W i) := monotone_nat_of_le_succ fun k => (w.formula i k).le
    have p := k (update a i (a i + 1)) b (by clear * - l e; grind) ((sum_lt_sum (by clear * - l e; grind) ⟨i, by clear * - l e; grind⟩).trans_le (Nat.le_of_lt_succ size))
    have q := k a (update b i (a i + 1)) (by clear * - l e; grind) ((sum_lt_sum (by clear * - l e; grind) ⟨i, by clear * - l e; grind⟩).trans_le (Nat.le_of_lt_succ size))
    have bot : ⨆ j, W j (update a i (a i + 1) j) = (⨆ j, W j (a j)) ⊔ W i (a i + 1) := by
      rw [iSup_split_single _ i, iSup_split_single (fun j => W j (a j)) i, sup_right_comm, sup_eq_right.2 (w.formula ..).le]; simp +contextual
    have top : ⨅ j, W j (update b i (a i + 1) j) = (⨅ j, W j (b j)) ⊓ W i (a i + 1) := by
      rw [iInf_split_single _ i, iInf_split_single (fun j => W j (b j)) i, inf_right_comm, inf_eq_right.2 (mono i (Nat.add_one_le_of_lt (l i).1))]; simp +contextual
    rw [bot] at p; rw [top] at q
    refine (hG.le_add (.iInf fun _ => (w.formula ..).bot) (.iSup fun _ => (w.formula ..).bot) (w.formula i (a i)).top ?_).trans (by rw [pow_succ]; linarith)
    obtain ⟨E, idem, e, o⟩ := w.idem i (a i + 1)
    have mem (v) : v * E ∈ W i (a i + 1) := e ▸ Submodule.mem_span_singleton.2 ⟨v, rfl⟩
    have kill : W i (a i + 1) ≤ pre (⨆ j, W j (a j)) (1 - E) := fun v m => by simp [mul_sub, (mem_span_idem idem).1 (e ▸ m)]
    refine fun v m => Submodule.mem_sup.2 ⟨v * E, ⟨(Submodule.mem_iInf _).2 fun j => ?_, mem v⟩, v * (1 - E), sup_le (iSup_le fun j => ?_) kill m.2, by noncomm_ring⟩ <;>
      rcases eq_or_ne j i with rfl | ne
    exacts [mono j (l j).1 (mem v), (o j ne).2 _ v ((Submodule.mem_iInf _).1 m.1 j), (w.formula ..).le.trans kill,
      fun v m => Submodule.mem_iSup_of_mem j (sub_mem (one_mem _) ((o j ne).2 _) v m)]

end Chains

theorem le_of_chains [IsHard (lin R)] [Saturated R] [Finite J] (h : IsReps F S z x y) (lo0 : 0 ≤ lo) (le : lo ≤ hi) (hi1 : hi ≤ 1) {U V : ι → Submodule N N}
    (cut : ∀ m : ℕ, ∀ δ > 0, ∃ W, Chains ρ F S z x y lo ((hi - lo) / ↑(m + 1)) δ (m + 1) W ∧ (W · 0) = V ∧ (W · (m + 1)) = U) (G) (hG : IsGain F (uncurry z) False G)
    (rat : ∀ δ U V, IsTame F S z x y lo hi δ U V → G (fun f => exc (img U f) V) ≤ δ) : G (fun f => exc (img (⨅ i, U i) (ρ f)) (⨆ i, V i)) ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt pos 3
  obtain ⟨K, K0, thin⟩ := exists_thin_bound (ρ := ρ) h hG lo0 hi1 rat ε0
  obtain ⟨m, small⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat (hi - lo)).comp (tendsto_add_atTop_nat 1)).const_mul (2 * K)).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt ε0 (2 ^ (∑ _ : ι, (m + 1 - 0) + 1) * K)
  obtain ⟨W, w, rfl, rfl⟩ := cut m δ δ0
  have η0 : 0 ≤ (hi - lo) / ↑(m + 1) := div_nonneg (sub_nonneg.2 le) (by positivity)
  have total : ↑(m + 1) * ((hi - lo) / ↑(m + 1)) = hi - lo := by field_simp
  simp only [comp_apply] at small
  generalize (hi - lo) / ↑(m + 1) = η at *
  have := w.le_of_boxes (hG.sub (.single (ε + 2 * K * η) (homRing _ _).one_mem (by simp))) (mul_nonneg K0 δ0.le) (fun a l => ?_) (_ + 1) (fun _ => 0) (fun _ => m + 1)
    (by simp) (Nat.lt_succ_self _)
  · simp only [map_one, img_one] at this
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ε + 2 * K * η) (relDim_le_one (⨅ i, W i (m + 1)) (⨆ i, W i 0))]
  have dA : Definable _ (⨅ i, W i (a i + 1)) := .iInf fun _ => (w.formula ..).bot
  have dC : Definable _ (⨆ i, W i (a i)) := .iSup fun _ => (w.formula ..).bot
  have b (i) := w.between h a (l i)
  generalize ⨅ i, W i (a i + 1) = A, ⨆ i, W i (a i) = C at *
  have e := mul_nonneg η0 (relDim_nonneg₃ A C)
  have := thin (fun i => lo + a i * η) (2 * η * exc A C + δ) A C
    (fun i => ⟨le_add_of_nonneg_right (by positivity), by nlinarith [(Nat.cast_lt (α := ℝ)).2 (l i)]⟩) (by linarith) dA dC fun i => ⟨((b i).mono (by linarith)).1, fun X d m => by
      have := (b i).2 X d m
      have k {f} (k : IsHom F (uncurry z) f) := mul_le_mul_of_nonneg_left (relDim_mono (mem_keeping.1 (k.keeps le_rfl dA)) m) η0
      unfold theta at this ⊢; push_cast at this; linarith [k (h.joint i).isHom_x, k (h.joint i).isHom_y]⟩
  simp only [map_one, img_one]; linarith

end GaussianCohomology.Formula.Slices

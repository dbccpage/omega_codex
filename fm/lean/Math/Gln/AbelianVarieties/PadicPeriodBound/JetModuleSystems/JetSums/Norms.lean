import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.JetSystems
import Gln.AbcConjecture.Foundations.Preliminaries.HadamardSpaces.CentralLevels
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.LatticeMaps

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Finset
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (𝒥 : Jets W w (1 / 8) (AbuttingWindows p)) {a b : ℝ} {σ : Type} [Fintype σ]
  {E : σ → NameSampleSpace → ZMod (p ^ w)}

def cf (p w : ℕ) (a b : ℝ) {σ : Type} (d : σ → ℕ) : σ × AbuttingWindows p × Fin w → ℝ≥0 := fun x => if a ≤ x.2.1.1 ∧ x.2.1.1 < b ∧ (x.2.2 : ℕ) + 1 = d x.1 then 1 else 0
theorem jetSum_eq_comb (d) : zt 𝒥 a b d E = 𝒥.comb E (cf p w a b d) := rfl
theorem sum_jetCoeff_le_one (d : σ → ℕ) (α l) : ∑ j, cf p w a b d (α, l, j) ≤ 1 := by
  simp only [cf, sum_boole]
  exact_mod_cast card_le_one.2 fun i m j m' => Fin.ext (by have := (mem_filter.1 m).2.2.2; have := (mem_filter.1 m').2.2.2; omega)
theorem unif_unit {R : Type} [Fintype R] {E : NameSampleSpace → R} (h : JetTheory.Unif E) : JetTheory.Unif fun ω (_ : Unit) => E ω :=
  unif_equiv h (Equiv.funUnique Unit R).symm
theorem unif_inst {R : Type} {i i' : Fintype R} {E : NameSampleSpace → R} (h : @JetTheory.Unif R i E) : @JetTheory.Unif R i' E := by convert h
section
variable (u : JetTheory.Unif fun ω α => E α ω)
include u
theorem comb_zero : 𝒥.comb E 0 = 0 := by simpa using 𝒥.comb_smul E 0 0 u
theorem comb_sum {B : Type} (s : Finset B) (c : B → _) : finsetBoxSum s (fun x => 𝒥.comb E (c x)) = 𝒥.comb E (∑ x ∈ s, c x) :=
  boxSum_rel (r := fun y c => y = 𝒥.comb E c) (comb_zero 𝒥 u).symm (by rintro _ c _ c' rfl rfl; exact (𝒥.comb_add E c c' u).symm) fun _ _ => rfl
theorem comb_flat : FlatCone (Set.range (𝒥.comb E)) := ⟨⟨0, comb_zero 𝒥 u⟩, by rintro t _ ⟨c, rfl⟩; exact ⟨_, 𝒥.comb_smul E t c u⟩,
  by rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩; exact ⟨_, 𝒥.comb_add E c c' u⟩, by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ _ ⟨e, rfl⟩
    simp only [← 𝒥.comb_add E c c' u, 𝒥.gram E _ _ u, Pi.add_apply, NNReal.coe_add, mul_add _ (c _ : ℝ), add_mul, sum_add_distrib]⟩
theorem jetSum_comp_embedding {σ' : Type} [Fintype σ'] (e : σ' ↪ σ) {d : σ → ℕ} (h : ∀ α, d α ≠ 0 → α ∈ Set.range e) : zt 𝒥 a b d E = zt 𝒥 a b (d ∘ e) (E ∘ e) :=
  𝒥.sub E e _ u fun q n => if_neg fun k => n (h _ (by omega))
theorem depthJetSum_ite_eq_subtype (s : σ → Prop) (d : σ → ℕ) : zt 𝒥 a b (fun α => if s α then d α else 0) E = zt 𝒥 a b (fun α : {α // s α} => d α.1) fun α => E α.1 := by
  rw [jetSum_comp_embedding 𝒥 u (.subtype s) fun α h => ⟨⟨α, by by_contra k; exact h (if_neg k)⟩, rfl⟩]
  exact congrArg₂ _ (funext fun α => if_pos α.2) rfl
theorem z1_eq (j α) : zt 𝒥 a b (fun γ => if γ = α then j else 0) E = z1 𝒥 a b j (E α) := by
  rw [jetSum_comp_embedding 𝒥 u ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ fun γ h => ⟨(), by by_contra k; exact h (if_neg (Ne.symm k))⟩]
  exact congrArg₂ _ (funext fun _ => if_pos rfl) rfl
theorem jetSum_eq_boxF_fibers {B : Type} (f : σ → B) (s : Finset B) (d : σ → ℕ) (h : ∀ α, d α ≠ 0 → f α ∈ s) :
    zt 𝒥 a b d E = finsetBoxSum s fun x => zt 𝒥 a b (fun α => if f α = x then d α else 0) E := by
  simp only [jetSum_eq_comb, comb_sum 𝒥 u]
  congr 1; ext q : 1
  rw [Finset.sum_apply, sum_eq_single (f q.1) (fun x _ n => by simp [cf, n.symm]) fun n => if_neg fun k => n (h _ (by simp at k; omega))]
  simp [cf]
theorem depthJetSum_eq_boxAdd_ite (s : σ → Prop) (d : σ → ℕ) :
    zt 𝒥 a b d E = zt 𝒥 a b (fun α => if ¬s α then d α else 0) E ⊞₂ zt 𝒥 a b (fun α => if s α then d α else 0) E := by
  simp only [jetSum_eq_comb, ← 𝒥.comb_add E _ _ u]
  congr 1; ext q : 1
  by_cases k : s q.1 <;> simp [cf, k]
theorem depthJetSum_eq_finsetBoxSum (d : σ → ℕ) : zt 𝒥 a b d E = finsetBoxSum univ fun α => z1 𝒥 a b (d α) (E α) :=
  (jetSum_eq_boxF_fibers 𝒥 u id univ d fun _ _ => mem_univ _).trans (finsetBoxSum_congr₃ fun α _ => Eq.trans
    (congrArg₂ _ (funext fun γ => by by_cases k : γ = α <;> simp [k]) rfl) (z1_eq 𝒥 u _ α))
theorem depthJetSum_split_window (d : σ → ℕ) {m} (h : a ≤ m) (h' : m ≤ b) : zt 𝒥 a b d E = zt 𝒥 a m d E ⊞₂ zt 𝒥 m b d E := by
  simp only [jetSum_eq_comb, ← 𝒥.comb_add E _ _ u]
  congr 1; ext q : 1
  rcases lt_or_ge q.2.1.1 m with k | k
  · simp [cf, k, k.trans_le h', k.not_ge]
  · simp [cf, k, h.trans k, k.not_gt]
theorem jetSum_fixed (d : σ → ℕ) : FixX W (fun ω α => E α ω) (zt 𝒥 a b d E) :=
  ⟨𝒥.inX E _ u, fun g e => (𝒥.equi E _ g u).trans (congrArg₂ _ (funext fun α => funext fun ω => congrFun (congrFun e ω) α) rfl)⟩
theorem gram_inner_depthJetSum_eq (d d' : σ → ℕ) (a' b' : ℝ) : ip (zt 𝒥 a b d E) (zt 𝒥 a' b' d' E) = (∑ α, if d α ≤ w ∧ d' α ≤ w then min (d α) (d' α) else 0 : ℕ) *
    (((AbuttingWindows p).filter fun l => max a a' ≤ l ∧ l < min b b').card * Real.log (34 / 31)) := by
  rw [jetSum_eq_comb, jetSum_eq_comb, 𝒥.gram E _ _ u, Nat.cast_sum, sum_mul, show wd (1 / 8) = Real.log (34 / 31) by unfold JetTheory.wd; norm_num]
  refine sum_congr rfl fun α _ => ?_
  rw [card_filter, Nat.cast_sum, sum_mul, mul_sum, ← sum_coe_sort (AbuttingWindows p)]
  refine sum_congr rfl fun l _ => ?_
  by_cases k : (max a a' ≤ l ∧ l < min b b') ∧ (d α ≤ w ∧ d' α ≤ w) ∧ 0 < d α ∧ 0 < d' α
  · obtain ⟨k₀, k₁, k₂, k₃⟩ := k
    rw [if_pos k₀, if_pos k₁, sum_eq_single_of_mem (⟨d α - 1, by omega⟩ : Fin w) (mem_univ _) fun j _ n => sum_eq_zero fun _ _ => by
        rw [cf, if_neg fun k => n (Fin.ext (by have := k.2.2; simp only at this ⊢; omega))]; simp,
      sum_eq_single_of_mem (⟨d' α - 1, by omega⟩ : Fin w) (mem_univ _) fun j _ n => by
        rw [cf, cf, if_neg (c := a' ≤ _ ∧ _) fun k => n (Fin.ext (by have := k.2.2; simp only at this ⊢; omega))]; simp]
    simp only [max_le_iff, lt_min_iff] at k₀
    rw [cf, cf, if_pos ⟨k₀.1.1, k₀.2.1, Nat.sub_add_cancel k₂⟩, if_pos ⟨k₀.1.2, k₀.2.2, Nat.sub_add_cancel k₃⟩,
      show min (d α) (d' α) = min (d α - 1) (d' α - 1) + 1 by omega]
    simp
  · rw [sum_eq_zero fun j _ => sum_eq_zero fun j' _ => ?_]
    · split_ifs with k₁ k₀ <;> try simp only [Nat.cast_zero, zero_mul, mul_zero]
      rw [show min (d α) (d' α) = 0 by by_contra n; exact k ⟨k₀, k₁, by omega, by omega⟩]; simp
    · rw [cf, cf]
      split_ifs with k₀ k₁ <;> try simp only [NNReal.coe_zero, zero_mul, mul_zero]
      have := k₀.2.2; have := k₁.2.2
      simp only at *
      exact absurd ⟨⟨max_le k₀.1 k₁.1, lt_min k₀.2.1 k₁.2.1⟩, by omega⟩ k
end
theorem log_r : 0 < Real.log (34 / 31) ∧ Real.log (34 / 31) ≤ 1 :=
  ⟨Real.log_pos (by norm_num), (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)⟩
omit [Fact p.Prime] [NeZero p] in
theorem card_window_mul_log_eq_windowMass (h : 2 * b ≤ p) : (((AbuttingWindows p).filter fun l => a ≤ l ∧ l < b).card : ℝ) * Real.log (34 / 31) = om a b := by
  have i : Function.Injective fun i : ℕ => 2 * (34 / 31 : ℝ) ^ i := fun _ _ e =>
    pow_right_injective₀ (by norm_num) (by norm_num) (mul_left_cancel₀ two_ne_zero e)
  rw [om, ← Set.ncard_image_of_injective _ i, ← Set.ncard_coe_finset]
  congr 3; ext l
  simp only [AbuttingWindows, coe_filter, mem_filter, mem_image, mem_range, Set.mem_setOf_eq, Set.mem_image]
  refine ⟨by rintro ⟨⟨⟨i, -, rfl⟩, -⟩, k⟩; exact ⟨i, k, rfl⟩, ?_⟩
  rintro ⟨i, k, rfl⟩
  have := one_add_mul_le_pow (a := (3 / 31 : ℝ)) (by norm_num) i
  rw [show (1 + 3 / 31 : ℝ) = 34 / 31 by norm_num] at this
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  exact ⟨⟨⟨i, by exact_mod_cast (by linarith [k.2] : (i : ℝ) < 20 * p), rfl⟩, by linarith [k.2]⟩, k⟩
omit [Fact p.Prime] [NeZero p] in
theorem wd_le : ((AbuttingWindows p).card : ℝ) * Real.log (34 / 31) ≤ Real.log p := by
  rw [← le_div_iff₀ log_r.1]
  refine le_trans ?_ (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg p) log_r.1.le))
  rw [Nat.cast_le, ← card_range ⌊_⌋₊]
  refine (card_le_card fun l m => ?_).trans (card_image_le (f := fun i => 2 * (34 / 31 : ℝ) ^ i))
  obtain ⟨m, k⟩ := mem_filter.1 m
  obtain ⟨i, -, rfl⟩ := mem_image.1 m
  refine mem_image_of_mem _ (mem_range.2 (Nat.le_floor (n := i + 1) ?_))
  rw [le_div_iff₀ log_r.1, ← Real.log_pow]
  have : (0 : ℝ) < (34 / 31) ^ i := by positivity
  exact Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
theorem abs_sub_log_div_le_one (h : 2 ≤ a) (h' : a ≤ b) : |om a b - Real.log (b / a)| ≤ 1 := by
  have L := log_r
  have k : ∀ x : ℝ, 2 ≤ x → ∃ n : ℕ, (∀ i, x ≤ 2 * (34 / 31 : ℝ) ^ i ↔ n ≤ i) ∧ Real.log x - Real.log 2 ≤ n * Real.log (34 / 31) ∧
      n * Real.log (34 / 31) ≤ Real.log x - Real.log 2 + 1 := fun x hx => by
    have x0 : 0 ≤ Real.log x - Real.log 2 := sub_nonneg.2 (Real.log_le_log two_pos hx)
    refine ⟨⌈(Real.log x - Real.log 2) / Real.log (34 / 31)⌉₊, fun i => ?_, (div_le_iff₀ L.1).1 (Nat.le_ceil _), ?_⟩
    · rw [Nat.ceil_le, div_le_iff₀ L.1, ← Real.log_pow, sub_le_iff_le_add', ← Real.log_mul two_ne_zero (by positivity),
        Real.log_le_log_iff (by linarith) (by positivity)]
    · have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg x0 L.1.le)).le L.1.le
      rw [add_mul, div_mul_cancel₀ _ L.1.ne'] at this
      linarith [L.2]
  obtain ⟨m, m₁, m₂, m₃⟩ := k a h
  obtain ⟨n, n₁, n₂, n₃⟩ := k b (h.trans h')
  have e : {i : ℕ | a ≤ 2 * (34 / 31 : ℝ) ^ i ∧ 2 * (34 / 31 : ℝ) ^ i < b} = ↑(Ico m n) := by
    ext i; simp only [Set.mem_setOf_eq, m₁, ← not_le, n₁, mem_coe, mem_Ico]
  rw [om, e, Set.ncard_coe_finset, Nat.card_Ico, Nat.cast_sub ((m₁ n).1 (h'.trans ((n₁ n).2 le_rfl))), Real.log_div (x := b) (by linarith) (by linarith), abs_le]
  constructor <;> linarith
theorem norm_depthJetSum_sq_le (u : JetTheory.Unif fun ω α => E α ω) (d : σ → ℕ) : nrm (zt 𝒥 a b d E) ^ 2 ≤ (∑ α, d α : ℕ) * Real.log p := by
  rw [← coneInner_self, gram_inner_depthJetSum_eq 𝒥 u]
  have L := log_r.1
  refine mul_le_mul (Nat.cast_le.2 (sum_le_sum fun α _ => by split_ifs <;> omega)) (le_trans ?_ wd_le) (by positivity) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) L.le
theorem dist_clip_le_of_subGaussian {L : Type} [RkLat L] {x : Fil L} (h : HasSubGaussianMoments x) {r : ℝ≥0} (r0 : 0 < r) : dist x (x.clip r) ≤ 4 * nrm x ^ 2 / r := by
  have : (0 : ℝ) < r := r0
  refine (abs_le_of_sq_le_sq' ((h.dist_clip_sq_le_of_subGaussian le_rfl r0 one_le_two).trans (le_of_eq ?_)) (by positivity)).2
  push_cast; field_simp; ring

end JetModuleSystems.U

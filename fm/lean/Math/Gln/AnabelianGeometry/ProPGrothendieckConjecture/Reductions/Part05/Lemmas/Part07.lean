import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part22

noncomputable section
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open Filter Topology
variable {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {l : ℕ} [Fact l.Prime]
theorem pow_smul_inv_pow_smul (n : ℕ) (v : V) : l ^ n • ((l : ℝ) ^ n)⁻¹ • v = v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne l)))]
theorem divided_sequence_mem_tateModule (z : Λ) : dk Λ l z ∈ Tk (V ⧸ Λ) l := ⟨(QuotientAddGroup.eq_zero_iff _).2 (by simp), fun n => by
  rw [dk, dk, ← QuotientAddGroup.mk_nsmul, pow_succ', mul_inv, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne l))]⟩
theorem le_lift {x : ℕ → V ⧸ Λ} (h : x ∈ Tk (V ⧸ Λ) l) (n : ℕ) : ∃ z : Λ, x n = dk Λ l z n := by
  obtain ⟨v, e⟩ := QuotientAddGroup.mk_surjective (x n)
  have := sh_pow h 0 n
  rw [zero_add, h.1, ← e, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at this
  exact ⟨⟨_, this⟩, by rw [← e, dk, smul_comm, pow_smul_inv_pow_smul]⟩
theorem le_lim (B : ℝ) : Tendsto (fun n => B * (l : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (l : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt))).const_mul B
theorem le_eq {a b : ℂ_[l]} (B : ℝ) (h : ∀ n, ‖a - b‖ ≤ B * (l : ℝ)⁻¹ ^ n) : a = b := sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (le_lim B) h))
theorem le_ex (u : Λ →+ ℂ_[l]) {B : ℝ} (h : ∀ z, ‖u z‖ ≤ B) : ∃ c, Bd c ∧ ∀ z : Λ, c (dk Λ l z) = u z := by
  have k : ∀ n (z w : Λ), dk Λ l z n = dk Λ l w n → ‖u z - u w‖ ≤ B * (l : ℝ)⁻¹ ^ n := fun n z w e => by
    have m := QuotientAddGroup.eq_iff_sub_mem.1 e
    rw [← smul_sub] at m
    rw [← map_sub, show z - w = l ^ n • ⟨_, m⟩ from Subtype.ext (pow_smul_inv_pow_smul n _).symm, map_nsmul, norm_prime_pow_smul]
    exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  have : ∀ x, x ∈ Tk (V ⧸ Λ) l → ∃ a, ∀ n (z : Λ), x n = dk Λ l z n → ‖a - u z‖ ≤ B * (l : ℝ)⁻¹ ^ n := fun x m => by
    choose s e using le_lift m
    have q : ∀ n j, n ≤ j → x n = dk Λ l (s j) n := fun n j o => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le o
      rw [← sh_pow m n j, e, sh_pow (divided_sequence_mem_tateModule _)]
    obtain ⟨a, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => u (s n)) _ (fun n j o => (dist_eq_norm _ _).trans_le (k n _ _ ((e n).symm.trans (q n j o)))) (le_lim B))
    exact ⟨a, fun n z o => le_of_tendsto (t.sub_const _).norm ((eventually_ge_atTop n).mono fun j w => k n _ _ ((q n j w).symm.trans o))⟩
  choose! c e using this
  refine ⟨c, ⟨B, fun x a => ⟨by simpa using e x a 0 0 (a.1.trans (divided_sequence_mem_tateModule 0).1.symm), fun y b => le_eq (3 * B) fun n => ?_⟩⟩, fun z => le_eq B fun n => e _ (divided_sequence_mem_tateModule z) n z rfl⟩
  obtain ⟨z, o⟩ := le_lift a n
  obtain ⟨w, q⟩ := le_lift b n
  have i := e _ ((shT _ l).add_mem a b) n (z + w) (by rw [Pi.add_apply, o, q, dk, dk, dk, AddSubgroup.coe_add, smul_add, QuotientAddGroup.mk_add])
  have := norm_sub_le_of_le i (norm_add_le_of_le (e x a n z o) (e y b n w q))
  rw [map_add] at this
  convert this using 1
  · congr 1
    ring
  · ring
theorem le_of (sh : SH) : LE := by
  rintro V _ _ _ n b rfl l _
  refine ⟨fun u => le_ex u (B := ∑ i, ‖u ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩‖) fun ⟨z, m⟩ => ?_, fun c c' h h' e x m => ?_⟩
  · induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨i, rfl⟩ := m
      exact Finset.single_le_sum (f := fun i => ‖u ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    | zero => exact (congrArg norm (map_zero u)).trans_le (by rw [norm_zero]; positivity)
    | add x y s t i j => exact (congrArg norm (map_add u ⟨x, s⟩ ⟨y, t⟩)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le i j))
    | smul a x s i => exact (congrArg norm (map_zsmul u a ⟨x, s⟩)).trans_le ((IsUltrametricDist.norm_zsmul_le _ _).trans i)
  · obtain ⟨B, s⟩ := sh _ l c h
    obtain ⟨B', t⟩ := sh _ l c' h'
    refine le_eq (B + B') fun k => ?_
    obtain ⟨z, o⟩ := le_lift m k
    have := norm_sub_le_of_le ((s k x m _ (divided_sequence_mem_tateModule z)).2.2 o) ((t k x m _ (divided_sequence_mem_tateModule z)).2.2 o)
    rwa [e z z.2, sub_sub_sub_cancel_right, ← add_mul] at this
theorem le_holds : LE := le_of sh_holds
end ProPGrothendieck.GrothendieckReductions.S

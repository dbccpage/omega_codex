import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Filter Matrix IsUltrametricDist
variable {p : ℕ} [Fact p.Prime]
theorem norm_intCast_le_inv_pow_iff_dvd (k : ℤ) (n : ℕ) : ‖(k : ℂ_[p])‖ ≤ ((p : ℝ) ^ n)⁻¹ ↔ (p : ℤ) ^ n ∣ k := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', ← Padic.norm_int_le_pow_iff_dvd]; simp
theorem norm_prime_padicComplex₁₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p
theorem norm_choose_succ_le (n i : ℕ) : ‖(n.choose (i + 1) : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖ * (p : ℝ) ^ (i + 1) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ((p : ℝ) ^ (i + 1))⁻¹ ≤ ‖((i + 1 : ℕ) : ℂ_[p])‖ := by
    by_contra h
    have := (norm_intCast_le_inv_pow_iff_dvd (p := p) ((i + 1 : ℕ) : ℤ) (i + 1)).1 (by rw [Int.cast_natCast]; exact (not_le.1 h).le)
    have h2 : p ^ (i + 1) ∣ i + 1 := by exact_mod_cast this
    exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.2 (Nat.lt_pow_self hp.one_lt))
  have h3 : ‖(n.choose (i + 1) : ℂ_[p])‖ * ‖((i + 1 : ℕ) : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖ := by
    rcases n with _ | n
    · simp
    rw [← norm_mul, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)
  have : (0 : ℝ) < (p : ℝ) ^ (i + 1) := pow_pos (Nat.cast_pos.2 hp.pos) _
  rw [← div_le_iff₀ this, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h3
section
variable {R : Type} [NormedRing R] [IsUltrametricDist R]
theorem ultrametric_norm_add_le_of_le₉ {x y : R} {a : ℝ} (h : ‖x‖ ≤ a) (k : ‖y‖ ≤ a) : ‖x + y‖ ≤ a := (norm_add_le_max x y).trans (max_le h k)
omit [IsUltrametricDist R] in
theorem norm_mul_le_of_le_of_mul_le {x y : R} {a b c : ℝ} (h : ‖x‖ ≤ a) (k : ‖y‖ ≤ b) (e : a * b ≤ c) : ‖x * y‖ ≤ c :=
  (norm_mul_le x y).trans ((mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)).trans e)
theorem norm_mul_sub_mul_sub_add_le {r s : ℝ} (r1 : r ≤ 1) (s0 : 0 ≤ s) {x x' d y y' e : R} (b : ‖x' - 1‖ ≤ r) (c : ‖d‖ ≤ s * r) (f : ‖x - x' - d‖ ≤ s * r ^ 2)
    (a' : ‖y - 1‖ ≤ r) (c' : ‖e‖ ≤ s * r) (f' : ‖y - y' - e‖ ≤ s * r ^ 2) : ‖x * y - x' * y' - (d + e)‖ ≤ s * r ^ 2 := by
  have t : 0 ≤ s * r ^ 2 := by positivity
  rw [show x * y - x' * y' - (d + e) = (x - x' - d) + (x - x' - d) * (y - 1) + d * (y - 1) + ((y - y' - e) + (x' - 1) * (y - y' - e) + (x' - 1) * e) by noncomm_ring]
  exact ultrametric_norm_add_le_of_le₉ (ultrametric_norm_add_le_of_le₉ (ultrametric_norm_add_le_of_le₉ f (norm_mul_le_of_le_of_mul_le f a' (by nlinarith))) (norm_mul_le_of_le_of_mul_le c a' (by nlinarith))) (ultrametric_norm_add_le_of_le₉ (ultrametric_norm_add_le_of_le₉ f' (norm_mul_le_of_le_of_mul_le b f' (by nlinarith))) (norm_mul_le_of_le_of_mul_le b c' (by nlinarith)))
theorem norm_mul_sub_one_le_of_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) {x y : R} (a : ‖x - 1‖ ≤ r) (b : ‖y - 1‖ ≤ r) : ‖x * y - 1‖ ≤ r := by
  rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
  exact ultrametric_norm_add_le_of_le₉ (ultrametric_norm_add_le_of_le₉ a b) (norm_mul_le_of_le_of_mul_le a b (by nlinarith))
theorem norm_pow_sub_one_le_of_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) {x : R} (a : ‖x - 1‖ ≤ r) (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
  induction n with
  | zero => simpa using r0
  | succ n i => rw [pow_succ]; exact norm_mul_sub_one_le_of_le r0 r1 i a
theorem norm_list_prod_sub_prod_sub_sum_le {ι : Type} {r s : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (s0 : 0 ≤ s) (x x' d : ι → R) (h : ∀ i, ‖x i - 1‖ ≤ r ∧ ‖d i‖ ≤ s * r ∧ ‖x i - x' i - d i‖ ≤ s * r ^ 2)
    (h' : ∀ i, ‖x' i - 1‖ ≤ r) (l : List ι) :
    ‖(l.map x).prod - 1‖ ≤ r ∧ ‖(l.map d).sum‖ ≤ s * r ∧ ‖(l.map x).prod - (l.map x').prod - (l.map d).sum‖ ≤ s * r ^ 2 := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, sub_self, norm_zero]; exact ⟨r0, by positivity, by positivity⟩
  | cons a l i =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨norm_mul_sub_one_le_of_le r0 r1 (h a).1 i.1, ultrametric_norm_add_le_of_le₉ (h a).2.1 i.2.1, norm_mul_sub_mul_sub_add_le r1 s0 (h' a) (h a).2.1 (h a).2.2 i.1 i.2.1 i.2.2⟩
variable [NormedAlgebra ℂ_[p] R]
theorem norm_pow_sub_one_sub_smul_le {r : ℝ} (r1 : r ≤ 1) {A : R} (a : p * ‖A - 1‖ ≤ r) (n : ℕ) : ‖A ^ n - 1 - (n : ℂ_[p]) • (A - 1)‖ ≤ ‖(n : ℂ_[p])‖ * r ^ 2 := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by simp⟩
  rw [add_sub_cancel_right] at a ⊢
  have r0 : 0 ≤ p * ‖B‖ := by positivity
  have e : (B + 1) ^ n = ∑ i ∈ Finset.range (n + 2), (n.choose i : ℂ_[p]) • B ^ i := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, (Commute.one_right B).add_pow]
    simp [Nat.cast_smul_eq_nsmul, Nat.cast_comm]
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.choose_one_right, pow_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul, add_sub_cancel_right]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  calc _ ≤ ‖(n : ℂ_[p])‖ * (p : ℝ) ^ (i + 1 + 1) * ‖B‖ ^ (i + 1 + 1) := by
        rw [norm_smul]; exact mul_le_mul (norm_choose_succ_le _ _) (norm_pow_le' _ (by omega)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ r0 a _).trans (pow_le_pow_of_le_one (r0.trans a) r1 (by omega))) (norm_nonneg _)
theorem norm_prod_pow_sub_prod_pow_sub_sum_le {j : ℕ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (A : Fin j → R) (a : ∀ i, p * ‖A i - 1‖ ≤ r) (t t' : Fin j → ℕ) :
    ‖((List.finRange j).map fun i => A i ^ t i).prod - ((List.finRange j).map fun i => A i ^ t' i).prod - ∑ i, ((t i : ℂ_[p]) - t' i) • (A i - 1)‖ ≤
      ‖fun i => (t i : ℂ_[p]) - t' i‖ * r ^ 2 := by
  have b : ∀ i, ‖A i - 1‖ ≤ r := fun i => le_trans (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)) (a i)
  have c : ∀ i (n k : ℕ), ‖A i ^ (n + k) - A i ^ n - (((n + k : ℕ) : ℂ_[p]) - n) • (A i - 1)‖ ≤ ‖((n + k : ℕ) : ℂ_[p]) - n‖ * r ^ 2 := fun i n k => by
    have := norm_mul_sub_mul_sub_add_le r1 (norm_nonneg (k : ℂ_[p])) (x := A i ^ n) (x' := A i ^ n) (d := 0) (norm_pow_sub_one_le_of_le r0 r1 (b i) n) (by simp; positivity) (by simp; positivity)
      (norm_pow_sub_one_le_of_le r0 r1 (b i) k) (by rw [norm_smul]; gcongr; exact b i) (norm_pow_sub_one_sub_smul_le r1 (a i) k)
    simpa [pow_add] using this
  have d : ∀ i (n k : ℕ), ‖A i ^ n - A i ^ k - ((n : ℂ_[p]) - k) • (A i - 1)‖ ≤ ‖(n : ℂ_[p]) - k‖ * r ^ 2 := fun i n k => by
    rcases le_total n k with h | h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    · rw [← norm_neg, norm_sub_rev (n : ℂ_[p])]; refine le_of_eq_of_le (congrArg _ ?_) (c i n m); module
    · exact c i k m
  have e : ∀ i, ‖(t i : ℂ_[p]) - t' i‖ ≤ ‖fun i => (t i : ℂ_[p]) - t' i‖ := norm_le_pi_norm (fun i => (t i : ℂ_[p]) - t' i)
  rw [Fin.sum_univ_def]
  exact (norm_list_prod_sub_prod_sub_sum_le r0 r1 (norm_nonneg _) _ _ _ (fun i => ⟨norm_pow_sub_one_le_of_le r0 r1 (b i) _, by rw [norm_smul]; gcongr; exacts [e i, b i],
    (d i _ _).trans (by gcongr; exact e i)⟩) (fun i => norm_pow_sub_one_le_of_le r0 r1 (b i) _) _).2.2
end
theorem exists_norm_le_mul_norm_vecMul_of_le_det {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {j : ℕ} (D : Q → Matrix (Fin j) (Fin j) ℂ_[p]) (h : Continuous D) {ε : ℝ} (e : 0 < ε) :
    ∃ K > 0, ∀ q, ε ≤ ‖(D q).det‖ → ∀ τ, ‖τ‖ ≤ K * ‖τ ᵥ* D q‖ := by
  have : Continuous fun q (x : Fin j × Fin j) => (D q).adjugate x.1 x.2 := continuous_pi fun x => h.matrix_adjugate.matrix_elem _ _
  obtain ⟨M, M0, hM⟩ := (isCompact_range this).isBounded.exists_pos_norm_le
  refine ⟨M / ε, by positivity, fun q a τ => ?_⟩
  have b : (D q).det • τ = (τ ᵥ* D q) ᵥ* (D q).adjugate := by rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have c : ‖(D q).det • τ‖ ≤ ‖τ ᵥ* D q‖ * M := by
    rw [b]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    show ‖∑ i, (τ ᵥ* D q) i * (D q).adjugate i k‖ ≤ _
    refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) M0.le) fun i _ => ?_
    exact norm_mul_le_of_le_of_mul_le (norm_le_pi_norm _ i) ((norm_le_pi_norm (fun x : Fin j × Fin j => (D q).adjugate x.1 x.2) (i, k)).trans (hM _ ⟨q, rfl⟩)) le_rfl
  rw [norm_smul] at c
  rw [div_mul_eq_mul_div, le_div_iff₀ e]
  nlinarith [norm_nonneg τ]
theorem pow_mul_dvd_index_of_norm_sub_le {G : Type} [Group G] (S : Subgroup G) (h : ∀ u : G, ∃ k, ∀ b, b * u ^ p ^ k * b⁻¹ ∈ S) (j n : ℕ) (v : (Fin j → ℕ) → G)
    (hv : ∀ t t', (v t)⁻¹ * v t' ∈ S → ‖fun i => (t i : ℂ_[p]) - t' i‖ ≤ ((p : ℝ) ^ n)⁻¹) : p ^ (j * n) ∣ S.index := by
  have hp := (Fact.out : p.Prime)
  by_cases z : S.index = 0
  · simp [z]
  have : S.FiniteIndex := ⟨z⟩
  have g : IsPGroup p (G ⧸ S.normalCore) := fun x => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := h u
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 g
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).1 (show S.index ∣ p ^ a from ha ▸ Subgroup.index_dvd_of_le S.normalCore_le)
  have i : Function.Injective fun t : Fin j → Fin (p ^ n) => (v fun i => t i : G ⧸ S) := fun t t' e => funext fun i => by
    have := (norm_intCast_le_inv_pow_iff_dvd (p := p) ((t i : ℕ) - (t' i : ℕ)) n).1 (by
      push_cast; exact (norm_le_pi_norm (fun i => ((t i : ℕ) : ℂ_[p]) - (t' i : ℕ)) i).trans (hv _ _ (QuotientGroup.eq.1 e)))
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (m := p ^ n) (Nat.modEq_iff_dvd.2 (by exact_mod_cast this)).symm (t i).2 (t' i).2)
  have := Nat.card_le_card_of_injective _ i
  rw [← Subgroup.index, he] at this
  rw [he]
  refine pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).1 ?_)
  simpa [← pow_mul, mul_comm] using this
end ProPGrothendieck.SurfaceGroupOuterActions.C

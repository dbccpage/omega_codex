import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TracesOfPowers


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module LinearMap
open Function (Injective Surjective)
variable {p : ℕ} [hp : Fact p.Prime] {x : ℂ_[p]}

theorem norm_pow_prime_sub_one_lt_norm_prime (h : ‖x - 1‖ ≤ ‖(p : ℂ_[p])‖) : ‖x ^ p - 1‖ < ‖(p : ℂ_[p])‖ := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out (⟨x - 1, h.trans padicComplex_norm_p_pos_lt_one.2.le⟩ : lfO p) 1
  rw [show x ^ p = (x - 1) ^ p + 1 + p * (x - 1) * r by simpa using congrArg Subtype.val e, show ∀ a b : ℂ_[p], a + 1 + b - 1 = a + b from fun _ _ => by ring]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h p).trans_lt (pow_lt_self_of_lt_one₀ padicComplex_norm_p_pos_lt_one.1 padicComplex_norm_p_pos_lt_one.2 hp.out.one_lt)
  · rw [mul_assoc, norm_mul, norm_mul]; exact mul_lt_of_lt_one_right padicComplex_norm_p_pos_lt_one.1 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h.trans_lt padicComplex_norm_p_pos_lt_one.2) r.2)

theorem norm_pow_sub_one_eq_lifting_exponent_atEveryPrime (m : ℕ) : ∀ x : ℂ_[p], ‖x - 1‖ < ‖(p : ℂ_[p])‖ → ‖x ^ m - 1‖ = ‖(m : ℂ_[p])‖ * ‖x - 1‖ := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q m hq i =>
    intro x h
    suffices k : ‖x ^ q - 1‖ = ‖(q : ℂ_[p])‖ * ‖x - 1‖ by rw [pow_mul, i _ (k ▸ (mul_le_of_le_one_left (norm_nonneg _) (q : lfO p).2).trans_lt h), k, Nat.cast_mul, norm_mul]; ring
    obtain ⟨a, rfl⟩ : ∃ a : lfO p, x = 1 + a := ⟨⟨_, h.le.trans padicComplex_norm_p_pos_lt_one.2.le⟩, (add_sub_cancel _ _).symm⟩
    obtain ⟨c, e⟩ : ∃ c : lfO p, (1 + a) ^ q = 1 + (q + a * (q.choose 2 + a * c)) * a := q.rec ⟨0, by simp⟩ fun k ⟨c, e⟩ => ⟨c + k.choose 2 + a * c, by rw [pow_succ, e, Nat.choose_succ_succ' k 1]; simp; ring⟩
    rw [add_sub_cancel_left] at h
    have l : ‖a * (q.choose 2 + a * c : ℂ_[p])‖ < ‖(q : ℂ_[p])‖ := by
      rw [norm_mul]
      obtain rfl | o := eq_or_ne p q
      · exact (mul_le_of_le_one_right (norm_nonneg _) (p.choose 2 + a * c).2).trans_lt h
      · rw [padicComplex_norm_natCast₃ q, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq).2 o)]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h.trans padicComplex_norm_p_pos_lt_one.2) (q.choose 2 + a * c).2
    rw [show (1 + a.1) ^ q = 1 + (q + a * (q.choose 2 + a * c)) * a from congrArg Subtype.val e, add_sub_cancel_left, add_sub_cancel_left, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne', max_eq_left l.le]

theorem exists_trace_pow_sub_one_eq_atEveryPrime {Z : Type} [AddCommGroup Z] [Module ℂ_[p] Z] {r m n : ℕ} (rk : finrank ℂ_[p] Z = r + 1) {ι : Z →ₗ[ℂ_[p]] Fin (r + 2) → ℂ_[p]} (i : Injective ι) {F : End ℂ_[p] Z} {J : Matrix _ _ _} (e : J.toLin' ∘ₗ ι = ι ∘ₗ F) {b} (b0 : b ≠ 0) (fb : F b = b) (m0 : m ≠ 0) {a : ℂ_[p]}
    (h : ∀ c, ∃ n : ℕ, ((F ^ m - a • 1) ^ n) c ∈ ℂ_[p] ∙ b) (x1 : ‖x‖ = 1) {ε} (ε0 : 0 ≤ ε) (ε1 : ε ^ p ^ n ≤ ‖(p : ℂ_[p])‖) (l : ∀ i j, ‖((J - x • 1) ^ (r + 2)) i j‖ ≤ ε) : ∃ u l : ℂ_[p], ∀ k ≠ 0, ((J ^ p ^ (n + (r + 2))) ^ k).trace - 1 = r * l ^ k + u ^ k := by
  have := Module.Finite.of_injective ι i
  let A := (ℂ_[p] ∙ b).mapQ (ℂ_[p] ∙ b) F ((Submodule.span_singleton_le_iff_mem ..).2 (show F b ∈ ℂ_[p] ∙ b by rw [fb]; exact Submodule.mem_span_singleton_self b))
  have rq : finrank ℂ_[p] (_ ⧸ range ι) = 1 := by have := (range ι).finrank_quotient_add_finrank; rw [finrank_range_of_inj i, rk, finrank_fin_fun] at this; omega
  obtain ⟨u, hu, -⟩ := existsUnique_eq_smul_id_of_finrank_eq_one rq ((range ι).mapQ (range ι) J.toLin' (by rintro _ ⟨z, rfl⟩; exact ⟨_, congr($e z).symm⟩))
  have k : ∀ μ, End.HasEigenvalue A μ → μ ^ m = a ∧ ‖μ - x‖ ^ p ^ (n + (r + 1)) ≤ ‖(p : ℂ_[p])‖ := fun μ o => by
    obtain ⟨v, v1, v0⟩ := o.exists_hasEigenvector
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨N, q⟩ := h c
    refine ⟨sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := N) ((smul_eq_zero_iff_left v0).1 ((pow_sub_smul_pow_apply_eigenvector (End.mem_eigenspace_iff.1 v1) m N).symm.trans ((pow_sub_smul_pow_apply_intertwiner (J := A) (F := F) rfl a m N c).trans ((Submodule.Quotient.mk_eq_zero _).2 q))))), ?_⟩
    obtain ⟨z, z1, z0⟩ := End.HasEigenvalue.exists_hasEigenvector (f := F) (μ := μ) (by
      rw [End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, isUnit_iff_range_eq_top, range_eq_top] at o ⊢
      exact mt (fun s => .of_comp (g := Submodule.mkQ _) ((Submodule.mkQ_surjective _).comp s)) o)
    obtain ⟨j, -, t⟩ := Finset.univ.exists_max_image (‖ι z ·‖) Finset.univ_nonempty
    have w := congrFun (pow_sub_smul_pow_apply_eigenvector (f := J.toLin') (a := x) (congr($e z).trans ((congrArg ι (End.mem_eigenspace_iff.1 z1)).trans (map_smul ..))) 1 (r + 2)) j
    rw [pow_one, pow_one, show J.toLin' - x • 1 = (J - x • 1).toLin' by simp [End.one_eq_id], ← Matrix.toLin'_pow] at w
    have y := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (by positivity) fun k o => (norm_mul ..).trans_le (mul_le_mul (l j k) (t k o) (norm_nonneg _) ε0)
    replace y := (congrArg norm w).ge.trans y
    rw [Pi.smul_apply, norm_smul, norm_pow, mul_le_mul_iff_left₀ (norm_pos_iff.2 fun q => z0 (i (funext fun k => by simpa [q] using t k)))] at y
    replace y := (pow_le_pow_left₀ (by positivity) y _).trans ε1
    rw [← pow_mul] at y
    exact (pow_le_pow_of_le_one (norm_nonneg _) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (y.trans padicComplex_norm_p_pos_lt_one.2.le)) (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.lt_pow_self hp.out.one_lt))).trans y
  rw [show n + (r + 2) = n + (r + 1) + 1 from rfl]
  generalize n + (r + 1) = n at k
  obtain ⟨l, hl⟩ : ∃ l, ∀ μ, End.HasEigenvalue A μ → μ ^ p ^ (n + 1) = l := (em (∃ ν, End.HasEigenvalue A ν)).elim (fun ⟨ν, o⟩ => ⟨ν ^ p ^ (n + 1), fun μ q => by
    have n1 : ∀ μ, End.HasEigenvalue A μ → ‖μ‖ = 1 := fun μ o => have := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((k μ o).2.trans_lt padicComplex_norm_p_pos_lt_one.2)
      by rw [← sub_add_cancel μ x, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x1 ▸ this.ne), x1, max_eq_right this.le]
    have ν0 := norm_pos_iff.1 (one_pos.trans_eq (n1 ν o).symm)
    have := norm_pow_sub_one_eq_lifting_exponent_atEveryPrime m ((μ / ν) ^ p ^ (n + 1)) (by
      rw [pow_succ p n, pow_mul]
      refine norm_pow_prime_sub_one_lt_norm_prime ?_
      rw [← sub_add_cancel (_ - 1) ((μ / ν - 1) ^ p ^ n)]
      refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_pow_p_pow_sub_one_sub_le (by simp [n1, o, q]) n) ?_)
      rw [norm_pow, div_sub_one ν0, norm_div, n1 ν o, div_one, ← sub_add_sub_cancel μ x]
      exact (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max ..) _).trans (max_rec' (· ^ p ^ n ≤ _) (k μ q).2 (norm_sub_rev ν x ▸ (k ν o).2)))
    rw [pow_right_comm, div_pow μ ν m, (k μ q).1, ← (k ν o).1, div_self (pow_ne_zero m ν0)] at this
    simpa [m0, sub_eq_zero, div_pow, div_eq_iff, ν0] using this⟩) fun o => ⟨0, fun μ q => (o ⟨μ, q⟩).elim⟩
  generalize n + 1 = n at hl
  refine ⟨u ^ p ^ n, l, fun k k0 => ?_⟩
  have rb : finrank ℂ_[p] (Z ⧸ ℂ_[p] ∙ b) = r := by have := (ℂ_[p] ∙ b).finrank_quotient_add_finrank; rw [finrank_span_singleton b0] at this; omega
  rw [← pow_mul, ← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, trace_pow_eq_add_of_exact i (range ι).mkQ_surjective (range ι).ker_mkQ e (hu ▸ rfl : _ = (u • .id) ∘ₗ _), trace_pow_eq_add_of_exact (F := 1) (G := A) (ker_eq_bot.1 (ker_toSpanSingleton _ b0)) (Submodule.mkQ_surjective _)
    ((Submodule.ker_mkQ _).trans (span_singleton_eq_range ..)) (by ext; simp [fb]) rfl, trace_pow_eq_finrank_mul (mul_ne_zero (NeZero.ne _) k0) fun μ o => (pow_mul ..).trans (congrArg (· ^ k) (hl μ o)), rb]
  simp [smul_pow, rq, pow_mul]; ring

end ProPGrothendieck.MonodromyTensorLemmas.S

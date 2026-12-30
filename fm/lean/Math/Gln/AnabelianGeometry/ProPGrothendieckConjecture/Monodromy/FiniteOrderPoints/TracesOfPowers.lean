import Mathlib

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module LinearMap
open Function (Injective Surjective)
section
variable {C W Z Q : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup Z] [Module C Z] [AddCommGroup Q] [Module C Q] [Module.Finite C W] [Module.Finite C Z] [Module.Finite C Q]
theorem trace_pow_eq_add_of_exact {ι : Z →ₗ[C] W} {π : W →ₗ[C] Q} (i : Injective ι) (s : Surjective π) (e : ker π = range ι) {F : End C Z} {J : End C W} {G : End C Q} (a : J ∘ₗ ι = ι ∘ₗ F) (b : π ∘ₗ J = G ∘ₗ π) (n : ℕ) : trace C W (J ^ n) = trace C Z (F ^ n) + trace C Q (G ^ n) := by
  replace a := (End.commute_pow_left_of_commute a n).symm
  replace b := (End.commute_pow_left_of_commute b.symm n).symm
  obtain ⟨σ, u⟩ := π.exists_rightInverse_of_surjective (range_eq_top.2 s)
  obtain ⟨ρ, v⟩ := ι.exists_leftInverse_of_injective (ker_eq_bot.2 i)
  have : J ^ n = (ι ∘ₗ (F ^ n)) ∘ₗ (ρ ∘ₗ (.id - σ ∘ₗ π)) + ((J ^ n) ∘ₗ σ) ∘ₗ π := LinearMap.ext fun w => by
    obtain ⟨z, q⟩ := e.le (show π (w - σ (π w)) = 0 by simpa [sub_eq_zero] using (congr($u (π w))).symm)
    simp only [a, LinearMap.add_apply, comp_apply, LinearMap.sub_apply, id_apply, ← q, show ρ (ι z) = z from LinearMap.congr_fun v z]
    rw [q, ← map_add, sub_add_cancel]
  rw [this, map_add, trace_comp_comm', trace_comp_comm' π, ← comp_assoc, ← comp_assoc σ, b, comp_assoc σ, u, comp_assoc ι, sub_comp, comp_assoc ι, range_le_ker_iff.1 e.ge, comp_zero, sub_zero, id_comp, v, id_comp, comp_id]
theorem trace_pow_eq_finrank_mul [IsAlgClosed C] {f : End C W} {n : ℕ} (n0 : n ≠ 0) {a : C} (h : ∀ μ, f.HasEigenvalue μ → μ ^ n = a) : trace C W (f ^ n) = finrank C W * a := by
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), (Multiset.eq_replicate_card (s := Polynomial.roots _)).2 fun μ m => show μ = a from ?_, Multiset.sum_replicate, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree, nsmul_eq_mul]
  obtain ⟨ν, o, rfl⟩ := (spectrum.map_pow_of_pos f n0.bot_lt).le ((End.mem_spectrum_iff_isRoot_charpoly _ μ).2 (Polynomial.isRoot_of_mem_roots m))
  exact h ν (End.hasEigenvalue_iff_mem_spectrum.2 o)
omit [Module.Finite C W] in
theorem pow_sub_smul_pow_apply_eigenvector {f : End C W} {μ a : C} {v} (h : f v = μ • v) (m n : ℕ) : ((f ^ m - a • 1) ^ n) v = (μ ^ m - a) ^ n • v :=
  have k : ∀ {f : End C W} {μ : C}, f v = μ • v → ∀ n, (f ^ n) v = μ ^ n • v := fun h n => n.rec (by simp) fun n i => by rw [pow_succ, End.mul_apply, h, map_smul, i, smul_smul, pow_succ']
  k (by simp [k h, sub_smul]) n
omit [Module.Finite C W] [Module.Finite C Z] in
theorem pow_sub_smul_pow_apply_intertwiner {ι : Z →ₗ[C] W} {F : End C Z} {J : End C W} (e : J ∘ₗ ι = ι ∘ₗ F) (a : C) (m n : ℕ) (v) : ((J ^ m - a • 1) ^ n) (ι v) = ι (((F ^ m - a • 1) ^ n) v) :=
  congr($(End.commute_pow_left_of_commute (f := ι) (g := F ^ m - a • 1) (g₂ := J ^ m - a • 1) (by rw [comp_sub, sub_comp, End.commute_pow_left_of_commute e]; ext; simp) n) v)
end
variable {p : ℕ} [hp : Fact p.Prime] {x : ℂ_[p]}
theorem padicComplex_norm_natCast₃ (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
theorem padicComplex_norm_p_pos_lt_one : 0 < ‖(p : ℂ_[p])‖ ∧ ‖(p : ℂ_[p])‖ < 1 := ⟨norm_pos_iff.2 (NeZero.ne _), padicComplex_norm_natCast₃ (p := p) p ▸ Padic.norm_p_lt_one⟩
variable (p) in
def lfO : Subring ℂ_[p] := ⟨⟨⟨⟨{a | ‖a‖ ≤ 1}, fun {a b} h k => (norm_mul a b).trans_le (mul_le_one₀ h (norm_nonneg _) k)⟩, norm_one.le⟩, fun h k => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k), norm_zero.trans_le zero_le_one⟩, fun {a} h => (norm_neg a).trans_le h⟩
theorem norm_pow_p_pow_sub_one_sub_le (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ p ^ n - 1 - (x - 1) ^ p ^ n‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x, h⟩ - 1 : lfO p) 1 n
  rw [show x ^ p ^ n = (x - 1) ^ p ^ n + 1 + p * (x - 1) * r by simpa using congrArg Subtype.val e, show ∀ a b : ℂ_[p], a + 1 + b - 1 - a = b from fun _ _ => by ring, mul_assoc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((lfO p).mul_mem (sub_mem h (one_mem _)) r.2)
theorem norm_pow_sub_one_eq_lifting_exponent (p2 : p ≠ 2) (m : ℕ) : ∀ x : ℂ_[p], ‖x - 1‖ ≤ ‖(p : ℂ_[p])‖ → ‖x ^ m - 1‖ = ‖(m : ℂ_[p])‖ * ‖x - 1‖ := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q m hq i =>
    intro x h
    suffices k : ‖x ^ q - 1‖ = ‖(q : ℂ_[p])‖ * ‖x - 1‖ by rw [pow_mul, i _ (k ▸ (mul_le_of_le_one_left (norm_nonneg _) (q : lfO p).2).trans h), k, Nat.cast_mul, norm_mul]; ring
    obtain ⟨a, rfl⟩ : ∃ a : lfO p, x = 1 + a := ⟨⟨_, h.trans padicComplex_norm_p_pos_lt_one.2.le⟩, (add_sub_cancel _ _).symm⟩
    obtain ⟨c, e⟩ : ∃ c : lfO p, (1 + a) ^ q = 1 + (q + a * (q.choose 2 + a * c)) * a := q.rec ⟨0, by simp⟩ fun k ⟨c, e⟩ => ⟨c + k.choose 2 + a * c, by rw [pow_succ, e, Nat.choose_succ_succ' k 1]; simp; ring⟩
    rw [add_sub_cancel_left] at h
    have l : ‖a * (q.choose 2 + a * c : ℂ_[p])‖ < ‖(q : ℂ_[p])‖ := by
      rw [norm_mul]
      obtain rfl | o := eq_or_ne p q
      · exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_right padicComplex_norm_p_pos_lt_one.1 ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (padicComplex_norm_natCast₃ (p := p) _ ▸ Padic.norm_natCast_lt_one_iff.2
          (hq.dvd_choose_self two_ne_zero (hq.two_le.lt_of_ne' p2))) ((norm_mul ..).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h.trans_lt padicComplex_norm_p_pos_lt_one.2) c.2)))))
      · rw [padicComplex_norm_natCast₃ q, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq).2 o)]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h.trans_lt padicComplex_norm_p_pos_lt_one.2) (q.choose 2 + a * c).2
    rw [show (1 + a.1) ^ q = 1 + (q + a * (q.choose 2 + a * c)) * a from congrArg Subtype.val e, add_sub_cancel_left, add_sub_cancel_left, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne', max_eq_left l.le]
theorem exists_trace_pow_sub_one_eq (p2 : p ≠ 2) {Z : Type} [AddCommGroup Z] [Module ℂ_[p] Z] {r m n : ℕ} (rk : finrank ℂ_[p] Z = r + 1) {ι : Z →ₗ[ℂ_[p]] Fin (r + 2) → ℂ_[p]} (i : Injective ι) {F : End ℂ_[p] Z} {J : Matrix _ _ _} (e : J.toLin' ∘ₗ ι = ι ∘ₗ F) {b} (b0 : b ≠ 0) (fb : F b = b) (m0 : m ≠ 0) {a : ℂ_[p]}
    (h : ∀ c, ∃ n : ℕ, ((F ^ m - a • 1) ^ n) c ∈ ℂ_[p] ∙ b) (x1 : ‖x‖ = 1) {ε} (ε0 : 0 ≤ ε) (ε1 : ε ^ p ^ n ≤ ‖(p : ℂ_[p])‖) (l : ∀ i j, ‖((J - x • 1) ^ (r + 2)) i j‖ ≤ ε) : ∃ u l : ℂ_[p], ∀ k ≠ 0, ((J ^ p ^ (n + (r + 2))) ^ k).trace - 1 = r * l ^ k + u ^ k := by
  have := Module.Finite.of_injective ι i
  let A := (ℂ_[p] ∙ b).mapQ (ℂ_[p] ∙ b) F ((Submodule.span_singleton_le_iff_mem ..).2 (show F b ∈ ℂ_[p] ∙ b by rw [fb]; exact Submodule.mem_span_singleton_self b))
  have rq : finrank ℂ_[p] (_ ⧸ range ι) = 1 := by have := (range ι).finrank_quotient_add_finrank; rw [finrank_range_of_inj i, rk, finrank_fin_fun] at this; omega
  obtain ⟨u, hu, -⟩ := existsUnique_eq_smul_id_of_finrank_eq_one rq ((range ι).mapQ (range ι) J.toLin' (by rintro _ ⟨z, rfl⟩; exact ⟨_, congr($e z).symm⟩))
  have k : ∀ μ, End.HasEigenvalue A μ → μ ^ m = a ∧ ‖μ - x‖ ^ p ^ (n + (r + 2)) ≤ ‖(p : ℂ_[p])‖ := fun μ o => by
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
    exact (pow_le_pow_of_le_one (norm_nonneg _) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (y.trans padicComplex_norm_p_pos_lt_one.2.le)) (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.lt_pow_self hp.out.one_lt).le)).trans y
  generalize n + (r + 2) = n at k
  obtain ⟨l, hl⟩ : ∃ l, ∀ μ, End.HasEigenvalue A μ → μ ^ p ^ n = l := (em (∃ ν, End.HasEigenvalue A ν)).elim (fun ⟨ν, o⟩ => ⟨ν ^ p ^ n, fun μ q => by
    have n1 : ∀ μ, End.HasEigenvalue A μ → ‖μ‖ = 1 := fun μ o => have := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((k μ o).2.trans_lt padicComplex_norm_p_pos_lt_one.2)
      by rw [← sub_add_cancel μ x, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x1 ▸ this.ne), x1, max_eq_right this.le]
    have ν0 := norm_pos_iff.1 (one_pos.trans_eq (n1 ν o).symm)
    have := norm_pow_sub_one_eq_lifting_exponent p2 m ((μ / ν) ^ p ^ n) (by
      rw [← sub_add_cancel (_ - 1) ((μ / ν - 1) ^ p ^ n)]
      refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_pow_p_pow_sub_one_sub_le (by simp [n1, o, q]) n) ?_)
      rw [norm_pow, div_sub_one ν0, norm_div, n1 ν o, div_one, ← sub_add_sub_cancel μ x]
      exact (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max ..) _).trans (max_rec' (· ^ p ^ n ≤ _) (k μ q).2 (norm_sub_rev ν x ▸ (k ν o).2)))
    rw [pow_right_comm, div_pow μ ν m, (k μ q).1, ← (k ν o).1, div_self (pow_ne_zero m ν0)] at this
    simpa [m0, sub_eq_zero, div_pow, div_eq_iff, ν0] using this⟩) fun o => ⟨0, fun μ q => (o ⟨μ, q⟩).elim⟩
  refine ⟨u ^ p ^ n, l, fun k k0 => ?_⟩
  have rb : finrank ℂ_[p] (Z ⧸ ℂ_[p] ∙ b) = r := by have := (ℂ_[p] ∙ b).finrank_quotient_add_finrank; rw [finrank_span_singleton b0] at this; omega
  rw [← pow_mul, ← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, trace_pow_eq_add_of_exact i (range ι).mkQ_surjective (range ι).ker_mkQ e (hu ▸ rfl : _ = (u • .id) ∘ₗ _), trace_pow_eq_add_of_exact (F := 1) (G := A) (ker_eq_bot.1 (ker_toSpanSingleton _ b0)) (Submodule.mkQ_surjective _)
    ((Submodule.ker_mkQ _).trans (span_singleton_eq_range ..)) (by ext; simp [fb]) rfl, trace_pow_eq_finrank_mul (mul_ne_zero (NeZero.ne _) k0) fun μ o => (pow_mul ..).trans (congrArg (· ^ k) (hl μ o)), rb]
  simp [smul_pow, rq, pow_mul]; ring
end ProPGrothendieck.MonodromyTensorLemmas.S

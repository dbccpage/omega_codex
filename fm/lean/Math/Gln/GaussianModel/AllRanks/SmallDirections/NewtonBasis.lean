import Gln.GaussianModel.AllRanks.SmallDirections.FejerBounds
import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisorPoles
import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing

noncomputable section

namespace Grand

open Maass RankTwoForms.Planes Filter NumberField Real Polynomial Finset Weil Scalar
open GaussianFoundations (Lin World ddeg)
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

namespace Scalar

variable {K : Type} [Field K] [NumberField K] {v : Weil.Place K} {τ : Scale}

theorem abv_add_le_exp {x y : K} {c : ℝ} (a : abv v x ≤ exp (c - infty K v)) (b : abv v y ≤ exp (c - infty K v)) : abv v (x + y) ≤ exp c := by
  simpa using abv_sum_le (s := univ) (y := ![x, y]) (c := 1) (by simpa [one_add_one_eq_two] using add_one_le_exp 1) (d := c - infty K v) (v := v) (by simp [a, b])

theorem coeff_prod_le {a : ℕ → K} {G : ℕ → ℝ} {E : ℝ} (h : ∀ i, abv v (a i) ≤ exp (G i)) (p : ∀ i, 0 ≤ G i + E) (k j : ℕ) :
    abv v ((∏ i ∈ range k, (X + C (a i))).coeff j) ≤ exp (∑ i ∈ range k, G i + j * E + k * infty K v) := by
  induction k generalizing j with
  | zero => cases j <;> simp [coeff_one, exp_nonneg]
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ, mul_add, coeff_add, coeff_mul_C]
    refine abv_add_le_exp ?_ (by grw [map_mul, ih, h, ← exp_add]; simp; linarith)
    rcases j with _ | j
    · simp [exp_nonneg]
    · grw [coeff_mul_X, ih]; simp; linarith [p k]

theorem exists_cycle {β : Type} {s : Finset β} (ne : s.Nonempty) : ∃ q : ℕ → β, (∀ i, q i ∈ s) ∧
    ∀ (f : β → ℝ) (B : ℝ), (∀ a, |f a| ≤ B) → ∀ k : ℕ, k * 𝔼 a ∈ s, f a ≤ ∑ i ∈ range k, f (q i) + 2 * #s * B := by
  have : NeZero #s := ⟨ne.card_ne_zero⟩
  refine ⟨fun i => s.equivFin.symm (.ofNat _ i), fun _ => Subtype.prop _, fun f B h k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain l | l := le_total k #s
  · have : 0 ≤ B := (abs_nonneg _).trans (h ne.choose)
    grw [expect_le ne fun a _ => (abs_le.1 (h a)).2, ← sum_le_sum fun i _ => (abs_le.1 (h _)).1, ← l]; simp; linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  have e (i) : Fin.ofNat #s (#s + i) = .ofNat _ i := Fin.ext (Nat.add_mod_left ..)
  simp only [sum_range_add, e, sum_range (n := #s), Fin.ofNat_val_eq_self, s.equivFin.symm.sum_comp (f ·), sum_coe_sort, Nat.cast_add, add_mul, card_mul_expect]
  linarith [ih k (by simpa)]

def newtonSeq (c : ℕ → Qbar) : Sequence Qbar := ⟨fun k => ∏ i ∈ range k, (X + C (c i)), by simp [degree_prod]⟩

def newton (c : ℕ → Qbar) : Qbar[X] ≃ₗ[Qbar] Qbar[X] := (basisMonomials Qbar).equiv ((newtonSeq c).basis (by simp)) (.refl ℕ)

theorem newton_monomial (c k a) : newton c (monomial k a) = C a * ∏ i ∈ range k, (X + C (c i)) := by
  rw [show monomial k a = a • basisMonomials Qbar k by simp [smul_monomial], map_smul, newton, Module.Basis.equiv_apply, smul_eq_C_mul, Sequence.basis_eq_self]; rfl

theorem newton_pow (c k) : newton c (X ^ k) = ∏ i ∈ range k, (X + C (c i)) := by simp [X_pow_eq_monomial, newton_monomial]

theorem degree_newton (c p) : (newton c p).degree = p.degree := by
  induction p using degree_lt_wf.induction with | _ p h =>
  obtain rfl | z := eq_or_ne p 0
  · simp
  have : (newton c (monomial p.natDegree p.leadingCoeff)).degree = p.degree := by simp [newton_monomial, degree_prod, z, degree_eq_natDegree z]
  conv_lhs => rw [← p.eraseLead_add_monomial_natDegree_leadingCoeff]
  rw [map_add, degree_add_eq_right_of_degree_lt, this]; rw [this, h _ (degree_eraseLead_lt z)]; exact degree_eraseLead_lt z

theorem isOper_newton (e : K →+* Qbar) {c : ℕ → K} {B : Weil.Divisor K} (p : 0 ≤ B) (h : ∀ v i, abv v (c i) ≤ exp (B v)) :
    IsOper Adm (fun _ : τ => newton (e ∘ c)) ∧ IsOper Adm fun _ : τ => (newton (e ∘ c)).symm := by
  have key (T : Qbar[X] ≃ₗ[Qbar] Qbar[X]) (d : ∀ p, (T p).degree = p.degree) (l : ∀ k j : ℕ, ∃ y, e y = (T (X ^ k)).coeff j ∧ ∀ v, abv v y ≤ exp (k * (B + infty K) v)) :
      IsOper Adm fun _ : τ => T := by
    choose y eq le using l
    refine .of_monomials (fun _ => T.isLinear) fun k s => ⟨by simpa [natDegree_eq_of_degree_eq (d _)], fun j => ?_⟩
    obtain ⟨m, s⟩ := s
    simp only [← eq]
    refine adm_of_le (D := (m : ℝ) • (B + infty K)) (s.mono fun i s v => ?_)
    have : 0 ≤ (B + infty K) v := add_nonneg p infty_nonneg v
    grw [le, s]; simp; linarith
  refine ⟨key _ (degree_newton _) fun k j => ⟨(∏ i ∈ range k, (X + C (c i))).coeff j, by rw [← coeff_map]; simp [newton_pow, Polynomial.map_prod],
    fun v => by simpa [mul_add] using coeff_prod_le (E := 0) (h v) (fun _ => by simpa using p v) k j⟩,
    key _ (fun p => by rw [← degree_newton (e ∘ c)]; simp) fun k => ?_⟩
  have step (p j) : ((newton (e ∘ c)).symm (newton (e ∘ c) p * X)).coeff j = (p * X).coeff j + -(p.coeff j * e (c j)) := by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, add_mul, coeff_add, a, b]; ring
    | monomial k a =>
      rw [(LinearEquiv.symm_apply_eq _ (y := monomial (k + 1) a + monomial k (-(a * e (c k))))).2 (by simp [newton_monomial, prod_range_succ]; ring)]
      simp only [monomial_mul_X, coeff_add, coeff_monomial]; split_ifs <;> simp [*]
  induction k with
  | zero =>
    rw [(LinearEquiv.symm_apply_eq _ (y := X ^ 0)).2 (by rw [newton_pow]; simp)]
    rintro (_ | j); exacts [⟨1, by simp⟩, ⟨0, by simp [coeff_one]⟩]
  | succ k ih =>
    intro j
    rw [pow_succ, ← (newton (e ∘ c)).apply_symm_apply (X ^ k), step]
    obtain ⟨y, a, b⟩ := ih j
    obtain ⟨z, a', b'⟩ : ∃ z, e z = ((newton (e ∘ c)).symm (X ^ k) * X).coeff j ∧ ∀ v, abv v z ≤ exp (k * (B + infty K) v) := by
      rcases j with _ | j; exacts [⟨0, by simp [exp_nonneg]⟩, by rw [coeff_mul_X]; exact ih j]
    refine ⟨z + -(y * c j), by simp [a, a'], fun v => abv_add_le_exp ?_ ?_⟩
    · grw [b']; simp; linarith [show 0 ≤ B v from p v]
    · grw [map_neg_eq_map, map_mul, b, h, ← exp_add]; simp; linarith

end Scalar

namespace SmallDir

variable {n M : ℕ} {K : Type} [Field K] [NumberField K] {c Y R : ℝ} (S : SmallDir n c Y K) {s : K}

def factorSize (R : ℝ) (M : ℕ) : Weil.Divisor K := S.cap.times (Sum.elim 0 1) + zeros K M + (2 * c + log⁺ R + 2) • infty K

theorem factorSize_nonneg (R M) : 0 ≤ S.factorSize R M :=
  have := S.const_nonneg
  have := posLog_nonneg (x := R)
  add_nonneg (add_nonneg (fun v => mul_nonneg (S.cap_nonneg v) (by cases v <;> simp)) (zeros_nonneg M)) (smul_nonneg (by positivity) infty_nonneg)

theorem abv_factor_le (z : M ≠ 0) (m : M * s ∈ S.members) (h : house s ≤ R) {t u} (a : t ∈ cube n Y) (b : u ∈ cube n Y) (v) :
    abv v (s + S.int (u - t)) ≤ exp (S.factorSize R M v - S.bias (M * s + (S.int (M • u) - S.int (M • t))) v) := abv_le_exp.2 fun ne => by
  rcases v with σ | 𝔭
  · have := S.posLog_add_le (R := 2) (t := u - t) s (by grw [norm_sub_le, (mem_cube S.pos.le).1 a, (mem_cube S.pos.le).1 b, two_mul])
    grw [Scalar.posLog_le_self zero_le_two, posLog_mono (house_nonneg _) h] at this
    exact (log_le_log ((abv _).pos ne) (norm_embedding_le_house _ σ)).trans ((le_max_right ..).trans (this.trans (by simp [factorSize, FewResiduesSubgroup.bias])))
  have k : M * s + (S.int (M • u) - S.int (M • t)) = M * (s + S.int (u - t)) := by simp only [map_nsmul, map_sub]; ring
  have := abv_le_exp.1 (S.abv_le 𝔭 (k ▸ add_mem m (sub_mem (S.int_mem_members _) (S.int_mem_members _)))) (mul_ne_zero (mod_cast z) ne)
  rw [logs_mul (mod_cast z) ne] at this
  rw [k]; simp [factorSize, zeros, FewResiduesSubgroup.bias] at this ⊢; linarith

theorem exists_roots : ∃ (a : ℕ → K) (B : Weil.Divisor K), 0 ≤ B ∧ (∀ v i, abv v (a i) ≤ exp (B v)) ∧ ∀ (R : ℝ) (M : ℕ), M ≠ 0 → ∃ (D F : Weil.Divisor K) (d : ℝ), 0 ≤ D ∧
    (∀ σ, D (.inl σ) = d) ∧ Weil.deg D ≤ (14 + 6 * 2 ^ n) * (c + log⁺ R + log M) ∧ ∀ s : K, M * s ∈ S.members → house s ≤ R → ∀ (k j : ℕ) (v),
      abv v ((∏ i ∈ range k, (X + C (s + a i))).coeff j) ≤ exp (k * D v + j * S.depth v + F v) := by
  have ne := cube_nonempty (n := n) S.pos.le
  obtain ⟨q, mem, cycle⟩ := exists_cycle (ne.product ne)
  refine ⟨fun i => S.int ((q i).2 - (q i).1), ∑ t ∈ cube n Y ×ˢ cube n Y, |logs (S.int (t.2 - t.1))|, sum_nonneg fun _ _ => abs_nonneg _, fun v i => abv_le_exp.2 fun _ =>
    ?_, fun R M z => ?_⟩
  · simp only [Finsupp.finsetSum_apply, Weil.abs_apply]; grw [← single_le_sum (by simp) (mem i), ← le_abs_self]
  refine ⟨S.factorSize R M + infty K + S.energy (cube n Y) fun t => S.int (M • t), (2 * #(cube n Y ×ˢ cube n Y) : ℝ) • S.depth, 2 * c + log⁺ R + 2 + 1,
    add_nonneg (add_nonneg (S.factorSize_nonneg R M) infty_nonneg) (S.dual_nonneg fun _ => sq_nonneg _), by simp [factorSize, FewResiduesSubgroup.energy, FewResiduesSubgroup.dual_apply], ?_,
    fun s m h k j v => ?_⟩
  · have l := S.deg_energy_le' (R := M * 2) z le_rfl (by linarith)
    grw [posLog_nat_mul, Scalar.posLog_le_self zero_le_two] at l
    have cap : S.cap.times (Sum.elim 0 1) ≤ S.cap := fun v => mul_le_of_le_one_right (S.cap_nonneg v) (by cases v <;> simp)
    simp only [factorSize, Weil.deg.map_add, Weil.deg.map_smul, smul_eq_mul, deg_zeros, deg_infty]
    grw [l, deg_mono cap, S.deg_cap]; nlinarith only [S.one_le_const, posLog_nonneg (x := R), log_natCast_nonneg M, pow_pos (two_pos (α := ℝ)) n]
  let f (t : _ × _) := S.bias (M * s + (S.int (M • t.2) - S.int (M • t.1))) v
  have bound (t) : |f t| ≤ S.depth v := by rw [← Weil.abs_apply]; exact S.abs_bias_le _ v
  refine (coeff_prod_le (G := fun i => S.factorSize R M v - f (q i)) (E := S.depth v) (fun i => S.abv_factor_le z m h (mem_product.1 (mem i)).1 (mem_product.1 (mem i)).2 v)
    (fun i => by linarith [(abs_le.1 (bound (q i))).2, show 0 ≤ S.factorSize R M v from S.factorSize_nonneg R M v]) _ _).trans (exp_le_exp.2 ?_)
  have mean : |𝔼 t ∈ cube n Y ×ˢ cube n Y, f t| ≤ S.energy (cube n Y) (fun t => S.int (M • t)) v := by
    simp only [f, expect_product, ← expect_at, S.expect_pairs (fun t => S.int_mem_members (M • t)) m]
    rw [← Weil.abs_apply, FewResiduesSubgroup.energy]; exact S.abs_dual_le (fun a => by grw [abs_mul, Complex.abs_re_le_norm]; simp) v
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul k, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  linarith [cycle f _ bound k, mul_le_mul_of_nonneg_left (abs_le.1 mean).1 k.cast_nonneg]

theorem exists_basis (n : ℕ) : ∃ A > (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {c Y} (S : SmallDir n c Y K) (e : K →+* Qbar),
    ∃ T : Qbar[X] ≃ₗ[Qbar] Qbar[X], (∀ p, (T p).degree = p.degree) ∧ ∀ τ : Scale, IsOper Adm (fun _ : τ => T) ∧ IsOper Adm (fun _ : τ => T.symm) ∧
      ∀ {L : Lin} [World L] (W : AllFields τ L) (R : ℝ) (M : ℕ), M ≠ 0 → ∀ w ≥ (0 : ℝ), ∀ κ ≥ (0 : ℝ), ∃ D ≥ 0, ddeg D ≤ A * (c + log⁺ R + log M) * (w + κ * Y ^ n) ∧
        ∀ s : K, M * s ∈ S.members → house s ≤ R → ∀ k j : τ → ℕ, (∀ᶠ i in τ.𝒰, k i ≤ w * τ.N i) → (∀ᶠ i in τ.𝒰, j i ≤ κ * τ.N i) →
          W.Size D fun i => (taylor (e s) (T (X ^ k i))).coeff (j i) := by
  refine ⟨14 + 6 * 2 ^ n, by positivity, fun {K _ _ c Y} S e => ?_⟩
  obtain ⟨a, B, p, bound, h⟩ := S.exists_roots
  refine ⟨newton (e ∘ a), degree_newton _, fun τ => and_assoc.1 ⟨isOper_newton e p bound, fun W R M z w pw κ pκ => ?_⟩⟩
  obtain ⟨D, F, d, p, inf, le, h⟩ := h R M z
  obtain ⟨V, q, eq, size⟩ := exists_size e W (c := w * d) (add_nonneg (smul_nonneg pw p) (smul_nonneg pκ S.depth_nonneg)) (by simp [inf])
  refine ⟨V, q, ?_, fun s m l k j lk lj => size _ ?_⟩
  · have := S.pos
    simp only [eq, map_add, map_smul, smul_eq_mul]
    grw [le, S.deg_depth (by positivity), mul_add _ w, mul_comm w, mul_left_comm κ]; gcongr _ + ?_ * _
    nlinarith only [S.one_le_const, posLog_nonneg (x := R), log_natCast_nonneg M, pow_pos (two_pos (α := ℝ)) n]
  have eq (k j : ℕ) : (taylor (e s) (newton (e ∘ a) (X ^ k))).coeff j = e ((∏ i ∈ range k, (X + C (s + a i))).coeff j) := by
    rw [← coeff_map]; simp [newton_pow, Polynomial.map_prod, taylor_apply, Polynomial.prod_comp, add_assoc]
  simp only [eq]
  refine .of_le F ((lk.and lj).mono fun i b v => (h s m l ..).trans (exp_le_exp.2 ?_))
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right b.2 (S.depth_nonneg v), mul_le_mul_of_nonneg_right b.1 (p v)]

end SmallDir

end Grand

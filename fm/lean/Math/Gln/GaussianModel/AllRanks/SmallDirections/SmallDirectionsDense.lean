import Gln.GaussianModel.AllRanks.SmallDirections.SmallnessCriterion
import Gln.GaussianModel.AllRanks.SmallDirections.DirectionEquations

namespace Grand

open NumberField IsDedekindDomain Real Finset Weil Scalar Filter
open scoped BigOperators Pointwise

namespace Scalar

variable {n m p M N J k q : ℕ} {X : ℝ} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {ϱ : K}

theorem exists_conjugate [Fact p.Prime] [IsGalois ℚ K] (ι : K →+* ℂ_[p]) (h : char (.inr 𝔭) = p) : ∃ σ : K ≃+* K, ∀ x, ‖ι x‖ ≤ 1 → abv (.inr 𝔭) (σ x) ≤ 1 := by
  have le (a : 𝓞 K) : ‖ι a‖ ≤ 1 :=
    (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).isIntegral_iff_v_le_one.1
      (a.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) ι (Subsingleton.elim ..))
  let P : Ideal (𝓞 K) := ⟨⟨⟨{a | ‖ι a‖ < 1}, fun a b => by simpa using (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a b)⟩, by simp⟩,
    fun a _ b => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (le a)).trans_lt b⟩
  have mem {a} : a ∈ P ↔ ‖ι a‖ < 1 := .rfl
  have : P.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem], fun h => by
    simp only [mem] at h ⊢; contrapose! h; simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  have : P.LiesOver (𝔭.asIdeal.under ℤ) := ⟨Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' fun a b => by
    obtain ⟨c, rfl⟩ := (abv_int_lt_one (𝔭 := 𝔭) (m := a)).1 (by simpa using abv_lt_one.2 b)
    exact Ideal.mul_mem_right _ _ (mem.2 (by simpa [h] using (norm_algebraMap' ℂ_[p] _).trans_lt (Padic.norm_p_lt_one (p := p))))⟩
  obtain ⟨σ, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (𝔭.asIdeal.under ℤ) P 𝔭.asIdeal (K ≃ₐ[ℚ] K)
  refine ⟨σ, fun x l => ?_⟩
  have key {a d : 𝓞 K} (out : d ∉ 𝔭.asIdeal) (e : σ x * d = a) : abv (.inr 𝔭) (σ x) ≤ 1 := by
    have : abv (.inr 𝔭) (a : K) ≤ 1 := 𝔭.adicAbv_coe_le_one _ a
    rw [← e, map_mul] at this; exact (le_mul_of_one_le_right (by simp) (not_lt.1 (abv_lt_one.not.2 out))).trans this
  obtain ⟨a, d, k | k⟩ := 𝔭.exists_primeCompl_mul_eq_or_mul_eq (σ x)
  · exact key d.2 k
  have iff (a : 𝓞 K) : a ∈ 𝔭.asIdeal ↔ ‖ι (σ.symm a)‖ < 1 := e ▸ Ideal.mem_pointwise_smul_iff_inv_smul_mem
  refine key (fun b => d.2 ((iff _).2 ?_)) k
  rw [show (d.1 : K) = _ from k.symm]; simpa using (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt ((iff _).1 b)

variable [NeZero k] {H : IntegralBasisVectors n k F} {a : Fin k → 𝓞 F} {ι : F →+* K} {x : Fin k → K} {b : Fin J → K}

variable (m M J H a) in
theorem exists_field [Fact p.Prime] (o : 1 ≤ X) (unit : ¬p ∣ N) (two : 1 < q) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : F →+* K),
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), char (.inr 𝔭) = p →
      ∃ (ϱ : K) (x : Fin k → K) (b : Fin J → K), Solves m X H a N p M q ι ϱ x b ∧ ∀ i, abv (.inr 𝔭) (x i) ≤ 1 := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  choose ϱ x b h le using fun ι => exists_solves m H ι o a unit M J two g.toRingHom
  obtain ⟨K, _, _, _, f, ι, s⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* AlgebraicClosure ℚ) (_ : F →+* K),
      ⋃ ι, insert (ϱ ι) (Set.range (x ι) ∪ Set.range (b ι)) ⊆ Set.range f := by
    have ι : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let s := Set.range (ι ∘ Module.finBasis ℚ F) ∪ ⋃ ι, insert (ϱ ι) (Set.range (x ι) ∪ Set.range (b ι))
    let K := FiniteGaloisIntermediateField.adjoin ℚ s
    have sub := FiniteGaloisIntermediateField.subset_adjoin ℚ s
    refine ⟨K, _, { to_finiteDimensional := K.finiteDimensional }, K.isGalois, K.1.val, ι.toRingHom.codRestrict K.1 fun y => ?_, fun y m => ⟨⟨y, sub (.inr m)⟩, rfl⟩⟩
    change ι y ∈ _
    rw [← (Module.finBasis ℚ F).sum_repr y, map_sum]
    exact sum_mem fun i _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (SubfieldClass.ratCast_mem K.1 _) (sub (.inl ⟨i, rfl⟩))
  refine ⟨K, _, inferInstance, ι, fun 𝔭 e => ?_⟩
  obtain ⟨σ, l⟩ := exists_conjugate (g.toRingHom.comp f) e
  obtain ⟨ϱ, x, b, h, le, s⟩ : ∃ (ϱ x : _) (b : Fin J → _), Solves m X H a N p M q (f.comp (σ.symm.toRingHom.comp ι)) ϱ x b ∧ (∀ i, ‖g (x i)‖ ≤ 1) ∧
    insert ϱ (Set.range x ∪ Set.range b) ⊆ Set.range f := ⟨_, _, _, h _, le _, Set.iUnion_subset_iff.1 s _⟩
  simp only [Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_range_iff_exists_comp] at s
  obtain ⟨⟨ϱ, rfl⟩, ⟨x, rfl⟩, b, rfl⟩ := s
  have := (solves_map σ.toRingHom).2 ((solves_map f).1 h)
  rw [show σ.toRingHom.comp (σ.symm.toRingHom.comp ι) = ι by ext; simp] at this
  exact ⟨_, _, _, this, fun i => l _ (le i)⟩

namespace Solves
variable (h : Solves m X H a N p M q ι ϱ x b)
include h

theorem near (e : char (.inr 𝔭) = p) (le : ∀ i, abv (.inr 𝔭) (x i) ≤ 1) : abv (.inr 𝔭) ϱ < 1 ∧
    ∀ i, abv (.inr 𝔭) (N * x i - ι (a i)) = abv (.inr 𝔭) ϱ ^ ((k + 1) * (Module.finrank ℚ F).factorial * M + (i + 1)) := by
  subst e
  have root := h.root
  have big := Nat.le_mul_of_pos_right (k + 1) (Module.finrank ℚ F).factorial_pos
  generalize (k + 1) * (Module.finrank ℚ F).factorial = R at *
  have pos : 0 < abv (.inr 𝔭) ϱ := (abv _).pos (ne_zero_pow (n := R) (by omega) (root ▸ NeZero.ne _))
  have lt : abv (.inr 𝔭) ϱ < 1 := lt_of_pow_lt_pow_left₀ R zero_le_one (by rw [← map_pow, root, one_pow, abv_nat_lt_one])
  refine ⟨lt, fun i => ?_⟩
  have : abv (.inr 𝔭) (bumpForm m X H ι x i 0) ≤ 1 := by
    simp only [bumpForm, map_prod, zero_add, H.form_apply]
    exact prod_le_one₀ (by simp) fun u _ => sum_induction _ (abv (.inr 𝔭) · ≤ 1) (fun _ _ a b => (ultra 𝔭 ..).trans (max_le a b)) (by simp)
      fun j _ => by grw [map_mul, le, abv_le_one 𝔭 (map_isIntegral_int ι (H.integral ..)), one_mul]
  rw [h.eq i, add_assoc, add_sub_cancel_left, ← root, ← pow_mul, ← pow_mul, ← pow_add, (ultra 𝔭).add_eq_left_of_lt (abv _).map_neg, map_pow]
  simp only [map_mul, map_pow]; grw [this, one_pow, mul_one]
  exact pow_lt_pow_right_of_lt_one₀ pos lt (by linarith [i.2])

theorem independent (e : char (.inr 𝔭) = p) (le : ∀ i, abv (.inr 𝔭) (x i) ≤ 1) {t : Fin k → F} (z : ∑ i, ι (t i) * x i = 0) : t = 0 := funext fun i =>
  eq_zero_of_abv 𝔭 (e ▸ h.root) (y := Fin.cons 1 fun i => N * x i - ι (a i))
    (Fin.cases ⟨0, by simp⟩ fun i => ⟨(Module.finrank ℚ F).factorial * M, by simpa [mul_assoc] using (h.near e le).2 i⟩) ι (Fin.cons (∑ i, t i * a i) t)
    (by simp [Fin.sum_univ_succ (n := k), mul_sub, mul_left_comm _ (N : K), ← mul_sum, z]) i.succ

theorem log_le (z : p ≠ 0) (v : Place K) {y B : ℝ} (y0 : 0 ≤ y) {i} (size : house (a i : F) ≤ B) (l : abv v (N * x i) ≤ exp y) (ne : bumpForm m X H ι x i 0 ≠ 0) :
    q * log (abv v (bumpForm m X H ι x i 0)) ≤ y + ((B + p ^ M * p) • infty K + zeros K (p ^ (M + 1)) : Divisor K) v := by
  have o : (1 : ℝ) ≤ p := mod_cast z.bot_lt
  have root : abv v (ϱ ^ (i.1 + 1)) ≤ max 1 (abv v p) := by
    have big := Nat.le_mul_of_pos_right (k + 1) (Module.finrank ℚ F).factorial_pos
    rw [← h.root, map_pow, map_pow, le_max_iff]; exact (le_total _ 1).imp (pow_le_one₀ (by simp)) (pow_le_pow_right₀ · (by omega))
  have : abv v (N * x i - (ι (a i) + p ^ M * ϱ ^ (i.1 + 1))) ≤ exp (y + (B + p ^ M * p) * infty K v) := by
    rcases v with σ | 𝔭
    · have s : abv (.inl σ) (ι (a i)) ≤ B := (norm_embedding_le_house _ (σ.comp ι)).trans size
      have := (house_nonneg _).trans size
      grw [AbsoluteValue.sub_le_add, l, AbsoluteValue.add_le, map_mul, root, s, exp_add, ← add_one_le_exp (_ * _)]
      simp [o]; nlinarith [one_le_exp y0, show 0 ≤ B + p ^ M * p by positivity]
    rw [infty_inr, mul_zero, add_zero]
    exact abv_sub_le (ultra 𝔭) l (((ultra 𝔭 ..).trans (max_le (abv_le_one 𝔭 (map_isIntegral_int ι (a i).isIntegral_coe))
      (by grw [map_mul, root, map_pow, abv_nat_le, abv_nat_le]; simp))).trans (one_le_exp y0))
  rw [h.eq i, add_sub_cancel_left] at this
  have a := abv_le_exp.1 this (by simp [z, ne])
  have b := mul_nonneg (log_natCast_nonneg (p ^ (M + 1))) (infty_nonneg v)
  rw [logs_mul (by simpa) (by simp [ne]), logs_pow _ q] at a
  simp only [zeros, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, logs_apply, Nat.cast_pow] at a b ⊢; linarith

end Solves

theorem abv_nat_le_exp (v : Place K) (N : ℕ) : abv v N ≤ exp (N * infty K v) := by
  rcases v with σ | 𝔭
  · simp; linarith [add_one_le_exp N]
  · simpa using abv_nat_le 𝔭 N

end Scalar

theorem SmallDir.exists_near {n k : ℕ} [NeZero n] [NeZero k] {F : Type} [Field F] [NumberField F] (θ : (Fin n → ℚ) ≃ₗ[ℚ] Fin k → F) :
    ∃ C, ∀ X ≥ (1 : ℝ), ∀ α : Fin k → F, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ M J : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : F →+* K),
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), char (.inr 𝔭) = p → ∃ (S : SmallDir n C X K) (b : Fin J → K) (x : Fin k → K), Function.Injective S.site ∧ S.Offsets b ∧
        (∀ t, S.site t = ∑ i, ι (θ t i) * x i) ∧ ∀ i, abv (.inr 𝔭) (x i - ι (α i)) ≤ abv (.inr 𝔭) (p : K) ^ M := by
  classical
  obtain ⟨H, A, a0, coord⟩ := exists_integralBasisVectors θ
  obtain ⟨m, C, small⟩ := exists_of_solution H
  refine ⟨C, fun X o α => ?_⟩
  obtain ⟨N, n0, int⟩ := exists_denominator α
  obtain ⟨a, ea⟩ : ∃ a : Fin k → 𝓞 F, ∀ i, (a i : F) = H.den • (N * α i) := ⟨fun i => ⟨_, (int i).nsmul H.den⟩, fun _ => rfl⟩
  obtain ⟨B, size⟩ := Finite.exists_le fun i => house (a i : F)
  filter_upwards [eventually_gt_atTop (A * N * H.den)] with p large prime M J
  have unit := Nat.not_dvd_of_pos_of_lt (by have := H.den_ne; positivity) large
  have := Fact.mk prime
  let δ (q : ℕ) : ℝ := (#(walks n m X) : ℝ)⁻¹ / q
  have lim (c) : ∀ᶠ q in atTop, δ q * c ≤ 1 / 2 := ((tendsto_const_div_atTop_nhds_zero_nat _).mul_const c).eventually_le_const (by simp)
  obtain ⟨q, two, l₁, l₂, l₃⟩ := ((eventually_gt_atTop 1).and ((lim (X ^ n)).and ((lim (A * N + (B + p ^ M * p))).and (lim (log (p ^ (M + 1) : ℕ)))))).exists
  obtain ⟨K, _, _, ι, h⟩ := exists_field m M J H a o unit two
  refine ⟨K, _, inferInstance, ι, fun 𝔭 e => ?_⟩
  obtain ⟨ϱ, x, b, h, le⟩ := h 𝔭 e
  obtain ⟨s, es⟩ : ∃ s : (Fin n → ℚ) →ₗ[ℚ] K, ∀ t, s t = ∑ i, ι (θ t i * A) * x i :=
    ⟨(AddMonoidHom.mk' (fun t => ∑ i, ι (θ t i * A) * x i) (by simp [add_mul, sum_add_distrib])).toRatLinearMap, fun _ => rfl⟩
  have inj : Function.Injective s := (injective_iff_map_eq_zero s).2 fun t z => θ.map_eq_zero_iff.1 <| funext fun i => by
    simpa [a0] using congrFun (h.independent e le ((es t).symm.trans z)) i
  have eq (t : Fin n → ℤ) : s (fun i => t i) = H.form ι x t := by simp only [es, H.form_apply, coord, mul_comm (A : F)]
  have mean {i b} (z : bumpForm m X H ι x i b ≠ 0) (v) :
      𝔼 u ∈ walks n m X, log (abv v (b + H.form ι x (bump X H i u))) = log (abv v (bumpForm m X H ι x i b)) / #(walks n m X) := by
    rw [expect_eq_sum_div_card, bumpForm, map_prod, log_prod fun u a => (abv v).ne_zero (prod_ne_zero_iff.1 z u a)]
  have b0 := (house_nonneg _).trans (size 0)
  obtain ⟨S, site, off⟩ := small X o _ _ ⟨ι, x, rfl⟩ inj eq (univ.image b) (δ q) (δ q • ((A * N + (B + p ^ M * p)) • infty K + zeros K (p ^ (M + 1))))
    (by positivity) l₁ (smul_nonneg (by positivity) (add_nonneg (smul_nonneg (by positivity) infty_nonneg) (zeros_nonneg _)))
    (by simp only [map_smul, map_add, deg_infty, deg_zeros, smul_eq_mul]; linarith) (fun σ => by simp; linarith)
    (fun v y y0 i l => by
      have z : bumpForm m X H ι x i 0 ≠ 0 := prod_ne_zero_iff.2 fun u a => by
        rw [zero_add, ← eq, map_ne_zero_iff _ inj]; simpa [funext_iff] using bump_ne_zero (H := H) o i a
      have := mean z v
      simp only [zero_add] at this
      have pos : 0 ≤ infty K v := infty_nonneg v
      have key := mul_le_mul_of_nonneg_left (h.log_le prime.ne_zero v (y := (A * N : ℕ) * infty K v + y) (by positivity) (size i)
        (by grw [Nat.cast_mul _ H.den, mul_assoc, ← H.form_vec ι, map_mul, l, abv_nat_le_exp, exp_add]) z) (show 0 ≤ δ q by positivity)
      rw [this]; convert key using 1
      · dsimp only [δ]; field
      · simp; ring)
    (forall_mem_image.2 fun j _ v => by
      rw [mean (h.torsion j).isUnit.ne_zero, show abv v _ = 1 from ((abv v).toMonoidHom.isOfFinOrder (h.torsion j)).eq_one ((abv v).nonneg _)]; simp)
  simp only [forall_mem_image, mem_univ, true_implies] at off
  refine ⟨S, b, fun i => A * x i, site ▸ inj, ⟨fun j => (@off j).1, fun j => (@off j).2, fun {c t} e => funext fun j => ?_⟩, by simp [site, es, mul_assoc], fun i => ?_⟩
  · simpa using congrFun (h.indep (c ·) (θ t · * A) (by simpa [site, es, Algebra.smul_def] using e)) j
  have near := (h.near e le).2 i
  rw [show (A * N * H.den : ℕ) * x i - ι (a i) = (N * H.den : ℕ) * (A * x i - ι (α i)) by simp [ea]; ring, map_mul,
    abv_nat_eq_one 𝔭 fun d => unit (mul_assoc A .. ▸ e ▸ d.mul_left A), one_mul] at near
  rw [near, ← h.root, map_pow, ← pow_mul]
  exact pow_le_pow_of_le_one (by simp) (h.near e le).1.le (by simp)

end Grand

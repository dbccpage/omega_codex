import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {F : IntermediateField K (Qb p)}
theorem Te_of_pow_eq_one {ω : Qb p} {N : ℕ} (n : ¬ p ∣ N) (h : ω ^ N = 1) : PadicElementCondition ω := by
  have z : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at n)
  refine ⟨N.totient, (Nat.totient_pos.2 z).ne', ?_⟩
  rw [pow_eq_pow_mod _ h, (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 n) :), ← pow_eq_pow_mod _ h, pow_one]
theorem norm_algHom_apply_eq (σ : F →ₐ[K] Qb p) (x : F) : ‖σ x‖ = ‖x.1‖ := norm_algHom_eq_norm_algHom (σ.restrictScalars ℚ_[p]) (F.val.restrictScalars ℚ_[p]) x
theorem zpow_le_mul_zpow_of_lt {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {i j : ℤ} (h : b ^ i < b ^ j) : b ^ i ≤ b * b ^ j := by
  rw [zpow_lt_zpow_iff_right_of_lt_one₀ b0 b1] at h
  rw [mul_comm, ← zpow_add_one₀ b0.ne']
  exact zpow_le_zpow_right_of_le_one₀ b0 b1.le h
section
variable [FiniteDimensional K F] {b : ℝ}
theorem exists_norm_eq_zpow_of_finrank (b0 : 0 < b) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) (x : F) (h : x ≠ 0) : ∃ k : ℤ, ‖x.1‖ = b ^ k := by
  obtain ⟨k, e⟩ := hK _ (Algebra.norm K x).2 (by simpa using h)
  refine ⟨k, (pow_left_inj₀ (norm_nonneg _) (zpow_pos b0 k).le (Module.finrank_pos (R := K) (M := F)).ne').1 ?_⟩
  rw [← zpow_natCast (b ^ k), ← zpow_mul, mul_comm, ← e]
  refine .symm ((congrArg norm (Algebra.norm_eq_prod_embeddings K (Qb p) x)).trans ?_)
  simp [norm_algHom_apply_eq, AlgHom.card]
theorem exists_norm_eq_of_norm_eq_pow_finrank (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) (T : ∀ a, PadicElementCondition a → a ∈ K) (ϖ : K) (w : ‖ϖ.1‖ = b ^ Module.finrank K F) :
    ∃ z : F, ‖z.1‖ = b := by
  let S : AddSubgroup ℤ := ⟨⟨⟨{k | ∃ x : F, ‖x.1‖ = b ^ k}, fun ⟨x, e⟩ ⟨y, f⟩ => ⟨x * y, by simp [e, f, zpow_add₀ b0.ne']⟩⟩, 1, by simp⟩, fun ⟨x, e⟩ => ⟨x⁻¹, by simp [e]⟩⟩
  obtain ⟨r, hr⟩ := Int.subgroup_cyclic S
  have m : ∀ k : ℤ, (∃ x : F, ‖x.1‖ = b ^ k) ↔ (r.natAbs : ℤ) ∣ k := fun k => by
    rw [Int.natAbs_dvd]
    refine (Iff.of_eq (congrArg (k ∈ ·) hr)).trans (AddSubgroup.mem_closure_singleton.trans (exists_congr fun a => ?_))
    rw [smul_eq_mul, mul_comm, eq_comm]
  generalize r.natAbs = R at m
  obtain ⟨z, hz⟩ := (m R).2 dvd_rfl
  obtain ⟨e, he⟩ := Int.natCast_dvd_natCast.1 ((m (Module.finrank K F)).1 ⟨algebraMap K F ϖ, by simpa using w⟩)
  have n0 := Module.finrank_pos (R := K) (M := F)
  have e0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  by_cases o : R = 1
  · exact ⟨z, by simpa [o] using hz⟩
  exfalso
  have R0 : R ≠ 0 := by rintro rfl; omega
  let V := Submodule.span K (Set.range fun i : Fin e => z ^ i.1)
  obtain ⟨φ, f0, f1⟩ := V.exists_le_ker_of_lt_top (Submodule.lt_top_of_finrank_lt_finrank (by
    refine (finrank_range_le_card _).trans_lt ?_
    rw [he, Fintype.card_fin]
    exact lt_mul_of_one_lt_left e0 (by omega)))
  obtain ⟨c, rfl⟩ := ((Algebra.traceForm K F).toDual (traceForm_nondegenerate K F)).surjective φ
  set φ := (Algebra.traceForm K F).toDual (traceForm_nondegenerate K F) c with hφ
  have k : ∀ (n : ℕ) x, ‖(φ x).1‖ ≤ ‖c.1‖ * ‖x.1‖ * b ^ n := fun n => by
    induction n with
    | zero =>
      intro x
      refine (congrArg norm (trace_eq_sum_embeddings (Qb p) (K := K) (x := c * x))).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_)
      rw [norm_algHom_apply_eq]; simp
    | succ n ih =>
      intro x
      by_cases x0 : x = 0
      · simp [x0]
      obtain ⟨k, hk⟩ := exists_norm_eq_zpow_of_finrank b0 hK x x0
      obtain ⟨k, rfl⟩ := (m k).1 ⟨x, hk⟩
      have i0 := Int.emod_nonneg k (Int.natCast_ne_zero.2 e0.ne')
      have i1 := Int.emod_lt_of_pos k (Int.natCast_pos.2 e0)
      have i2 := Int.mul_ediv_add_emod k e
      lift k % e to ℕ using i0 with i
      have v : ‖ϖ.1 ^ (k / e) * z.1 ^ i‖ = ‖x.1‖ := by
        rw [norm_mul, norm_zpow, norm_pow, w, hz, hk, he, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ b0.ne']
        congr 1; push_cast; linear_combination (R : ℤ) * i2
      have x1 : 0 < ‖x.1‖ := by simpa using x0
      obtain ⟨N, t, a1, a2, a3⟩ := exists_teichmuller_rootOfUnity_near (x := x.1 / (ϖ.1 ^ (k / e) * z.1 ^ i)) (by rw [norm_div, v, div_self x1.ne'])
      rw [div_sub' (norm_pos_iff.1 (v ▸ x1)), norm_div, v, div_lt_one x1] at a3
      let y := x - ((⟨t, T t (Te_of_pow_eq_one a1 a2)⟩ * ϖ ^ (k / e) : K) • z ^ i)
      have y1 : ‖y.1‖ < ‖x.1‖ := by
        refine lt_of_eq_of_lt (congrArg norm ?_) a3
        have : (ϖ ^ (k / e)).1 = ϖ.1 ^ (k / e) := map_zpow₀ K.val _ _
        show x.1 - t * (ϖ ^ (k / e)).1 * z.1 ^ i = _
        rw [this]; ring
      have y2 : ‖y.1‖ ≤ b * ‖x.1‖ := by
        by_cases y0 : y = 0
        · rw [y0]; simp; positivity
        obtain ⟨j, hj⟩ := exists_norm_eq_zpow_of_finrank b0 hK y y0
        rw [hj, hk] at y1 ⊢
        exact zpow_le_mul_zpow_of_lt b0 b1 y1
      have : φ y = φ x := by
        rw [map_sub, map_smul, f1 (Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩), smul_zero, sub_zero]
      rw [← this]
      refine (ih y).trans ?_
      rw [pow_succ', ← mul_assoc, mul_assoc _ _ b, mul_comm _ b]
      gcongr
  refine f0 (LinearMap.ext fun x => Subtype.ext (norm_le_zero_iff.1 ?_))
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one b0.le b1).const_mul _) (k · x)
omit [FiniteDimensional K F] in
theorem norm_term_le_norm_sum_smul_pow (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) {z : F} (hz : ‖z.1‖ = b) (a : Fin (Module.finrank K F) → K) (i) :
    ‖(a i).1 * z.1 ^ i.1‖ ≤ ‖(∑ i, a i • z ^ i.1).1‖ := by
  by_cases o : a i = 0
  · simp [o]
  have e : (∑ i, a i • z ^ i.1).1 = ∑ i with a i ≠ 0, (a i).1 * z.1 ^ i.1 := by
    rw [Finset.sum_filter_of_ne (p := fun i => a i ≠ 0) fun i _ h g => h (by simp [g])]
    exact map_sum F.val _ _
  rw [e, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, by simpa⟩]
  · exact Finset.le_sup' (fun i => ‖(a i).1 * z.1 ^ i.1‖) (by simpa)
  intro i hi j hj n h
  obtain ⟨k, hk⟩ := hK _ (a i).2 (by simpa using hi)
  obtain ⟨l, hl⟩ := hK _ (a j).2 (by simpa using hj)
  simp only [norm_mul, norm_pow, hk, hl, hz] at h
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ b0.ne', ← zpow_add₀ b0.ne', zpow_right_inj₀ b0 b1.ne] at h
  have := congrArg (· % (Module.finrank K F : ℤ)) h
  simp only [Int.mul_add_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2, Nat.cast_inj] at this
  exact n (Fin.ext this)
theorem exists_sum_smul_pow_eq_of_norm_eq (b0 : 0 < b) (b1 : b < 1) (hK : ∀ a ∈ K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = b ^ (Module.finrank K F * k)) {z : F} (hz : ‖z.1‖ = b) (x : F) :
    ∃ a : Fin (Module.finrank K F) → K, ∑ i, a i • z ^ i.1 = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun, LinearIndependent.span_eq_top_of_card_eq_finrank' _ (by simp)]
  · trivial
  refine Fintype.linearIndependent_iff.2 fun a h i => ?_
  have := norm_term_le_norm_sum_smul_pow b0 b1 hK hz a i
  have z0 : z.1 ≠ 0 := norm_pos_iff.1 (hz ▸ b0)
  rw [h, ZeroMemClass.coe_zero, norm_zero, norm_le_zero_iff] at this
  simpa [z0] using this
end
abbrev algebraicClosureIntegers (p : ℕ) [Fact p.Prime] := (Valued.v : Valuation (Qb p) NNReal).integer
theorem mem_algebraicClosureIntegers_iff (x : Qb p) : x ∈ algebraicClosureIntegers p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def]; rfl
theorem norm_derivative_eval_root_eq_prod {ι : Type} [Fintype ι] {g : (Qb p)[X]} (hg : g ∈ (mapRingHom (algebraicClosureIntegers p).subtype).range) (r : ι → Qb p) (i : ι) (r1 : ∀ j, ‖r j‖ < 1) (r0 : ∀ j, r j ≠ 0) (ri : Function.Injective r)
    (rg : ∀ j, g.eval (r j) = 0) (g0 : ‖g.eval 0‖ = ∏ j, ‖r j‖) : ‖(derivative g).eval (r i)‖ = ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
  obtain ⟨g, rfl⟩ := hg
  lift r to ι → algebraicClosureIntegers p using fun j => (mem_algebraicClosureIntegers_iff _).2 (r1 j).le
  have e : (∏ j, (X - C (r j))).map (algebraicClosureIntegers p).subtype = ∏ j, (X - C (r j).1) := by simp [Polynomial.map_prod]
  obtain ⟨h, rfl⟩ := (map_dvd_map (algebraicClosureIntegers p).subtype Subtype.val_injective (y := g) (monic_prod_X_sub_C r Finset.univ)).1
    (e ▸ Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C ri).set_pairwise _) fun j _ => dvd_iff_isRoot.2 (rg j))
  have q : ∀ x : algebraicClosureIntegers p, (h.map (algebraicClosureIntegers p).subtype).eval x.1 = (h.eval x).1 := fun x => eval_map_apply (algebraicClosureIntegers p).subtype x
  rw [coe_mapRingHom, Polynomial.map_mul, e] at g0 ⊢
  have h0 : ‖(h.eval 0).1‖ = 1 := by
    rw [← q]
    simpa [eval_prod, Finset.prod_eq_zero_iff, r0] using g0
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (r i) 0 h
  have h1 : ‖(h.eval (r i)).1‖ = 1 := by
    have : ‖(r i).1 * c.1‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (r1 i) ((mem_algebraicClosureIntegers_iff _).1 c.2)
    rw [sub_zero, sub_eq_iff_eq_add] at hc
    rw [hc, Subring.coe_add, Subring.coe_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact this.ne), h0, max_eq_right this.le]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, derivative_mul]
  simp [eval_prod, q, h1]
end ProPGrothendieck.CurveTowers.R

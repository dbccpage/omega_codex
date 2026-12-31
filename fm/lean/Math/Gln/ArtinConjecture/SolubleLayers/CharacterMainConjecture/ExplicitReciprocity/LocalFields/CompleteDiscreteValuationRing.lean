import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
noncomputable section
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec.LF
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_pow_near_one {y : ℂ_[p]} (hy : IsIntegral ℚ_[p] y) (h : ‖y‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ‖y ^ m - 1‖ < ε := by
  let V := Subalgebra.toSubmodule (Algebra.adjoin ℚ_[p] {y})
  have : FiniteDimensional ℚ_[p] V := Module.Finite.iff_fg.2 hy.fg_adjoin_singleton
  have := FiniteDimensional.proper ℚ_[p] V
  obtain ⟨a, -, s, hφ, ha⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq
    (x := fun n => ⟨y ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ y) n⟩) fun n => by simp [h]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq ε hε
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (hφ (lt_add_one N))
  have : dist (y ^ s (N + 1)) (y ^ s N) < ε := hN (N + 1) N.le_succ
  rw [dist_eq_norm, hm, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, h, one_pow, one_mul] at this
  exact ⟨_, m.succ_pos, this⟩

theorem norm_eq_of_near {F : Type} [NormedField F] [IsUltrametricDist F] {x y : F} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  rw [norm_sub_rev] at h
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

theorem tendsto_pow_factorial {x : ℂ_[p]} (h : ‖x‖ = 1) : Tendsto (fun n : ℕ => x ^ n !) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x (lt_min hε one_pos)
  rw [dist_eq_norm, lt_min_iff] at hy
  have y1 : ‖(y : ℂ_[p])‖ = 1 := (norm_eq_of_near (hy.2.trans_eq h.symm)).trans h
  obtain ⟨m, m0, hm⟩ := exists_pow_near_one (y := (y : ℂ_[p]))
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y).algebraMap (B := ℂ_[p])) y1 hε
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial m0 hn
  have := norm_pow_sub_le (x := x ^ m) (y := 1) (by simp [h]) (by simp) k
  rw [one_pow, ← pow_mul, ← hk] at this
  rw [dist_eq_norm]
  exact this.trans_lt ((norm_sub_le_max _ _ _).trans_lt (max_lt ((norm_pow_sub_le h.le y1.le m).trans_lt hy.1) hm))

theorem emb_mem_Wf (τ : Emb p K) (a : K) : τ a ∈ CompletedUnramifiedField p K :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨τ, a, rfl⟩))

theorem isClosed_Wf : IsClosed (CompletedUnramifiedField p K : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _

omit hp in
theorem eventually_pow_eq {F : Type} [Monoid F] {t : F} {m : ℕ} (hm : 0 < m) (h : t ^ p ^ m = t) :
    ∀ᶠ n : ℕ in atTop, t ^ p ^ n ! = t := by
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hn
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

theorem exists_zpow_Wf {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (σ : Emb p L)
    (hσ : ∀ (τ : Emb p K) (a : K), ∃ b, σ b = τ a) (U : Unif p L) {x : ℂ_[p]} (hx : x ∈ CompletedUnramifiedField p K) (x0 : x ≠ 0) :
    ∃ j : ℤ, ‖x‖ = ‖U.π‖ ^ j := by
  have := ultra p L
  have π0 := norm_pos_iff.2 U.ne
  let A := Subsemiring.closure {x : ℂ_[p] | (∃ b, ‖b‖ ≤ 1 ∧ σ b = x) ∨ ∃ n > 0, x ^ p ^ n = x}
  have hA {b : L} (h : ‖b‖ ≤ 1) : σ b ∈ A := Subsemiring.subset_closure (.inl ⟨b, h, rfl⟩)
  have h1 (y) (hy : y ∈ A) : ‖y‖ ≤ 1 := by
    refine (Subsemiring.closure_le (t := (padicComplexIntegers₄ p).toSubsemiring)).2 ?_ hy
    rintro _ (⟨b, h, rfl⟩ | ⟨n, n0, h⟩)
    exacts [(norm_emb σ b).trans_le h, norm_le_of_pow_eq (Nat.one_lt_pow n0.ne' hp.out.one_lt) h]
  have h2 (y) (hy : y ∈ A) : ∀ᶠ n : ℕ in atTop, ∃ r ∈ A, y ^ p ^ n ! = y + σ U.π * r := by
    induction hy using Subsemiring.closure_induction with
    | mem y h =>
      obtain ⟨b, h, rfl⟩ | ⟨n, n0, h⟩ := h
      · obtain ⟨t, ⟨ht, hb⟩, -⟩ := existsUnique_digit U h
        filter_upwards [eventually_pow_eq (f_pos U) ht] with n hn
        have := norm_pow_sub_le h (norm_digit U ht) (p ^ n !)
        rw [hn] at this
        refine ⟨σ ((b ^ p ^ (n !) - b) / U.π), hA ?_, by rw [← map_mul, mul_div_cancel₀ _ U.ne]; simp⟩
        rw [norm_div, div_le_one π0]
        exact U.max _ ((norm_sub_le_max _ t _).trans_lt (max_lt (this.trans_lt hb) (by rwa [norm_sub_rev])))
      · exact (eventually_pow_eq n0 h).mono fun n hn => ⟨0, A.zero_mem, by simp [hn]⟩
    | zero => exact .of_forall fun n => ⟨0, A.zero_mem, by simp [hp.out.ne_zero]⟩
    | one => exact .of_forall fun n => ⟨0, A.zero_mem, by simp⟩
    | add x y hx hy ix iy =>
      filter_upwards [ix, iy] with n ⟨r, hr, er⟩ ⟨s, hs, es⟩
      obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x, hx⟩ : A) ⟨y, hy⟩ (n !)
      have hc : (x + y) ^ p ^ n ! = x ^ p ^ n ! + y ^ p ^ n ! + p * x * y * c := congrArg Subtype.val hc
      have e : σ U.π * σ (p / U.π) = p := by rw [← map_mul, mul_div_cancel₀ _ U.ne, map_natCast]
      refine ⟨r + s + σ (p / U.π) * x * y * c, A.add_mem (A.add_mem hr hs)
        (A.mul_mem (A.mul_mem (A.mul_mem (hA ?_) hx) hy) c.2), by rw [hc, er, es, ← e]; ring⟩
      rw [norm_div, div_le_one π0]; exact U.max _ (norm_p_lt p L)
    | mul x y hx hy ix iy =>
      filter_upwards [ix, iy] with n ⟨r, hr, er⟩ ⟨s, hs, es⟩
      exact ⟨x ^ p ^ n ! * s + r * y, A.add_mem (A.mul_mem (A.pow_mem hx _) hs) (A.mul_mem hr hy),
        by rw [mul_pow, er, es]; ring⟩
  have h3 (k : ℕ) : ∀ y ∈ A, ‖U.π‖ ^ k < ‖y‖ → ∃ j : ℕ, ‖y‖ = ‖U.π‖ ^ j := by
    induction k with
    | zero => exact fun y hy h => absurd (h1 y hy) (not_le.2 (by simpa using h))
    | succ k ih =>
      intro y hy h
      obtain e | lt := (h1 y hy).eq_or_lt
      · exact ⟨0, by simpa⟩
      obtain ⟨n, r, hr, e⟩ := (h2 y hy).exists
      have : ‖-(σ U.π * r)‖ = ‖y‖ := norm_eq_of_near (by
        rw [sub_neg_eq_add, ← e, norm_pow]
        exact pow_lt_self_of_lt_one₀ (lt_trans (by positivity) h) lt (Nat.one_lt_pow n.factorial_ne_zero hp.out.one_lt))
      rw [norm_neg, norm_mul, norm_emb] at this
      rw [← this, pow_succ'] at h
      obtain ⟨j, hj⟩ := ih r hr (lt_of_mul_lt_mul_left h π0.le)
      exact ⟨j + 1, by rw [← this, hj, pow_succ']⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ (norm_pos_iff.2 x0)
  have e := norm_eq_of_near ((dist_eq_norm x y).symm.trans_lt hxy)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, σ U.π ^ k * y ∈ A := by
    clear e hxy
    have hπ := hA U.lt.le
    induction hy using Subring.closure_induction with
    | mem y h =>
      obtain ⟨τ, a, rfl⟩ | h := h
      · obtain ⟨b, hb⟩ := hσ τ a
        have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one U.lt).mul_const b).norm
        obtain ⟨k, hk⟩ := (this.eventually_le_const (u := 1) (by simp)).exists
        exact ⟨k, by simpa [hb] using hA hk⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact Subsemiring.subset_closure (.inr h)⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | neg x _ ix => exact ix.imp fun k h => by simpa using A.mul_mem (hA (b := -1) (by simp)) h
    | add x y _ _ ix iy =>
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro ix iy
      exact ⟨k + l, by convert A.add_mem (A.mul_mem (A.pow_mem hπ l) hk) (A.mul_mem (A.pow_mem hπ k) hl) using 1; ring⟩
    | mul x y _ _ ix iy =>
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro ix iy
      exact ⟨k + l, by convert A.mul_mem hk hl using 1; ring⟩
  have e' : ‖σ U.π ^ k * y‖ = ‖U.π‖ ^ k * ‖x‖ := by rw [norm_mul, norm_pow, norm_emb, e]
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (mul_pos (pow_pos π0 k) (norm_pos_iff.2 x0)) U.lt
  obtain ⟨j, hj⟩ := h3 l _ hk (e' ▸ hl)
  exact ⟨j - k, by rw [zpow_sub₀ π0.ne', zpow_natCast, zpow_natCast, ← hj, e']; field_simp⟩

variable (p K) in
theorem exists_unif_Wf : ∃ ϖ : ℂ_[p], ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ (∀ j : ℤ, ϖ ^ j ∈ CompletedUnramifiedField p K) ∧
    ∀ x ∈ CompletedUnramifiedField p K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖ϖ‖ ^ j := by
  let L := IntermediateField.normalClosure ℚ_[p] K ℂ_[p]
  let : NormedAlgebra ℚ_[p] L := ⟨fun c x => norm_smul_le c (x : ℂ_[p])⟩
  obtain ⟨U⟩ := nonempty_unif p L
  obtain ⟨σ⟩ := nonempty_emb p K
  let W : Subalgebra ℚ_[p] ℂ_[p] := ⟨(CompletedUnramifiedField p K).toSubsemiring, fun r => σ.commutes r ▸ emb_mem_Wf σ _⟩
  have hL : L.toSubalgebra ≤ W := by
    simp only [L]
    rw [normalClosure_def, IntermediateField.iSup_eq_adjoin, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
    · refine Algebra.adjoin_le (Set.iUnion_subset ?_)
      rintro τ _ ⟨a, rfl⟩; exact emb_mem_Wf τ a
    · rintro _ ⟨_, ⟨τ, rfl⟩, a, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic a).algHom τ
  exact ⟨U.π, by simpa using U.ne, U.lt, fun j => hL (zpow_mem U.π.2 j : _ ∈ L), fun x hx x0 =>
    exists_zpow_Wf L.val (fun τ a => ⟨⟨τ a, τ.fieldRange_le_normalClosure ⟨a, rfl⟩⟩, rfl⟩) U hx x0⟩

theorem inv_mem_Wf {x : ℂ_[p]} (h : x ∈ CompletedUnramifiedField p K) : x⁻¹ ∈ CompletedUnramifiedField p K := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  obtain ⟨ϖ, h0, -, hm, hv⟩ := exists_unif_Wf p K
  obtain ⟨j, hj⟩ := hv x h x0
  have u0 : x * ϖ ^ (-j) ≠ 0 := mul_ne_zero x0 (zpow_ne_zero _ h0)
  have := (tendsto_pow_factorial (x := x * ϖ ^ (-j)) (by simp [← hj, x0])).mul_const x⁻¹
  rw [one_mul] at this
  refine isClosed_Wf.mem_of_tendsto this (.of_forall fun n => ?_)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n.factorial_ne_zero
  rw [hk, pow_succ, mul_assoc, mul_right_comm x, mul_inv_cancel₀ x0, one_mul]
  exact mul_mem (pow_mem (mul_mem h (hm _)) _) (hm _)

theorem isInts_completeDVR : IsRingOfIntegersOfClosed (CompletedUnramifiedIntegers p K) :=
  ⟨isClosed_Wf.inter (IsRingOfIntegersOfClosed.closed (R := padicComplexIntegers₄ p)), inf_le_right, fun a ha b hb h =>
    ⟨div_eq_mul_inv a b ▸ (CompletedUnramifiedField p K).mul_mem ha.1 (inv_mem_Wf hb.1), IsRingOfIntegersOfClosed.div (R := padicComplexIntegers₄ p) a ha.2 b hb.2 h⟩⟩

variable {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R]

theorem dvd_iff {a b : R} : a ∣ b ↔ ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
  refine ⟨?_, fun h => ⟨⟨_, IsRingOfIntegersOfClosed.div _ b.2 _ a.2 h⟩, Subtype.ext (mul_div_cancel_of_imp' fun h0 => ?_).symm⟩⟩
  · rintro ⟨c, rfl⟩
    exact (norm_mul_le (a : ℂ_[p]) c).trans (mul_le_of_le_one_right (norm_nonneg _) (IsRingOfIntegersOfClosed.le c.2))
  · rwa [h0, norm_zero, norm_le_zero_iff] at h

theorem isUnit_iff {a : R} : IsUnit a ↔ ‖(a : ℂ_[p])‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, Subring.coe_one, norm_one]
  exact ⟨le_antisymm (IsRingOfIntegersOfClosed.le a.2), Eq.ge⟩

theorem isDiscreteValuationRing_Wi : IsDiscreteValuationRing (CompletedUnramifiedIntegers p K) := by
  have := isInts_completeDVR (p := p) (K := K)
  obtain ⟨ϖ, h0, lt, hm, hv⟩ := exists_unif_Wf p K
  have π0 := norm_pos_iff.2 h0
  have hv' (x : CompletedUnramifiedIntegers p K) (x0 : (x : ℂ_[p]) ≠ 0) : ∃ j : ℕ, ‖(x : ℂ_[p])‖ = ‖ϖ‖ ^ j := by
    obtain ⟨j, hj⟩ := hv x x.2.1 x0
    lift j to ℕ using (zpow_le_one_iff_right_of_lt_one₀ π0 lt).1 (hj ▸ x.2.2)
    exact ⟨j, by simpa using hj⟩
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨⟨ϖ, by simpa using hm 1, lt.le⟩,
    ⟨fun h => lt.ne (isUnit_iff.1 h), fun a b h => ?_⟩, fun {x} x0 => ?_⟩
  · have h : ϖ = a * b := congrArg Subtype.val h
    obtain ⟨i, hi⟩ := hv' a (left_ne_zero_of_mul (h ▸ h0))
    obtain ⟨j, hj⟩ := hv' b (right_ne_zero_of_mul (h ▸ h0))
    have : i + j = 1 := (pow_right_inj₀ π0 lt.ne).1 (by rw [pow_add, ← hi, ← hj, ← norm_mul, ← h, pow_one])
    obtain rfl | rfl : i = 0 ∨ j = 0 := by omega
    exacts [.inl (isUnit_iff.2 hi), .inr (isUnit_iff.2 hj)]
  · obtain ⟨j, hj⟩ := hv' x (by simpa)
    rw [← norm_pow] at hj
    exact ⟨j, associated_of_dvd_dvd (dvd_iff.2 hj.le) (dvd_iff.2 hj.ge)⟩

theorem isAdicComplete {a : R} (h : ‖(a : ℂ_[p])‖ < 1) : IsAdicComplete (Ideal.span {a}) R := by
  have key (n : ℕ) (x y : R) : x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule R R)] ↔ dist x y ≤ ‖(a : ℂ_[p])‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff,
      dist_eq_norm, ← norm_pow]
    rfl
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h
  have : CompleteSpace R := (IsRingOfIntegersOfClosed.closed (R := R)).completeSpace_coe
  refine { haus' := fun x hx => dist_le_zero.1 (ge_of_tendsto' t fun n => (key n _ _).1 (hx n)), prec' := fun f hf => ?_ }
  simp only [key] at hf ⊢
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ (fun _ _ => hf) t)
  exact ⟨l, fun n => le_of_tendsto (tendsto_const_nhds.dist hl) ((eventually_ge_atTop n).mono fun _ => hf)⟩

end ArtinSoluble.C.Rec.LF

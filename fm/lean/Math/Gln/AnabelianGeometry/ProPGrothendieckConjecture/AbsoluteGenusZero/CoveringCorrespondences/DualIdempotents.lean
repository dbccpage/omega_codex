import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial Matrix

section
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_mul_proj_add_eq_det (W : Submodule K (ι → K)) (Q s : Matrix ι ι K) (hQ : LinearMap.IsProj W Q.toLin')
    (g : End K W) (hg : ∀ v, (g v).1 = s.mulVec v) : (s * Q + (1 - Q)).det = g.det := by
  have key : ∀ v, (s * Q + (1 - Q)).toLin' v = (g ⟨_, hQ.map_mem v⟩).1 + (v - Q.toLin' v) := by
    intro v
    rw [hg]
    simp
  have he : W ≤ W.comap (s * Q + (1 - Q)).toLin' := by
    intro v hv
    rw [Submodule.mem_comap, key]
    exact W.add_mem (g _).2 (W.sub_mem hv (hQ.map_mem v))
  rw [← LinearMap.det_toLin', LinearMap.det_eq_det_mul_det W _ he]
  have h1 : (s * Q + (1 - Q)).toLin'.restrict he = g := by
    ext1 v
    apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, key, hg, hg]
    simp only [hQ.map_id v v.2, sub_self, add_zero]
  have h2 : W.mapQ W _ he = LinearMap.id := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, key]
    have : ∀ a b : ι → K, a + (v - b) - v = a - b := fun a b => by abel
    rw [this]
    exact W.sub_mem (g _).2 (hQ.map_mem v)
  rw [h1, h2, LinearMap.det_id, mul_one]

theorem trace_eq_finrank_of_isProj (W : Submodule K (ι → K)) (Q : Matrix ι ι K) (hQ : LinearMap.IsProj W Q.toLin') :
    Q.trace = (finrank K W : K) := by
  rw [← hQ.trace, Matrix.trace_toLin'_eq]

theorem det_smul_idempotent_add_one_sub [CharZero K] (P : Matrix ι ι K) (hP : P * P = P) (c : K) (n : ℕ) (hn : P.trace = n) :
    (c • P + (1 - P)).det = c ^ n := by
  have hQ : LinearMap.IsProj P.toLin'.range P.toLin' :=
    ⟨fun v => ⟨v, rfl⟩, by
      rintro _ ⟨v, rfl⟩
      simp [Matrix.mulVec_mulVec, hP]⟩
  have h1 := det_mul_proj_add_eq_det _ P (c • 1) hQ (c • LinearMap.id) (fun v => by simp [Matrix.smul_mulVec])
  have h2 := trace_eq_finrank_of_isProj _ P hQ
  rw [hn, Nat.cast_inj] at h2
  rw [smul_mul_assoc, one_mul] at h1
  rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, h2]

theorem det_dual_idempotents [CharZero K] (J S P R : Matrix ι ι K) (c : K) (n : ℕ) (hJ : J.det ≠ 0)
    (hS : Sᵀ * J * S = c • J) (hPR : Pᵀ * J = J * R) (hR : R * R = R) (h0 : P * R = 0)
    (cP : S * P = P * S) (cR : S * R = R * S) (ht : (P + R).trace = (2 * n : ℕ)) :
    (S * (P + R) + (1 - (P + R))).det = c ^ n := by
  have hu : IsUnit J.det := hJ.isUnit
  have t1 : P.trace = R.trace := by
    have : Pᵀ = J * R * J⁻¹ := by rw [← hPR, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
    rw [← Matrix.trace_transpose P, this, Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  have t2 : R.trace = n := by
    rw [Matrix.trace_add, t1] at ht
    push_cast at ht
    linear_combination ht / 2
  have e1 : (S * P + (1 - P))ᵀ * J * (S * R + (1 - R)) = J * (c • R + (1 - R)) := by
    have a1 : (S * P + (1 - P))ᵀ * J = Sᵀ * J * R + J * (1 - R) := by
      rw [cP, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, add_mul, sub_mul,
        mul_assoc, hPR, one_mul, mul_sub, mul_one, mul_assoc]
    have a2 : R * (S * R + (1 - R)) = S * R := by
      rw [mul_add, mul_sub, hR, mul_one, sub_self, add_zero, ← mul_assoc, ← cR, mul_assoc, hR]
    have a3 : (1 - R) * (S * R + (1 - R)) = 1 - R := by
      rw [sub_mul, a2, one_mul]; abel
    rw [a1, add_mul, mul_assoc _ R, a2, mul_assoc J, a3, ← mul_assoc, hS, mul_add, smul_mul_assoc, mul_smul_comm]
  have e2 : (S * P + (1 - P)) * (S * R + (1 - R)) = S * (P + R) + (1 - (P + R)) := by
    have a2 : P * (S * R + (1 - R)) = P := by
      rw [mul_add, mul_sub, h0, mul_one, sub_zero, ← mul_assoc, ← cP, mul_assoc, h0, mul_zero, zero_add]
    rw [add_mul, mul_assoc, sub_mul, a2, one_mul, mul_add]; abel
  have := congrArg Matrix.det e1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_smul_idempotent_add_one_sub R hR c n t2] at this
  rw [← e2, Matrix.det_mul]
  apply mul_left_cancel₀ hJ
  linear_combination this

theorem aeval_eq_of_eval_eq_on_rootsOfUnity [CharZero K] [IsAlgClosed K] {p : ℕ} (hp : p ≠ 0) (Z : Matrix ι ι K) (hZ : Z ^ p = 1) (f h : K[X])
    (H : ∀ x : K, x ^ p = 1 → f.eval x = h.eval x) : aeval Z f = aeval Z h := by
  classical
  rw [← sub_eq_zero, ← map_sub]
  by_cases h0 : f - h = 0
  · rw [h0, map_zero]
  have hs : (X ^ p - 1 : K[X]).Separable := X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hp)
  have : (X ^ p - 1 : K[X]) ∣ f - h := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hs.ne_zero h0, Multiset.le_iff_subset (nodup_roots hs)]
    intro x hx
    rw [mem_roots hs.ne_zero] at hx
    rw [mem_roots h0]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hx ⊢
    exact H x hx
  obtain ⟨k, hk⟩ := this
  simp [hk, hZ]

theorem transpose_aeval_mul_eq_mul_aeval (J Z Y : Matrix ι ι K) (h : Zᵀ * J = J * Y) (f : K[X]) : (aeval Z f)ᵀ * J = J * aeval Y f := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add f g hf hg => simp [add_mul, mul_add, hf, hg]
  | monomial n a ih =>
    have : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    have h2 : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    conv_lhs => rw [this, map_mul, aeval_X, Matrix.transpose_mul, mul_assoc, h, ← mul_assoc, ih]
    rw [h2, map_mul _ _ X, aeval_X, mul_assoc]

theorem mul_aeval_comm_of_commute (S Z : Matrix ι ι K) (h : Commute S Z) (f : K[X]) : S * aeval Z f = aeval Z f * S := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add f g hf hg => simp [add_mul, mul_add, hf, hg]
  | monomial n a _ => simp [Algebra.algebraMap_eq_smul_one, (h.pow_right (n + 1)).eq]

theorem det_mul_aeval_add_one_sub_eq_pow [CharZero K] [IsAlgClosed K] {p : ℕ} (hp : Odd p) (J Z S : Matrix ι ι K) (c : K) (n : ℕ) (hJ : J.det ≠ 0)
    (hZ : Z ^ p = 1) (hz : Zᵀ * J * Z = J) (hS : Sᵀ * J * S = c • J) (hc : Commute S Z) (q : K[X])
    (q1 : q.eval 1 = 0) (q2 : ∀ x : K, x ^ p = 1 → x ≠ 1 → q.eval x = 1) (ht : (aeval Z q).trace = (2 * n : ℕ)) :
    (S * aeval Z q + (1 - aeval Z q)).det = c ^ n := by
  classical
  obtain ⟨k, rfl⟩ := hp
  let _ : LinearOrder K := IsWellOrder.linearOrder WellOrderingRel
  let φ : K → K := fun x => if x < x⁻¹ then 1 else 0
  let T : Finset K := nthRootsFinset (2 * k + 1) (1 : K)
  obtain ⟨f, hf⟩ : ∃ f : K[X], ∀ x : K, x ^ (2 * k + 1) = 1 → f.eval x = φ x :=
    ⟨Lagrange.interpolate T id φ, fun x hx =>
      Lagrange.eval_interpolate_at_node φ (v := id) (Set.injOn_id _) ((mem_nthRootsFinset (by omega) 1).mpr hx)⟩
  have hg : ∀ x : K, x ^ (2 * k + 1) = 1 → (f.comp (X ^ (2 * k))).eval x = φ x⁻¹ := by
    intro x hx
    have : x ^ (2 * k) = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hx])
    rw [eval_comp, eval_pow, eval_X, this, hf _ (by rw [inv_pow, hx, inv_one])]
  have hsum : aeval Z q = aeval Z f + aeval Z (f.comp (X ^ (2 * k))) := by
    rw [← map_add]
    refine aeval_eq_of_eval_eq_on_rootsOfUnity (by omega) Z hZ _ _ fun x hx => ?_
    rw [eval_add, hf x hx, hg x hx]
    by_cases h1 : x = 1
    · simp [h1, q1, φ]
    rw [q2 x hx h1]
    have hne : x ≠ x⁻¹ := by
      intro e
      have x0 : x ≠ 0 := by rintro rfl; simp at hx
      have : x ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [e]; exact mul_inv_cancel₀ x0
      rw [pow_succ, pow_mul, this, one_pow, one_mul] at hx
      exact h1 hx
    rcases lt_or_gt_of_ne hne with h | h
    · simp [φ, h, h.not_gt]
    · simp [φ, h, h.not_gt]
  rw [hsum] at ht ⊢
  refine det_dual_idempotents J S _ _ c n hJ hS ?_ ?_ ?_ (mul_aeval_comm_of_commute _ _ hc _) (mul_aeval_comm_of_commute _ _ hc _) ht
  · rw [aeval_comp, map_pow, aeval_X]
    apply transpose_aeval_mul_eq_mul_aeval
    conv_rhs => rw [← hz, mul_assoc, ← pow_succ', hZ, mul_one]
  · rw [← map_mul]
    refine aeval_eq_of_eval_eq_on_rootsOfUnity (by omega) Z hZ _ _ fun x hx => ?_
    rw [eval_mul, hg x hx]
    simp only [φ]; split_ifs <;> simp
  · rw [← map_mul, ← map_zero (aeval Z : K[X] →ₐ[K] _)]
    refine aeval_eq_of_eval_eq_on_rootsOfUnity (by omega) Z hZ _ _ fun x hx => ?_
    rw [eval_mul, hg x hx, hf x hx]
    by_cases h : x < x⁻¹
    · simp [φ, h.not_gt]
    · simp [φ, h]
end

theorem s6_holds : S6 := by
  intro p w _ J z s c g n hp hJ hz hzJ hs hc hg hn
  have pp : p.Prime := Fact.out
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr pp.ne_zero
  let q : ℚ_[p][X] := 1 - C (p : ℚ_[p])⁻¹ * ∑ i ∈ Finset.range p, X ^ i
  have q1 : q.eval 1 = 0 := by simp [q, eval_finsetSum, p0]
  have q2 : q * (X - 1) = (X - 1) - C (p : ℚ_[p])⁻¹ * (X ^ p - 1) := by
    rw [← geom_sum_mul]; simp only [q]; ring
  clear_value q
  obtain ⟨k, hk⟩ : (X - C 1) ∣ q := dvd_iff_isRoot.mpr q1
  have hQ : LinearMap.IsProj (z - 1).toLin'.range (aeval z q).toLin' := by
    constructor
    · intro v
      exact ⟨(aeval z k).mulVec v, by
        rw [toLin'_apply, toLin'_apply, mulVec_mulVec, hk]; simp⟩
    · rintro _ ⟨v, rfl⟩
      have := congrArg (aeval z) q2
      simp only [map_mul, map_sub, aeval_X, map_one, map_pow, hz, sub_self, mul_zero, sub_zero] at this
      simp only [toLin'_apply, mulVec_mulVec, this]
  let φ := algebraMap ℚ_[p] ℂ_[p]
  let ψ : Matrix (Fin w) (Fin w) ℚ_[p] →+* Matrix (Fin w) (Fin w) ℂ_[p] := φ.mapMatrix
  have hq : ψ (aeval z q) = aeval (ψ z) (q.map φ) := by
    apply map_aeval_eq_aeval_map
    ext a i j
    simp [ψ, Matrix.algebraMap_matrix_apply, apply_ite φ]
  rw [← det_mul_proj_add_eq_det _ _ s hQ g hg, RingHom.map_det]
  change (ψ _).det = _
  rw [map_add, map_mul, map_sub, map_one, hq]
  refine det_mul_aeval_add_one_sub_eq_pow (pp.odd_of_ne_two hp) J (ψ z) (ψ s) c n hJ (by rw [← map_pow, hz, map_one]) hzJ hs (hc.map ψ) _ ?_ ?_ ?_
  · rw [eval_one_map, q1, map_zero]
  · intro x hx h1
    have := congrArg (fun r => (Polynomial.map φ r).eval x) q2
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, Polynomial.map_pow, eval_mul, eval_sub,
      eval_X, eval_one, eval_pow, hx, sub_self, mul_zero, sub_zero] at this
    exact mul_right_cancel₀ (sub_ne_zero.mpr h1) (this.trans (one_mul _).symm)
  · rw [← hq]
    have := congrArg φ (trace_eq_finrank_of_isProj _ _ hQ)
    rw [hn, map_natCast, AddMonoidHom.map_trace] at this
    exact this

end ProPGrothendieck.AbsoluteGenusZero.N

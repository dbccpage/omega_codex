import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.PositiveSemidefiniteForms
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace P
theorem real {M J : Type} [AddCommGroup M] [Fintype J] {Q : M →+ M →+ ℝ} (h : IsSymmPosSemidef Q) (v : J → M) (t : J → ℝ) : 0 ≤ ∑ i, ∑ j, t i * t j * Q (v i) (v j) :=
  (DenseRange.piMap fun _ : J => Rat.denseRange_cast (𝕜 := ℝ)).induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
    obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z hz using hN
    have e : ∀ i, (z i : ℝ) = N.1 * q i := fun i => by have := hz i; rw [eq_intCast, zsmul_eq_mul] at this; exact_mod_cast this
    have k := h.2 (∑ i, z i • v i)
    have p : (0 : ℝ) < N.1 ^ 2 := by have := nonZeroDivisors.coe_ne_zero N; positivity
    refine nonneg_of_mul_nonneg_right (k.trans_eq ?_) p
    rw [map_sum Q, AddMonoidHom.finsetSum_apply]
    simp only [map_sum, map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, e, Finset.mul_sum, Pi.map_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem bessel {M J : Type} [AddCommGroup M] [Fintype J] {Q : M →+ M →+ ℝ} (h : IsSymmPosSemidef Q) {v : J → M} {u : M} {e τ : ℝ} {q : J → ℝ} (k : ∀ i j, |Q (v i) (v j) - if i = j then 1 else 0| ≤ e) (l : Fintype.card J * e ≤ 1)
    (m : Q u u ≤ 1) (p : 0 < τ) (s : ∑ i, q i ^ 2 ≤ τ ^ 2) : -(2 * τ) ≤ ∑ i, q i * Q (v i) u := by
  have a := real h (fun o : Option J => o.elim u v) fun o => o.elim τ q
  have b : ∑ i, ∑ j, q i * q j * Q (v i) (v j) ≤ ∑ i, ∑ j, ((if i = j then q i ^ 2 else 0) + (q i ^ 2 + q j ^ 2) * (e / 2)) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    have := abs_le.1 (k i j)
    split_ifs at this ⊢ with c
    · subst c; nlinarith [sq_nonneg (q i)]
    · nlinarith [sq_nonneg (q i + q j), sq_nonneg (q i - q j)]
  have c : 0 ≤ ∑ i, q i ^ 2 := by positivity
  simp only [Fintype.sum_option, Option.elim, Finset.sum_add_distrib, h.1 u (v _), mul_comm (q _) τ, mul_assoc τ, ← Finset.mul_sum] at a
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at b
  refine le_of_mul_le_mul_left ?_ p
  nlinarith [mul_le_mul_of_nonneg_left l c, mul_le_mul_of_nonneg_left m (mul_self_nonneg τ)]
variable {I : Type} [Fintype I] {M : ℕ}
def cs (x : I → Fin M) : I → Fin (M + 1) := fun i => (x i).castSucc
def up (x : I → Fin M) (i : I) : I → Fin (M + 1) := Function.update (cs x) i (x i).succ
theorem up_val (x : I → Fin M) (i j : I) : (up x i j : ℕ) = x j + if j = i then 1 else 0 := by by_cases e : j = i <;> simp [up, cs, e]
theorem near (I : Type) [Fintype I] {θ : ℝ} (p : 0 < θ) : ∃ (M : ℕ) (γ : I → Fin (M + 1)) (c : (I → Fin M) → ℝ) (q : (I → Fin (M + 1)) → ℝ), ∑ y, q y ^ 2 ≤ θ ∧
    ∀ φ : (I → Fin (M + 1)) → ℝ, φ γ = ∑ y, q y * φ y + ∑ x, c x * (φ (cs x) + ∑ i, φ (up x i)) := by
  obtain ⟨M, hM⟩ := (((tendsto_natCast_div_add_atTop (1 : ℝ)).pow (Fintype.card I)).eventually_const_lt (show 1 - θ < _ by simpa)).exists
  let v : (I → Fin M) → EuclideanSpace ℝ (I → Fin (M + 1)) := fun x => .single (cs x) 1 + ∑ i, .single (up x i) 1
  have li : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun c h x => by
    induction hk : ∑ i, (x i : ℕ) using Nat.strong_induction_on generalizing x with | _ d ih =>
    have := congrArg (· (cs x)) h
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_add, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, PiLp.single_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at this
    rw [Finset.sum_eq_single x (fun y _ e => by rw [if_neg fun k : cs x = cs y => e (funext fun i => Fin.castSucc_injective _ (congrFun k i).symm), mul_zero]) (by simp),
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => ?_] at this
    · simpa using this
    · split_ifs with e
      · rw [ih _ ?_ y rfl, zero_mul]
        have := congrArg (fun z => ∑ j, (z j : ℕ)) e
        simp [cs, up_val, Finset.sum_add_distrib] at this; omega
      · exact mul_zero _
  let W := Submodule.span ℝ (Set.range v)
  let b := stdOrthonormalBasis ℝ Wᗮ
  have d := W.finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card li, finrank_euclideanSpace] at d
  obtain ⟨γ, -, hγ⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun γ => ‖Wᗮ.orthogonalProjection (.single γ 1)‖ ^ 2) (g := fun _ => θ) Finset.univ_nonempty (by
    simp only [← b.sum_sq_norm_inner_right, Submodule.inner_orthogonalProjection_eq_of_mem_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [Finset.sum_comm]
    simp only [← EuclideanSpace.norm_sq_eq, Submodule.coe_norm (b _) ▸ b.orthonormal.1 _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun] at d ⊢
    rw [div_pow, lt_div_iff₀ (by positivity)] at hM
    have := congrArg (Nat.cast (R := ℝ)) d
    push_cast at this ⊢; linarith)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (W.orthogonal_orthogonal.le (Wᗮ.sub_starProjection_mem_orthogonal (.single γ 1)))
  refine ⟨M, γ, c, Wᗮ.starProjection (.single γ 1), by rwa [← EuclideanSpace.real_norm_sq_eq], fun φ => ?_⟩
  have := congrArg (inner ℝ (WithLp.toLp 2 φ)) hc
  simp only [v, inner_sum, inner_smul_right, inner_add_right, inner_sub_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at this
  rw [this, PiLp.inner_apply]; simp
end P
end UnramifiedPlaces.BasedRingRigidity

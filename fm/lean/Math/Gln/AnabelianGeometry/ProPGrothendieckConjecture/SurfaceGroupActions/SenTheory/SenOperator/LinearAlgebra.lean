import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.SpanBasis

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {Θ θ : Matrix (Fin n) (Fin n) K}
omit [CharZero K] in
private theorem mul_pow_eq_of_commutator_eq (h : Θ * θ = θ * Θ + θ) (m : ℕ) : Θ * θ ^ m = θ ^ m * Θ + (m : K) • θ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h, Nat.cast_succ, add_smul, one_smul, smul_mul_assoc, mul_add, mul_assoc]
    abel
private theorem pow_eq_zero_of_commutator_eq (h : Θ * θ = θ * Θ + θ) : θ ^ n = 0 := by
  have nil : IsNilpotent θ := by
    by_contra hn
    let f : Module.End K (Matrix (Fin n) (Fin n) K) := LinearMap.mulLeft K Θ - LinearMap.mulRight K Θ
    refine Set.infinite_range_of_injective (Nat.cast_injective (R := K)) (f.finite_hasEigenvalue.subset ?_)
    rintro _ ⟨m, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := θ ^ m) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => hn ⟨m, e⟩⟩
    simp [f, mul_pow_eq_of_commutator_eq h]
  have e := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil).eq_zero
  have c := Matrix.aeval_self_charpoly θ
  rw [sub_eq_zero.1 e] at c
  simpa using c
private theorem exists_conj_add_of_commutator_eq (h : Θ * θ = θ * Θ + θ) : ∃ u : GL (Fin n) K, (Θ + θ) * u = u * Θ ∧ ∀ a, Commute a θ → Commute a u := by
  have h' : Θ * (-θ) = (-θ) * Θ + (-θ) := by rw [mul_neg, h, neg_mul]; abel
  set η := -θ with hη
  let S : ℕ → Matrix (Fin n) (Fin n) K := fun N => ∑ i ∈ Finset.range N, ((i.factorial : K)⁻¹) • η ^ i
  have z := pow_eq_zero_of_commutator_eq h'
  have hS : ∀ N, Θ * S (N + 1) = S (N + 1) * Θ + η * S N := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      have a : S (N + 1 + 1) = S (N + 1) + (((N + 1).factorial : K)⁻¹) • η ^ (N + 1) := Finset.sum_range_succ _ _
      have b : S (N + 1) = S N + ((N.factorial : K)⁻¹) • η ^ N := Finset.sum_range_succ _ _
      have c : (((N + 1).factorial : K)⁻¹) * ((N + 1 : ℕ) : K) = (N.factorial : K)⁻¹ := by
        have : ((N + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 N.succ_ne_zero
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
      rw [a, mul_add, ih, mul_smul_comm, mul_pow_eq_of_commutator_eq h', smul_add, smul_smul, c, add_mul, smul_mul_assoc]
      conv_rhs => rw [show η * S (N + 1) = η * S N + ((N.factorial : K)⁻¹) • η ^ (N + 1) by rw [b, mul_add, mul_smul_comm, pow_succ']]
      abel
  have e : S (n + 1) = S n := by
    have b : S (n + 1) = S n + ((n.factorial : K)⁻¹) • η ^ n := Finset.sum_range_succ _ _
    rw [b, z, smul_zero, add_zero]
  have un : IsUnit (S (n + 1)) := by
    have b : S (n + 1) = _ := Finset.sum_range_succ' _ _
    rw [b]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    refine IsNilpotent.isUnit_add_one (Commute.isNilpotent_sum (fun i _ => IsNilpotent.smul (IsNilpotent.pow_succ _ ⟨n, z⟩) _) fun i j _ _ => ?_)
    exact ((Commute.pow_pow_self η _ _).smul_left _).smul_right _
  refine ⟨un.unit, ?_, fun a ha => ?_⟩
  · rw [IsUnit.unit_spec, add_mul, hS, ← e, hη, neg_mul]; abel
  · rw [IsUnit.unit_spec]
    exact Commute.sum_right _ _ _ fun i _ => (ha.neg_right.pow_right i).smul_right _
end
private theorem isCoprime_X_sub_C_intCast {a b : ℤ} (h : a ≠ b) : IsCoprime (X - C (a : ℚ)) (X - C (b : ℚ)) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e => h (Int.cast_injective e)).isUnit
private theorem exists_prod_pow_dvd_comp_X_add_one_sub (W : Finset ℤ) (N : ℕ) : ∃ f : ℚ[X], (∏ k ∈ W, (X - C (k : ℚ))) ^ N ∣ f.comp (X + 1) - f ∧
    ∃ h, f = (∏ k ∈ W, (X - C (k : ℚ))) * h ∧ IsCoprime h (∏ k ∈ W, (X - C (k : ℚ))) := by
  classical
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal (ι := ↥(W ∪ W.image (· + 1))) (I := fun k => Ideal.span {(X - C ((k : ℤ) : ℚ)) ^ (N + 2)})
    (fun a b e => (Ideal.isCoprime_span_singleton_iff _ _).2 (isCoprime_X_sub_C_intCast fun h => e (Subtype.ext h)).pow) fun k => X - C ((k : ℤ) : ℚ)
  have d0 : ∀ k ∈ W, (X - C (k : ℚ)) ^ (N + 2) ∣ f - (X - C (k : ℚ)) := fun k hk => Ideal.mem_span_singleton.1 (hf ⟨k, Finset.mem_union_left _ hk⟩)
  have d1 : ∀ k ∈ W, (X - C (k : ℚ)) ^ (N + 2) ∣ f.comp (X + 1) - (X - C (k : ℚ)) := fun k hk => by
    have := map_dvd (compRingHom (X + 1 : ℚ[X])) (Ideal.mem_span_singleton.1 (hf ⟨k + 1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)⟩))
    have e : (X - C ((k + 1 : ℤ) : ℚ) : ℚ[X]).comp (X + 1) = X - C (k : ℚ) := by
      rw [sub_comp, X_comp, C_comp, Int.cast_add, Int.cast_one, C_add, C_1]; ring
    rwa [map_pow, map_sub _ f, coe_compRingHom_apply, coe_compRingHom_apply, e] at this
  refine ⟨f, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ e => (isCoprime_X_sub_C_intCast e).pow) fun k hk => (pow_dvd_pow _ (Nat.le_add_right N 2)).trans ?_
    simpa using (d1 k hk).sub (d0 k hk)
  · obtain ⟨h, e⟩ : (∏ k ∈ W, (X - C (k : ℚ))) ∣ f := Finset.prod_dvd_of_coprime (fun a _ b _ e => isCoprime_X_sub_C_intCast e) fun k hk => by
      simpa using ((dvd_pow_self _ (by omega)).trans (d0 k hk)).add (dvd_refl _)
    refine ⟨h, e, IsCoprime.prod_right fun k hk => ((irreducible_X_sub_C (k : ℚ)).coprime_iff_not_dvd.2 fun c => ?_).symm⟩
    have a : (X - C (k : ℚ)) ^ 2 ∣ f := by rw [e, sq]; exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hk) c
    have b := a.sub ((pow_dvd_pow _ (Nat.le_add_left 2 N)).trans (d0 k hk))
    rw [sub_sub_cancel] at b
    have := natDegree_le_of_dvd b (X_sub_C_ne_zero _)
    rw [natDegree_pow, natDegree_X_sub_C] at this
    omega
theorem la_holds₂ : LA := by
  classical
  intro K _ _ n
  have sm : ∀ (Θ θ : Matrix (Fin n) (Fin n) K) (β : K), Θ * θ = θ * Θ + θ → Θ * (β • θ) = (β • θ) * Θ + β • θ := fun Θ θ β h => by
    rw [mul_smul_comm, h, smul_add, smul_mul_assoc]
  refine ⟨fun Θ θ β h => ⟨pow_eq_zero_of_commutator_eq h, ?_⟩, fun w => ?_⟩
  · obtain ⟨u, hu, -⟩ := exists_conj_add_of_commutator_eq (sm Θ θ β h)
    exact charpoly_eq_of_mul_GL_eq u hu
  obtain ⟨f, d, h, e, c⟩ := exists_prod_pow_dvd_comp_X_add_one_sub (Finset.univ.image w) n
  set R := ∏ k ∈ Finset.univ.image w, (X - C (k : ℚ)) with hR
  have Rm : R.map (algebraMap ℚ K) = ∏ k ∈ Finset.univ.image w, (X - (k : K[X])) := by simp [hR, Polynomial.map_prod]
  refine ⟨f, fun Θ hΘ => ?_⟩
  have z : aeval Θ (R ^ n) = 0 := by
    have : Θ.charpoly ∣ (R ^ n).map (algebraMap ℚ K) := by
      rw [Polynomial.map_pow, Rm, hΘ]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun _ => ∏ k ∈ Finset.univ.image w, (X - (k : K[X]))) fun i _ => ?_).trans (by simp)
      exact Finset.dvd_prod_of_mem (fun k : ℤ => X - (k : K[X])) (Finset.mem_image_of_mem w (Finset.mem_univ i))
    rw [← aeval_map_algebraMap K]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero this (Matrix.aeval_self_charpoly Θ)
  constructor
  · rw [ld_holds₂ K n w Θ, ← Rm, aeval_map_algebraMap]
    refine ⟨fun f0 => ⟨hΘ, ?_⟩, fun r => by rw [e, map_mul, r.2, zero_mul]⟩
    obtain ⟨a, b, ab⟩ := c.pow_right (n := n)
    have : R = a * f + R * b * R ^ n := by rw [e]; linear_combination (-R) * ab
    rw [this, map_add, map_mul, map_mul, f0, z, mul_zero, mul_zero, add_zero]
  · intro θ β hθ
    obtain ⟨u, hu, cu⟩ := exists_conj_add_of_commutator_eq (sm Θ θ β hθ)
    have s : aeval (Θ + 1) f = aeval Θ f := by
      obtain ⟨g, hg⟩ := d
      have := congrArg (aeval Θ) hg
      rw [map_mul, z, zero_mul, map_sub, aeval_comp, sub_eq_zero] at this
      simpa using this
    have cm : Commute (aeval Θ f) θ := by
      have := aeval_mul_eq_mul_aeval_of_semiconj (show Θ * θ = θ * (Θ + 1) by rw [hθ, mul_add, mul_one]) f
      rwa [s] at this
    have := aeval_mul_eq_mul_aeval_of_semiconj hu f
    rw [← (cu _ (cm.smul_right β)).eq] at this
    exact (Units.mul_left_inj u).1 this
end ProPGrothendieck.SenTheoryCharts

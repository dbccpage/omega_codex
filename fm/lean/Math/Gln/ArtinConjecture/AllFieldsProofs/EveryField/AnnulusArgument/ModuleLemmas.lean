import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing Polynomial

section Adj
variable {R M : Type} [CommRing R] [Ring M] [Algebra R M]

theorem mem_smul_adjoin_iff (I : Ideal R) (A x : M) :
    x ∈ I • (Algebra.adjoin R {A}).toSubmodule ↔ ∃ Q : R[X], (∀ i, Q.coeff i ∈ I) ∧ x = aeval A Q := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr m hm => ?_) (fun a b ha hb => ?_)
    · rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hm
      obtain ⟨P, rfl⟩ := hm
      refine ⟨C r * P, fun i => ?_, ?_⟩
      · rw [coeff_C_mul]; exact I.mul_mem_right _ hr
      · rw [map_mul, aeval_C, Algebra.smul_def]; rfl
    · obtain ⟨Q, hQ, rfl⟩ := ha
      obtain ⟨Q', hQ', rfl⟩ := hb
      exact ⟨Q + Q', fun i => by rw [coeff_add]; exact I.add_mem (hQ i) (hQ' i), (map_add _ _ _).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    rw [aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hQ i) ?_
    exact (Subalgebra.mem_toSubmodule _).2 (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton A)) i)

theorem aeval_mem_adjoin' (A : M) (Q : R[X]) : aeval A Q ∈ Algebra.adjoin R {A} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨Q, rfl⟩

end Adj

section Mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem exists_chart [Nontrivial R] (I : Ideal R) (A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) (Q : R[X]) (hQ : ∀ i, Q.coeff i ∈ I) :
    ∃ η : Fin (n + 1) → R, (∀ i, η i ∈ I) ∧ aeval A Q = ∑ i, η i • (A - 1) ^ i.1 := by
  set Q' := Q.comp (X + 1)
  have hQ' : Q' ∈ I.map (C : R →+* R[X]) := by
    show Q.eval₂ C (X + 1) ∈ _
    rw [eval₂_eq_sum_range]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hQ i))
  have e1 : aeval A Q = aeval (A - 1) Q' := by
    simp [Q', aeval_comp]
  set χ := (A - 1).charpoly
  have hχ : χ.Monic := Matrix.charpoly_monic _
  set r := Q' %ₘ χ
  have e2 : aeval (A - 1) Q' = aeval (A - 1) r := by
    have h := modByMonic_add_div Q' χ
    conv_lhs => rw [← h]
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  have hr : ∀ i, r.coeff i ∈ I := by
    have h1 : r.map (Ideal.Quotient.mk I) = 0 := by
      rw [map_modByMonic _ hχ]
      have : Q'.map (Ideal.Quotient.mk I) = 0 := by
        ext i; simpa [Ideal.Quotient.eq_zero_iff_mem] using Ideal.mem_map_C_iff.1 hQ' i
      rw [this, zero_modByMonic]
    intro i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (coeff · i) h1
  have hdeg : r.natDegree < n + 1 := by
    have h1 : χ ≠ 1 := fun h => by
      have h2 := congrArg Polynomial.natDegree h
      rw [show χ.natDegree = n + 1 by simp [χ, Matrix.charpoly_natDegree_eq_dim]] at h2
      simp at h2
    have := natDegree_modByMonic_lt Q' hχ h1
    simpa [χ, Matrix.charpoly_natDegree_eq_dim] using this
  refine ⟨fun i => r.coeff i, fun i => hr i, ?_⟩
  rw [e1, e2, aeval_eq_sum_range' hdeg, Fin.sum_univ_eq_sum_range (fun i => r.coeff i • (A - 1) ^ i)]

theorem inv_mem_of_isUnit (𝒜 : Subalgebra R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) {a : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (ha : a ∈ 𝒜) (hu : IsUnit a.det) : a⁻¹ ∈ 𝒜 := by
  set χ := a.charpoly
  have h0 : aeval a χ = 0 := Matrix.aeval_self_charpoly a
  set q := χ /ₘ X
  have hq : χ = X * q + C (χ.coeff 0) := by
    have := modByMonic_add_div χ X
    rw [modByMonic_X, ← coeff_zero_eq_eval_zero] at this
    linear_combination this.symm
  have hc : a.det = (-1) ^ (n + 1) * χ.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hcu : IsUnit (χ.coeff 0) := by
    rw [hc] at hu; exact isUnit_of_mul_isUnit_right hu
  have e : a * aeval a q = - (χ.coeff 0) • (1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) := by
    have h1 := h0; rw [hq] at h1
    simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h1
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h1
  have hinv : a⁻¹ = (-(hcu.unit⁻¹ : Rˣ) : R) • aeval a q := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, e, smul_smul]
    simp
  rw [hinv]
  exact Subalgebra.smul_mem _ (Algebra.adjoin_le (Set.singleton_subset_iff.2 ha) (aeval_mem_adjoin' a q)) _

end Mat

section Tors
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}

theorem isUnit_det_of_map {M : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} {c : ResidueField R} (hc : c ≠ 0)
    (h : M.map (residue R) = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ResidueField R))) : IsUnit M.det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, h]
  simp [Matrix.det_smul, hc]

theorem eq_one_of_pow {A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)} (hA : A.map (residue R) = 1) {m : ℕ} (hm : (m : ResidueField R) ≠ 0)
    (h : A ^ m = 1) : A = 1 := by
  set S := ∑ i ∈ Finset.range m, A ^ i
  have e : (A - 1) * S = 0 := by rw [mul_geom_sum, h, sub_self]
  have hS : S.map (residue R) = (m : ResidueField R) • 1 := by
    have : S.map (residue R) = ∑ i ∈ Finset.range m, (A.map (residue R)) ^ i := by
      simp only [S, ← RingHom.mapMatrix_apply, map_sum, map_pow]
    rw [this, hA]; simp only [one_pow, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul]
  have hu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).2 (isUnit_det_of_map hm hS)
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 e)

theorem res1_iff (y : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) : ArtinAllFields.EF.EveryFieldAutomorphy.IsResiduallyTrivial y ↔ y.map (residue R) = 1 := by
  constructor
  · intro h; ext i k
    have := h i k
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff] at this
    simp only [Matrix.sub_apply, map_sub] at this
    rw [Matrix.map_apply, Matrix.one_apply]
    rw [Matrix.one_apply] at this
    split_ifs at this ⊢ <;> simp_all [sub_eq_zero]
  · intro h i k
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff]
    have := congrFun (congrFun h i) k
    rw [Matrix.map_apply] at this
    simp only [Matrix.sub_apply, map_sub, this, Matrix.one_apply]
    split_ifs <;> simp

end Tors

section Sep
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}

theorem eigen_of_root (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {l : K} (hl : A.charpoly.IsRoot l) :
    ∃ v : Fin (n + 1) → K, v ≠ 0 ∧ A.mulVec v = l • v := by
  have h0 : (Matrix.scalar (Fin (n + 1)) l - A).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hl
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at e
  rw [← e]; simp [Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]

theorem pow_mulVec_eigen (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {l : K} {v : Fin (n + 1) → K}
    (h : A.mulVec v = l • v) (i : ℕ) : ((A - 1) ^ i).mulVec v = (l - 1) ^ i • v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, h, Matrix.one_mulVec,
      show l • v - v = (l - 1) • v by rw [sub_smul, one_smul], Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

open Classical in
theorem chart_unique (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hs : A.charpoly.Separable)
    (a b : Fin (n + 1) → K) (h : ∑ i, a i • (A - 1) ^ i.1 = ∑ i, b i • (A - 1) ^ i.1) : a = b := by
  set c := a - b
  have hc : ∑ i, c i • (A - 1) ^ i.1 = 0 := by
    simp only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
  set P : K[X] := ∑ i : Fin (n + 1), C (c i) * (X - 1) ^ i.1
  have hroot : ∀ l ∈ A.charpoly.roots.toFinset, P.eval l = 0 := by
    intro l hl
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic A).ne_zero] at hl
    obtain ⟨v, hv, e⟩ := eigen_of_root A hl
    have := congrArg (fun M => M.mulVec v) hc
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, pow_mulVec_eigen A e, smul_smul, Matrix.zero_mulVec] at this
    rw [← Finset.sum_smul] at this
    have := (smul_eq_zero.1 this).resolve_right hv
    simpa [P, eval_finsetSum] using this
  have hcard : A.charpoly.roots.toFinset.card = n + 1 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), splits_iff_card_roots.1 (IsAlgClosed.splits _),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg : P.natDegree < A.charpoly.roots.toFinset.card := by
    rw [hcard]
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
    calc (C (c i) * (X - 1) ^ i.1).natDegree ≤ i.1 := by
          refine (natDegree_C_mul_le _ _).trans ?_
          refine (natDegree_pow_le).trans ?_
          rw [show (X - 1 : K[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
      _ ≤ n := Nat.lt_succ_iff.1 i.2
  have hP : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ ?_ hdeg
    exact fun l hl => hroot l hl
  have hcomp : P.comp (X + 1) = ∑ i : Fin (n + 1), C (c i) * X ^ i.1 := by
    simp [P, sum_comp, mul_comp, pow_comp, sub_comp]
  funext i
  have := congrArg (coeff · i.1) hcomp
  simp only [hP, zero_comp, coeff_zero, finsetSum_coeff, coeff_C_mul_X_pow] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun e => hj (Fin.ext e.symm))]) (by simp), if_pos rfl] at this
  exact sub_eq_zero.1 this.symm

end Sep

section Krull
variable {R M : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

theorem mem_of_forall_sup [Module.Finite R M] (N : Submodule R M) (x : M)
    (h : ∀ k : ℕ, x ∈ N ⊔ (maximalIdeal R) ^ k • (⊤ : Submodule R M)) : x ∈ N := by
  have h0 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ N) (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot R, ← h0, Submodule.mem_iInf]
  intro k
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h k)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).2 ha, zero_add]
  have : N.mkQ b ∈ ((maximalIdeal R) ^ k • (⊤ : Submodule R M)).map N.mkQ := Submodule.mem_map_of_mem hb
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at this
  exact this

theorem adjoin_le_of_near {M : Type} [Ring M] [Algebra R M] [Module.Finite R M] (A A' : M)
    (h : ∀ i : ℕ, A ^ i - A' ^ i ∈ (maximalIdeal R) • (Algebra.adjoin R {A}).toSubmodule) :
    (Algebra.adjoin R {A}).toSubmodule ≤ (Algebra.adjoin R {A'}).toSubmodule := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson _) ?_
  intro x hx
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨Q, rfl⟩ := hx
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [show A ^ i = A' ^ i + (A ^ i - A' ^ i) by abel]
  refine Submodule.add_mem_sup ?_ (h i)
  exact (Subalgebra.mem_toSubmodule _).2 (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton A')) i)

end Krull
end ArtinAllFieldsProofs.CoefficientLiftEvaluation

import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.Obstruction
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Filter Topology Polynomial
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent red)
open ArtinAllFields.Gal.Framed (IsLocallyConstantOfLevel)
variable {n : ℕ} {R : Type} [CommRing R]

theorem exists_expand (μ ν : R) (η : Fin (n + 1) → R) : ∃ η' : Fin (n + 1) → R,
    (∀ I : Ideal R, μ - 1 ∈ I → ν - 1 ∈ I → ∀ i, η' i - η i ∈ I) ∧
    ∀ y : Mat n R, μ • (1 + ∑ i, η i • (ν • y + (ν - 1) • 1) ^ i.1) = 1 + ∑ i, η' i • y ^ i.1 := by
  let q : R[X] := C μ * (1 + ∑ i : Fin (n + 1), C (η i) * (C ν * X + C (ν - 1)) ^ i.1) - 1
  refine ⟨fun j => q.coeff j.1, fun I hμ hν j => ?_, fun y => ?_⟩
  · refine Ideal.Quotient.eq.1 ?_
    rw [← coeff_map (Ideal.Quotient.mk I) (p := q)]
    have e1 : Ideal.Quotient.mk I μ = 1 := (Ideal.Quotient.eq.2 hμ).trans (map_one _)
    have e2 : Ideal.Quotient.mk I ν = 1 := (Ideal.Quotient.eq.2 hν).trans (map_one _)
    simp [q, Polynomial.map_sum, map_sub, e1, e2, coeff_C_mul, coeff_X_pow, Fin.val_inj]
  · have hq : q.natDegree < n + 1 := by
      refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_linear_le)).trans ?_)
      rw [mul_one]
      exact Nat.le_of_lt_succ i.2
    rw [← sub_eq_iff_eq_add']
    calc μ • (1 + ∑ i, η i • (ν • y + (ν - 1) • 1) ^ i.1) - 1 = aeval y q := by
          simp [q, map_sum, Algebra.algebraMap_eq_smul_one, sub_smul]
      _ = _ := by rw [aeval_eq_sum_range' hq, Fin.sum_univ_eq_sum_range (fun j => q.coeff j • y ^ j)]

variable [CA.IsCNL R]

theorem root_cong (hN : IsUnit ((n + 1 : ℕ) : R)) {I : Ideal R} {a b A B : R} (ha : a - 1 ∈ maximalIdeal R) (hb : b - 1 ∈ maximalIdeal R)
    (hB : IsUnit B) (e : a ^ (n + 1) * A = b ^ (n + 1) * B) (h : A - B ∈ I) : a - b ∈ I := by
  refine sub_mem_of_pow hN ha hb ((Ideal.mul_unit_mem_iff_mem _ hB).1 ?_)
  rw [show (a ^ (n + 1) - b ^ (n + 1)) * B = -(a ^ (n + 1) * (A - B)) by linear_combination e]
  exact I.neg_mem (I.mul_mem_left _ h)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_exact {J 𝔟 : Ideal R} (hJ : J ≤ 𝔟) {T : Set (Place p)} {k : F.G → Mat n R} (hk : ∀ g, MIn 𝔟 (k g))
    (sm : ∀ N : ℕ, IsLocallyConstantOfLevel T fun g => red (J ⊔ Ring.jacobson R ^ N) (k g)) : ∃ k' : F.G → Mat n R, IsEntrywiseAdicContinuous k' ∧ (∀ g, MIn 𝔟 (k' g)) ∧
      (∀ g, MatrixCongruent J (k' g) (k g)) ∧ ∀ a, ∀ u ∈ inertiaOff F.G T, k' (a * u) = k' a := by
  obtain ⟨σ, h1, h2⟩ := exists_sec J
  refine ⟨fun g => (k g).map σ, fun N t => ?_, fun g i j => ?_, fun g i j => h1 _, fun a u hu => Matrix.ext fun i j => ?_⟩
  · obtain ⟨U, hU⟩ := sm N
    have o : IsOpen {t' : F.G | ((t⁻¹ * t' : F.G) : 𝔾 p) ∈ U} := U.isOpen.preimage (by fun_prop)
    filter_upwards [o.mem_nhds (show t ∈ {t' : F.G | ((t⁻¹ * t' : F.G) : 𝔾 p) ∈ U} by simp [one_mem])] with t' h
    have e := hU _ (.inl h) t
    rw [mul_inv_cancel_left, red_eq_iff, jac] at e
    exact fun i j => h2 N _ _ (e i j)
  · show (k g).map σ i j ∈ 𝔟
    rw [Matrix.map_apply, ← sub_add_cancel (σ (k g i j)) (k g i j)]
    exact add_mem (hJ (h1 _)) (hk g i j)
  · refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (mem_of_forall fun N => Ideal.mem_sup_right ?_))
    obtain ⟨U, hU⟩ := sm N
    have e := hU u (.inr hu) a
    rw [red_eq_iff, jac] at e
    exact h2 N _ _ (e i j)

end ArtinAllFieldsProofs.NewtonStepAlgebra

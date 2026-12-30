import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength

open IntermediateField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

abbrev mvPolynomialPUnitEquiv : MvPolynomial PUnit.{1} ℤ ≃ₐ[ℤ] Polynomial ℤ := MvPolynomial.uniqueAlgEquiv ℤ PUnit.{1}

theorem low_mvPolynomialPUnitEquiv_symm (s : ℕ) (Q : Polynomial ℤ) (hd : Q.natDegree ≤ s) (hc : ∀ k, |Q.coeff k| ≤ 2 ^ s) :
    Low s (mvPolynomialPUnitEquiv.symm Q) := by
  have hco : ∀ μ : PUnit.{1} →₀ ℕ, (mvPolynomialPUnitEquiv.symm Q).coeff μ = Q.coeff (μ PUnit.unit) := fun μ => by
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  refine ⟨?_, fun μ => by rw [hco]; exact hc _⟩
  apply Finset.sup_le
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, hco] at hμ
  have h1 := Polynomial.le_natDegree_of_ne_zero hμ
  rw [Finsupp.unique_single μ, Finsupp.sum_single_index rfl]
  exact h1.trans hd

theorem natDegree_le_and_abs_coeff_le_of_low (t : ℕ) (G : MvPolynomial PUnit.{1} ℤ) (h : Low t G) :
    (mvPolynomialPUnitEquiv G).natDegree ≤ t ∧ ∀ k, |(mvPolynomialPUnitEquiv G).coeff k| ≤ 2 ^ t := by
  refine ⟨?_, fun k => by rw [MvPolynomial.coeff_uniqueAlgEquiv]; exact h.2 _⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hne
  have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
  rw [Finsupp.sum_single_index rfl] at h2
  have h3 := h.1
  omega

theorem padicComplex_norm_aeval_int_le_one₂ {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (Q : Polynomial ℤ) :
    ‖Polynomial.aeval x Q‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro n _
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one ℂ_[p] _) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem mvPolynomialPUnitEquiv_aeval_X (Q : Polynomial ℤ) :
    mvPolynomialPUnitEquiv (Polynomial.aeval (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{1} ℤ) Q) = Q := by
  change mvPolynomialPUnitEquiv.toAlgHom _ = Q
  rw [← Polynomial.aeval_algHom_apply mvPolynomialPUnitEquiv.toAlgHom]
  have : mvPolynomialPUnitEquiv.toAlgHom (MvPolynomial.X PUnit.unit) = Polynomial.X := by
    exact MvPolynomial.eval₂_X _ _ _
  rw [this, Polynomial.aeval_X_left_apply]

theorem mvPolynomialPUnitEquiv_sum_X_mul_rename {m : ℕ} (P B : Fin m → Polynomial ℤ) :
    mvPolynomialPUnitEquiv (MvPolynomial.aeval (Sum.elim (fun i => mvPolynomialPUnitEquiv.symm (P i)) (fun _ => MvPolynomial.X PUnit.unit))
      (∑ i, MvPolynomial.X (Sum.inl i) * MvPolynomial.rename (fun _ : PUnit.{1} => (Sum.inr PUnit.unit : Fin m ⊕ PUnit.{1}))
        (mvPolynomialPUnitEquiv.symm (B i)))) = ∑ i, P i * B i := by
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, Sum.elim_inl, AlgEquiv.apply_symm_apply]
  congr 1
  have hX : (Sum.elim (fun i => mvPolynomialPUnitEquiv.symm (P i)) (fun _ => MvPolynomial.X PUnit.unit)) ∘
      (fun _ : PUnit.{1} => (Sum.inr PUnit.unit : Fin m ⊕ PUnit.{1})) = MvPolynomial.X := funext fun _ => rfl
  rw [hX, MvPolynomial.aeval_X_left_apply, AlgEquiv.apply_symm_apply]

theorem mvPolynomialPUnitEquiv_det_eq_det_sum {m : ℕ} (P : Fin m → Polynomial ℤ) (A : Fin m × Fin m × Fin m → Polynomial ℤ) :
    mvPolynomialPUnitEquiv (MvPolynomial.aeval (Sum.elim (fun i => mvPolynomialPUnitEquiv.symm (P i)) (fun _ => MvPolynomial.X PUnit.unit))
      (Matrix.of fun j k => ∑ i, MvPolynomial.X (Sum.inl i) *
        MvPolynomial.rename (fun _ : PUnit.{1} => (Sum.inr PUnit.unit : Fin m ⊕ PUnit.{1})) (mvPolynomialPUnitEquiv.symm (A (i, j, k))) :
        Matrix (Fin m) (Fin m) (MvPolynomial (Fin m ⊕ PUnit.{1}) ℤ)).det) =
      (Matrix.of fun j k => ∑ i, P i * A (i, j, k) : Matrix (Fin m) (Fin m) (Polynomial ℤ)).det := by
  have e1 := AlgHom.map_det (mvPolynomialPUnitEquiv.toAlgHom.comp (MvPolynomial.aeval
    (Sum.elim (fun i => mvPolynomialPUnitEquiv.symm (P i)) (fun _ => MvPolynomial.X PUnit.unit))))
    (Matrix.of fun j k => ∑ i, MvPolynomial.X (Sum.inl i) *
        MvPolynomial.rename (fun _ : PUnit.{1} => (Sum.inr PUnit.unit : Fin m ⊕ PUnit.{1})) (mvPolynomialPUnitEquiv.symm (A (i, j, k))) :
        Matrix (Fin m) (Fin m) (MvPolynomial (Fin m ⊕ PUnit.{1}) ℤ))
  refine Eq.trans e1 ?_
  congr 1
  refine Matrix.ext fun j k => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.comp_apply]
  exact mvPolynomialPUnitEquiv_sum_X_mul_rename P (fun i => A (i, j, k))

theorem map_matrix_sum_eq_smul_leftMulMatrix {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (ω : Module.Basis (Fin m) K L)
    (f : Polynomial ℤ →+* K) (P : Fin m → Polynomial ℤ) (A : Fin m × Fin m × Fin m → Polynomial ℤ) (v : K)
    (hA : ∀ t, f (A t) = v * Algebra.leftMulMatrix ω (ω t.1) t.2.1 t.2.2) :
    (Matrix.of fun j k => ∑ i, P i * A (i, j, k) : Matrix (Fin m) (Fin m) (Polynomial ℤ)).map f =
      v • Algebra.leftMulMatrix ω (∑ i, f (P i) • ω i) := by
  ext j k
  simp only [Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, hA, map_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end MumfordTateTateForms.LU

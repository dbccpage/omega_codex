import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.UpperBlockEquation
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular two_δ_ne)
variable {n r j : ℕ}

theorem adj_eq {l : ℕ} (U : Tri l → Q.y.K) (V : Matrix (Fin l) (Fin l) Q.x.K) (hV : Q.unipotentQuotientRepresentative U * V = Q.entrywiseConjugate (Q.unipotentQuotientRepresentative U)) :
    ((2 : Q.x.K) ^ l) • Q.unipotentQuotientRepresentative U = (2 : Q.x.K) • (1 + V).adjugate := by
  have h1 : Q.unipotentQuotientRepresentative U * (1 + V) = (2 : Q.x.K) • 1 := by rw [Matrix.mul_add, Matrix.mul_one, hV, pU_add_barM_pU_eq_two_smul]
  have hdet : (1 + V).det = 2 ^ l := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, det_deltaUnitriangular Q U, one_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    exact this
  have h2 := congrArg (fun A => A * (1 + V).adjugate) h1
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at h2
  exact h2

theorem deltaUnipotent_apply {l : ℕ} (U : Tri l → Q.y.K) (p : Tri l) : Q.unipotentQuotientRepresentative U p.1.1 p.1.2 = Q.δv * Q.e.f (U p) := by
  simp only [QL.unipotentQuotientRepresentative, Matrix.of_apply]; rw [if_neg (Fin.ne_of_lt p.2), dif_pos p.2]

theorem two_ne : (2 : Q.x.K) ≠ 0 := left_ne_zero_of_mul (two_δ_ne Q)

theorem U_bdd (hr : r ≤ n) (h2r : 2 * r ≤ n) (hrj : r ≤ j) (hjn : j < n) (M : ℝ) :
    ∃ B : ℝ, ∀ (U : Tri (j + r - n + 1) → Q.y.K) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
      (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K),
      IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det →
      (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))) a b‖ ≤ M) → ∀ p, ‖U p‖ ≤ B := by
  by_cases hl : n < j + r
  swap
  · refine ⟨0, fun U X yd yk z _ _ p => ?_⟩
    exfalso; have h1 := p.2; have h2 := p.1.1.isLt; have h3 := p.1.2.isLt; rw [Fin.lt_def] at h1; omega
  have hl1n : j + r - n + 1 ≤ n := by omega
  have hc : Continuous fun S : Matrix (Fin n) (Fin n) Q.x.K =>
      (1 + S.submatrix (Fin.castLE hl1n) (Fin.castLE hl1n)).adjugate :=
    (continuous_const.add (continuous_id.matrix_submatrix _ _)).matrix_adjugate
  have hc2 : Continuous fun S : Matrix (Fin n) (Fin n) Q.x.K =>
      ∑ i, ∑ c, ‖(1 + S.submatrix (Fin.castLE hl1n) (Fin.castLE hl1n)).adjugate i c‖ :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun c _ => (hc.matrix_elem i c).norm
  obtain ⟨B0, hB0⟩ := box_bound _ hc2 M
  have h2 := two_ne Q
  have hδ : 0 < ‖Q.δv‖ := norm_pos_iff.2 (local_delta_ne_zero Q)
  have h2l : 0 < ‖(2 : Q.x.K)‖ ^ (j + r - n + 1) := pow_pos (norm_pos_iff.2 h2) _
  obtain ⟨B1, hB1⟩ := exists_norm_bound_of_embedding_le Q ((‖(2 : Q.x.K)‖ * B0 / ‖(2 : Q.x.K)‖ ^ (j + r - n + 1)) / ‖Q.δv‖)
  refine ⟨B1, fun U X yd yk z hu hS p => hB1 _ ?_⟩
  have hu' : IsUnit (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))).det := by
    rw [Matrix.det_mul, det_ul_upperLeftEmbed_eq_one Q (by omega) U, mul_one]; exact hu
  have hSeq := act_eq Q (Q.sX n r (Q.eJ n r j)) _ hu'
  have hV := block_eq Q hr h2r hrj hjn hl X yd yk z U _ hSeq
  have hA := adj_eq Q U _ hV
  have hentry := congrFun (congrFun hA p.1.1) p.1.2
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry
  rw [deltaUnipotent_apply] at hentry
  have he := congrArg norm hentry
  simp only [norm_mul, norm_pow] at he
  set S := Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))) with hSdef
  set A := (1 + S.submatrix (Fin.castLE hl1n) (Fin.castLE hl1n)).adjugate with hAdef
  have hadj : ‖A p.1.1 p.1.2‖ ≤ B0 := by
    have h0 : ‖∑ i, ∑ c, ‖A i c‖‖ ≤ B0 := hB0 S hS
    rw [Real.norm_eq_abs] at h0
    have h1 : ‖A p.1.1 p.1.2‖ ≤ ∑ c, ‖A p.1.1 c‖ :=
      Finset.single_le_sum (f := fun c => ‖A p.1.1 c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have h3 : ∑ c, ‖A p.1.1 c‖ ≤ ∑ i, ∑ c, ‖A i c‖ :=
      Finset.single_le_sum (f := fun i => ∑ c, ‖A i c‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ _)
    linarith [le_abs_self (∑ i, ∑ c, ‖A i c‖)]
  rw [le_div_iff₀ hδ, le_div_iff₀ h2l]
  have e2 : ‖Q.e.f (U p)‖ * ‖Q.δv‖ * ‖(2 : Q.x.K)‖ ^ (j + r - n + 1) = ‖(2 : Q.x.K)‖ * ‖A p.1.1 p.1.2‖ := by
    rw [← he]; ring
  rw [e2]; exact mul_le_mul_of_nonneg_left hadj (norm_nonneg _)

end ArtinGaloisProofs.InertOrbitalJointIntegrability

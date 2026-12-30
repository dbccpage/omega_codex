import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.ExponentialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
open AbsoluteGrothendieck.UltrametricPolydiscs hiding ex
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m : ℕ} {r : Fin (m + 1) → ℝ}

structure expSumsEqTateAlgebra (r : Fin (m + 1) → ℝ) (L : AddSubgroup (Fin (m + 1) → CC)) (Z : Fin (m + 1) → PS m CC) :
    Prop where
  coord : Coord Z
  law : ∃ F : Fin (m + 1) → MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC, Law Z F ∧ Tri F
  sur : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : PS m CC, IsInUnitTateAlgebra f → subst Z f ∈ boundedExpSums r L (c * gn f)
  inn : ∀ a ∈ L, ∀ (f : PS m CC) (K : ℝ), HasGaussNormLe r f K → ∃ f' : PS m CC, IsInUnitTateAlgebra f' ∧ gn f' ≤ K ∧ ex a * f = subst Z f'

theorem pderiv_subst_exp {τ : Type} [DecidableEq τ] {u : Fin (m + 1) → MvPowerSeries τ CC}
    (hu : HasSubst u) (a : Fin (m + 1) → CC) (k : τ) :
    pderiv (R := CC) k (subst u (ex a : PS m CC)) = (∑ i, C (a i) * pderiv (R := CC) k (u i)) * subst u (ex a : PS m CC) := by
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_ex, subst_mul hu, subst_C]
  ring

theorem mvPowerSeries_subst_one₂ {σ τ : Type} {u : σ → MvPowerSeries τ CC} (hu : HasSubst u) :
    subst u (1 : MvPowerSeries σ CC) = 1 := by
  rw [← coe_substAlgHom hu, map_one]

theorem exp_add_variables (a : Fin (m + 1) → CC) : addV (ex a : PS m CC) = inL (ex a) * inR (ex a) := by
  classical
  have cA : ∀ i : Fin (m + 1), constantCoeff
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) = 0 := by simp
  have cL : ∀ i : Fin (m + 1), constantCoeff
      (X (Sum.inl i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) = 0 := by simp
  have cR : ∀ i : Fin (m + 1), constantCoeff
      (X (Sum.inr i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) = 0 := by simp
  have hA := hasSubst_of_constantCoeff_zero cA
  have hL := hasSubst_of_constantCoeff_zero cL
  have hR := hasSubst_of_constantCoeff_zero cR
  have e1 : (ex a : PS m CC) * ex (-a) = 1 := by rw [mul_comm, expSeries_neg_mul_self]
  have iL : inL (ex a : PS m CC) * inL (ex (-a)) = 1 := by
    unfold inL; rw [← subst_mul hL, e1, mvPowerSeries_subst_one₂ hL]
  have iR : inR (ex a : PS m CC) * inR (ex (-a)) = 1 := by
    unfold inR; rw [← subst_mul hR, e1, mvPowerSeries_subst_one₂ hR]
  have key : addV (ex a : PS m CC) * (inL (ex (-a)) * inR (ex (-a))) = 1 := by
    refine pderiv.ext (fun k => ?_) ?_
    · rw [pderiv_one, Derivation.leibniz, Derivation.leibniz]
      unfold addV inL inR
      rw [pderiv_subst_exp hA, pderiv_subst_exp hL, pderiv_subst_exp hR]
      simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, smul_eq_mul]
      ring
    · unfold addV inL inR
      rw [map_mul, map_mul, constantCoeff_subst_of_zero cA, constantCoeff_subst_of_zero cL,
        constantCoeff_subst_of_zero cR, constantCoeff_expSeries₃, constantCoeff_expSeries₃]
      simp
  calc addV (ex a : PS m CC) = addV (ex a) * ((inL (ex a) * inL (ex (-a))) *
        (inR (ex a) * inR (ex (-a)))) := by rw [iL, iR, mul_one, mul_one]
    _ = (addV (ex a) * (inL (ex (-a)) * inR (ex (-a)))) * (inL (ex a) * inR (ex a)) := by ring
    _ = _ := by rw [key, one_mul]

theorem norm_coeff_rescale_eq {v : Fin (m + 1) → CC} (hv : ∀ i, ‖v i‖ = r i) (φ : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    ‖coeff I (rescale v φ)‖ = ‖coeff I φ‖ * ∏ i, r i ^ I i := by
  rw [coeff_rescale, norm_mul, mul_comm, Finsupp.prod_fintype _ _ (fun i => pow_zero _), norm_prod]
  simp only [norm_pow, hv]

theorem polydiscBound_iff_gaussNorm_rescale_le {v : Fin (m + 1) → CC} (hv : ∀ i, ‖v i‖ = r i) (φ : PS m CC) {K : ℝ} (hK : 0 ≤ K) :
    HasGaussNormLe r φ K ↔ IsInUnitTateAlgebra (rescale v φ) ∧ gn (rescale v φ) ≤ K := by
  have h1 : IsInUnitTateAlgebra (rescale v φ) ↔ IsRestricted r φ := by
    rw [isInUnitTateAlgebra_iff_tendsto]
    unfold IsRestricted
    simp only [norm_coeff_rescale_eq hv, finsupp_prod_pow_eq_prod]
  refine ⟨fun h => ⟨h1.2 h.1, gaussNorm_le_of_norm_coeff_le hK fun I => by rw [norm_coeff_rescale_eq hv]; exact h.2 I⟩, fun h => ⟨h1.1 h.1, fun I => ?_⟩⟩
  rw [← norm_coeff_rescale_eq hv]
  exact (norm_coeff_le_gaussNorm h.1 I).trans h.2

theorem polydiscBound_one_iff_gaussNorm_le (φ : PS m CC) {K : ℝ} (hK : 0 ≤ K) : HasGaussNormLe (fun _ => 1) φ K ↔ IsInUnitTateAlgebra φ ∧ gn φ ≤ K := by
  have h := polydiscBound_iff_gaussNorm_rescale_le (r := fun _ => 1) (v := (1 : Fin (m + 1) → CC)) (fun i => norm_one) φ hK
  rwa [rescale_one] at h

def rescaledCoordinates (v : Fin (m + 1) → CC) : Fin (m + 1) → PS m CC := (fun i => (v i)⁻¹) • (X : Fin (m + 1) → PS m CC)

theorem rescaledCoordinates_apply (v : Fin (m + 1) → CC) (i : Fin (m + 1)) : rescaledCoordinates v i = C (v i)⁻¹ * X i := by
  rw [rescaledCoordinates, Pi.smul_apply', smul_eq_C_mul]

theorem constantCoeff_rescaledCoordinates (v : Fin (m + 1) → CC) (i : Fin (m + 1)) : constantCoeff (rescaledCoordinates v i) = 0 := by
  simp [rescaledCoordinates_apply]

theorem rescale_subst_rescaledCoordinates {v : Fin (m + 1) → CC} (hv : ∀ i, v i ≠ 0) (f : PS m CC) :
    rescale v (subst (rescaledCoordinates v) f) = f := by
  rw [rescaledCoordinates, ← rescale_eq_subst, rescale_rescale]
  have : (fun i => (v i)⁻¹) * v = 1 := by
    funext i; exact inv_mul_cancel₀ (hv i)
  rw [this, rescale_one]; rfl

theorem subst_rescaledCoordinates_rescale {v : Fin (m + 1) → CC} (hv : ∀ i, v i ≠ 0) (f : PS m CC) :
    subst (rescaledCoordinates v) (rescale v f) = f := by
  rw [rescaledCoordinates, ← rescale_eq_subst, rescale_rescale]
  have : (fun i => (v i)⁻¹) * v = 1 := by
    funext i; exact inv_mul_cancel₀ (hv i)
  rw [mul_comm, this, rescale_one]; rfl

theorem coord_rescaledCoordinates {v : Fin (m + 1) → CC} (hv : ∀ i, v i ≠ 0) : Coord (rescaledCoordinates v) := by
  classical
  refine ⟨constantCoeff_rescaledCoordinates v, ?_⟩
  have : (Matrix.of fun i j : Fin (m + 1) => coeff (Finsupp.single j 1) (rescaledCoordinates v i)) =
      Matrix.diagonal fun i => (v i)⁻¹ := by
    ext i j
    rw [Matrix.of_apply, rescaledCoordinates_apply, coeff_C_mul, coeff_X, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_neg, mul_zero]
      intro e
      exact h (Finsupp.single_left_injective one_ne_zero e).symm
  rw [this, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hv i)

theorem rescaledCoordinates_additive_law (v : Fin (m + 1) → CC) : Law (rescaledCoordinates v) (fun i => X (Sum.inl i) + X (Sum.inr i)) := by
  intro i
  have hb : HasSubst (both (rescaledCoordinates v)) :=
    hasSubst_of_constantCoeff_zero (both_const (constantCoeff_rescaledCoordinates v))
  have hA : HasSubst fun i : Fin (m + 1) =>
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hL : HasSubst fun i : Fin (m + 1) => (X (Sum.inl i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hR : HasSubst fun i : Fin (m + 1) => (X (Sum.inr i) : MvPowerSeries (Fin (m + 1) ⊕ Fin (m + 1)) CC) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [subst_add hb, subst_X hb, subst_X hb]
  simp only [both, Sum.elim_inl, Sum.elim_inr, addV, inL, inR, rescaledCoordinates_apply]
  rw [subst_mul hA, subst_mul hL, subst_mul hR, subst_C, subst_X hA, subst_X hL, subst_X hR]
  simp only [subst_C]
  ring

theorem triangular_additive_law {g : ℕ} : Tri (fun i : Fin g =>
    (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) CC)) := by
  intro i
  have hr : IsInUnitTateAlgebra (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) CC) :=
    (isInUnitTateAlgebra_X _).add (isInUnitTateAlgebra_X _)
  refine ⟨hr, (hasIntegralCoeffs_iff_gaussNorm_le_one hr).2 ((gaussNorm_add_le_max₂ (isInUnitTateAlgebra_X _) (isInUnitTateAlgebra_X _)).trans (by rw [gaussNorm_X, gaussNorm_X, max_self])),
    by simp, fun I j _ _ => ?_⟩
  simp

theorem expSumsEqTateAlgebra_rescaledCoordinates (hP : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {v : Fin (m + 1) → CC} (hv : ∀ i, ‖v i‖ = r i)
    {N : AddSubgroup (Fin (m + 1) → CC)} (hN : N ≤ expConvergencePolydisc p CC fun i => (hr i).le) : expSumsEqTateAlgebra r N (rescaledCoordinates v) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hv0 : ∀ i, v i ≠ 0 := fun i => norm_pos_iff.1 (by rw [hv]; exact hr i)
  refine ⟨coord_rescaledCoordinates hv0, ⟨_, rescaledCoordinates_additive_law v, triangular_additive_law⟩, ⟨1, zero_le_one, fun f hf => ?_⟩, fun a ha f K hf => ?_⟩
  · refine mem_boundedExpSums_of_polydiscBound N ?_
    rw [one_mul, polydiscBound_iff_gaussNorm_rescale_le hv _ (gaussNorm_nonneg₂ f), rescale_subst_rescaledCoordinates hv0]
    exact ⟨hf, le_rfl⟩
  · have h1 := gaussLe_mul hr0 (gaussLe_expSeries_one hP hr0 ((mem_expConvergencePolydisc hr0).1 (hN ha))) hf
    rw [one_mul, polydiscBound_iff_gaussNorm_rescale_le hv _ (Le_nonneg hr0 hf)] at h1
    exact ⟨_, h1.1, h1.2, (subst_rescaledCoordinates_rescale hv0 _).symm⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction

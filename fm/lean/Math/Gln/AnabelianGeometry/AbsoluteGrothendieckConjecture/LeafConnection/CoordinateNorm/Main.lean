import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Scaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ExponentialSize

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries
noncomputable section

theorem nu_nu (p : ℕ) [Fact p.Prime] (_ : IndependenceStatement p) : CoordinateNormProperties p := by
  intro CC _ _ _ _ _ io m h β Q r hL hG
  refine ⟨nu_eq_gauss Q hL hG, fun hG' f hf => ?_,
    fun y y' i0 hy => LineCoordinates.c1_nu_lt Q hL hG (nu_eq_gauss Q hL hG) y y' i0 hy,
    fun y k hy => LineCoordinates.c1_nu_rho Q hL hG y k hy, fun h' β' hb _ => isMultiplicativeSpectralNorm_nu_sublattice Q hL hG hb⟩
  obtain ⟨a, b⟩ := nu_sc Q hL hG 1 hG' f hf
  exact ⟨a, b, coordSubst_scale_one Q f⟩

theorem rescale_coordSubst_of_zero_or_one {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {l : Fin (m + 1) → PowerSeries CC}
    (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (u : Fin (m + 1) → CC) (hu : ∀ i, u i = 0 ∨ u i = 1)
    (f : PS m CC) : rescale u (sb l f) = sb l (rescale u f) := by
  rw [rescale_eq_subst, rescale_eq_subst, coordSubst_eq_subst, coordSubst_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (nu_hasSubst h0),
    subst_comp_subst_apply (nu_hasSubst h0) (HasSubst.smul_X _)]
  congr 1
  funext i
  rw [← rescale_eq_subst, Pi.smul_apply', smul_eq_C_mul, ← coordSubst_eq_subst, coordSubst_mul h0, coordSubst_C, coordSubst_X h0]
  ext I
  rw [coeff_rescale, coeff_C_mul, nuZ, coeff_inVariable₂]
  split_ifs with hI
  · rw [hI, Finsupp.prod_single_index (h := fun s n => u s ^ n) (pow_zero _), Finsupp.single_eq_same]
    rcases Nat.eq_zero_or_pos (I i) with e | e
    · rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero, mul_zero]
    · rcases hu i with z | z <;> simp [z, e.ne']
  · rw [mul_zero, mul_zero]

theorem productCoordinatesExist_of_lineCoordinatesExist₂ (p : ℕ) [Fact p.Prime] (h1 : LineCoordinatesExist p) (_ : IndependenceStatement p) : ProductCoordinatesExist p := LineCoordinates.productCoordinatesExist_of_lineCoordinatesExist p h1

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.TwoEigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem exists_chart_coords_eq_one_add_sq_smul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (hsurj : ∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i)
    (hrep : ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x)
    (T : MulAut F) (hT : Continuous T) (hK : Keeps T V)
    (hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ∃ L : Module.End ℤ_[p] (Lat p (Fin h)), ∀ x ∈ V,
      (fun i => π i (T x)) = One p 2 L (fun i => π i x) := by
  classical
  have hc := fun i => hrep _ (e_hom_T p T hT hK (hπ i))
  choose c hc using hc
  have hA : ∀ i, ∀ x ∈ V, π i (T x) = ∑ k, c i k * π k x := fun i x hx => hc i x hx
  choose e he1 he2 using fun k : Fin h => hsurj (Pi.single k 1)
  have hdiv : ∀ i k, ∃ b : ℤ_[p], c i k - (if i = k then 1 else 0) = (p : ℤ_[p]) ^ 2 * b := by
    intro i k
    have h1 := hsmall i (e k) (he1 k)
    rw [hA i (e k) (he1 k)] at h1
    have hsum : ∑ l, c i l * π l (e k) = c i k := by
      simp only [he2, Pi.single_apply]
      simp
    have hei : π i (e k) = if i = k then 1 else 0 := by
      rw [he2, Pi.single_apply]
    rw [hsum, hei] at h1
    have h2 : ‖c i k - (if i = k then 1 else 0)‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := by
      simpa using h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).mp h2)
    exact ⟨b, hb⟩
  choose B hB using hdiv
  refine ⟨Matrix.mulVecLin (Matrix.of fun i k => B i k), fun x hx => ?_⟩
  funext i
  rw [hA i x hx]
  simp only [AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  have hck : ∀ k, c i k = (if i = k then 1 else 0) + (p : ℤ_[p]) ^ 2 * B i k := fun k => by
    rw [← hB i k]; ring
  simp only [hck, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

end Group

theorem exists_eq_pow_smul_primitive₃ {h : ℕ} (z : Lat p (Fin h)) (hz : z ≠ 0) :
    ∃ (a : ℕ) (z0 : Lat p (Fin h)), Prim p z0 ∧ z = (p : ℤ_[p]) ^ a • z0 := by
  classical
  obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hz
  obtain ⟨i0, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖z i‖) ⟨i1, Finset.mem_univ _⟩
  have h0 : z i0 ≠ 0 := by
    intro h
    apply hi1
    have := hmax i1 (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  set a := (z i0).valuation
  have hnorm : ‖z i0‖ = (p : ℝ) ^ (-(a : ℤ)) := by
    conv_lhs => rw [PadicInt.unitCoeff_spec h0]
    rw [norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_p_pow]
  have hdiv : ∀ i, ∃ b : ℤ_[p], z i = (p : ℤ_[p]) ^ a * b := fun i =>
    Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ a).mp
      ((hmax i (Finset.mem_univ _)).trans hnorm.le))
  choose b hb using hdiv
  refine ⟨a, b, ⟨i0, ?_⟩, funext fun i => by simp [hb i]⟩
  have h1 := hnorm
  rw [hb i0, norm_mul, PadicInt.norm_p_pow] at h1
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(a : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  exact mul_left_cancel₀ hpos.ne' (h1.trans (mul_one _).symm)

theorem not_eigenvector_pow_of_not_eigenvector₂ (hMatchingFunctoriality : NonEigenvectorNeighborhoodBound p) {h : ℕ} (L : Module.End ℤ_[p] (Lat p (Fin h)))
    (z : Lat p (Fin h)) (hne : ¬ Eig p (One p 2 L) z) :
    ∀ j : ℕ, ¬ Eig p (One p 2 L ^ (p ^ j)) z := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hne ⟨0, by simp⟩
  obtain ⟨a, z0, hz0, rfl⟩ := exists_eq_pow_smul_primitive₃ p z hz
  have hne0 : ¬ Eig p (One p 2 L) z0 := by
    rintro ⟨u, hu⟩
    exact hne ⟨u, by rw [map_smul, hu, smul_comm]⟩
  obtain ⟨κ, hκ⟩ := hMatchingFunctoriality.1 h L z0 hz0 hne0
  have hcell : z0 ∈ cell p (κ + 1) z0 := fun i => by simp; positivity
  intro j ⟨u, hu⟩
  have hpa : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply ((hκ z0 hcell).2.2 j).1
  refine ⟨u, ?_⟩
  rw [map_smul, smul_comm] at hu
  exact smul_right_injective _ hpa hu

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms

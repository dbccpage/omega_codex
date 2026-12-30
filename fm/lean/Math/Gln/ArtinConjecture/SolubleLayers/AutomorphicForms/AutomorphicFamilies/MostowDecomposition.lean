import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.ExponentialEntryBound
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.Invariance
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.SmoothVector
open Matrix MeasureTheory ArtinGaloisProofs.ka3
open NormedSpace (exp)
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.Fr
namespace MostowDecomposition
variable {N : ℕ} {P X : Matrix (Fin N) (Fin N) ℂ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_log (h : P.PosDef) : ∃ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian ∧ exp X = P ∧ (P.map conj = P → X.map conj = X) ∧
    (Commute P (P.map conj) → Commute X (X.map conj)) := by
  have e : exp (CFC.log P) = P := CFC.exp_log P h.isStrictlyPositive
  have s : (CFC.log P).IsHermitian := IsSelfAdjoint.log
  have c : (CFC.log P).map conj = CFC.log (P.map conj) :=
    (CFC.log_exp _ (s.map conj fun _ => rfl)).symm.trans (congrArg _ ((map_conj_exp _).symm.trans (congrArg (Matrix.map · conj) e)))
  exact ⟨_, s, e, fun h => by rw [c, h], fun h => by rw [c]; exact ((h.cfc_real _).symm.cfc_real _).symm⟩

theorem bar_bar : (X.map conj).map conj = X := by ext; simp
theorem bar_add : (X + P).map conj = X.map conj + P.map conj := by ext; simp
theorem bar_smul (t : ℝ) : (t • X).map conj = t • X.map conj := by ext; simp
theorem herm (h : X.IsHermitian) (t : ℝ) : (exp (t • X))ᴴ = exp (t • X) := by rw [← exp_conjTranspose, conjTranspose_smul, h, star_trivial]

theorem mostow {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g) :
    ∃ r Y : Matrix (Fin N) (Fin N) ℝ, Yᵀ = -Y ∧ ∃ u ∈ unitaryGroup (Fin N) ℂ, exp (aY Y) * u = cY r * g := by
  have pd {g : Matrix (Fin N) (Fin N) ℂ} (h : IsUnit g) : (g * gᴴ).PosDef := .mul_conjTranspose_self _ (vecMul_injective_iff_isUnit.2 h)
  have sand (a g : Matrix (Fin N) (Fin N) ℂ) : a * g * (a * g)ᴴ = a * (g * gᴴ) * aᴴ := by simp only [conjTranspose_mul, mul_assoc]
  have half (X : Matrix (Fin N) (Fin N) ℂ) : exp ((-2⁻¹ : ℝ) • X) * exp X * exp ((-2⁻¹ : ℝ) • X) = 1 := by
    have c := (Commute.refl X).smul_left (-2⁻¹ : ℝ)
    rw [← Matrix.exp_add_of_commute _ _ c, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).add_left c.symm), ← NormedSpace.exp_zero]
    congr 1; module
  obtain ⟨a, ua, ra, h⟩ : ∃ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a ∧ a.map conj = a ∧ a * g * (a * g)ᴴ + (a * g * (a * g)ᴴ).map conj = 1 := by
    obtain ⟨X, s, e, r, -⟩ := exists_log (P := g * gᴴ + (g * gᴴ).map conj) ((pd hg).add (pd hg).conjTranspose.transpose)
    have c : (exp ((-2⁻¹ : ℝ) • X)).map conj = exp ((-2⁻¹ : ℝ) • X) := by rw [map_conj_exp, bar_smul, r (by rw [bar_add, bar_bar, add_comm])]
    exact ⟨_, Matrix.isUnit_exp _, c, by rw [sand, herm s, Matrix.map_mul, Matrix.map_mul, c, ← add_mul, ← mul_add, ← e, half]⟩
  obtain ⟨X, s, e, -, c⟩ := exists_log (pd (ua.mul hg))
  replace c := c (by rw [eq_sub_of_add_eq' h]; exact (Commute.one_right _).sub_right (.refl _))
  have real {A : Matrix (Fin N) (Fin N) ℂ} (h : A.map conj = A) : ∃ r, cY r = A := ⟨A.map Complex.re, Matrix.ext fun i j => Complex.conj_eq_iff_re.1 (congrFun₂ h i j)⟩
  obtain ⟨r, hr⟩ := real (A := exp ((-4⁻¹ : ℝ) • (X + X.map conj)) * a) (by rw [Matrix.map_mul, ra, map_conj_exp, bar_smul, bar_add, bar_bar, add_comm])
  have y : aY (X.map (·.im / 2)) = (4⁻¹ : ℝ) • (X - X.map conj) := by ext; simp [aY, cY, Complex.sub_conj]; ring
  refine ⟨r, X.map (·.im / 2), Matrix.ext fun i j => by simp [← s.apply j i, neg_div], exp ((-2⁻¹ : ℝ) • X) * (a * g),
    by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, sand, herm s, ← e, half], ?_⟩
  rw [hr, y, ← mul_assoc, ← Matrix.exp_add_of_commute _ _ ((((Commute.refl X).sub_left c.symm).smul_left _).smul_right _), mul_assoc]
  congr 2; module

theorem left_inv {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    μ.IsMulLeftInvariant := by
  have a := congrArg Measure.snd (measurePreserving_prod_mul μ μ.inv).map_eq
  have b := congrArg Measure.fst (measurePreserving_mul_prod μ μ.inv).map_eq
  have : IsProbabilityMeasure μ.inv := ⟨by simp⟩
  rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at a
  rw [Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst (by fun_prop)] at b
  rw [b.symm.trans a]; infer_instance
end MostowDecomposition

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem KA3_holds : ArtinGalois.KA.IncreasingWeightHaarBound := fun N l κ pos k gap μ pr ri => by
  have : BorelSpace (orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))
  have : SecondCountableTopology (orthogonalGroup (Fin N) ℝ) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨v, ps, -, sm, eq⟩ := ArtinGalois.EllipticWhittakerLocal.l2d_holds N l pos fun i j h => by have := gap i j h; omega
  refine (ArtinGalois.SymmetricSpacePolarPoints.boundAtPolarPoints_holds N l κ pos k gap μ pr ri).imp fun C H g d => ?_
  obtain ⟨r, Y, y, u, m, e⟩ := MostowDecomposition.mostow g.isUnit
  have d' : ‖(cY r * g.val).det‖ = 1 := by rw [← e, det_mul, norm_mul, norm_det_exp_eq_one, det_unit u m, mul_one]
  have ne : (cY r).det ≠ 0 := fun h => by simp [h] at d'
  have inv : ∫ o, v (orthogonalToComplexMatrix₂ o * cY r * g.val) ∂μ = ∫ o, v (orthogonalToComplexMatrix₂ o * g.val) ∂μ := ArtinGalois.EllipticWhittakerLocal.l2a_holds N l v pos ps sm.continuousOn μ pr ri (MostowDecomposition.left_inv μ) r g
    ((map_ne_zero _).1 (((algebraMap ℝ ℂ).map_det r).trans_ne ne)).isUnit g.det.isUnit
  have ev {g : Matrix (Fin N) (Fin N) ℂ} (h : ‖g.det‖ = 1) (o) := eq (orthogonalToComplexMatrix₂ (N := N) o * g) (by rw [det_mul, norm_mul, norm_det_orthogonal_complexify, h, mul_one])
  simp only [mul_assoc, ev d, ev d'] at inv
  have b : ‖∫ o, ArtinGalois.KA.vec l (orthogonalToComplexMatrix₂ o * (exp (aY Y) * u)) ∂μ‖ ≤ C * ArtinGalois.KA.entrywiseNorm ((exp (aY Y) * u)⁻¹ * (exp (aY Y) * u).map conj) ^ (-(κ : ℝ)) := H Y y u m
  rwa [e, inv, Matrix.map_mul, show (cY r).map conj = cY r by ext; simp [cY], Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ne.isUnit, ← coe_units_inv] at b

end ArtinSoluble.X.Fr

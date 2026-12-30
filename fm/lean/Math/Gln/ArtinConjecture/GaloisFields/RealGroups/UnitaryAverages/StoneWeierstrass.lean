import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.WhittakerOfAverage
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def ent (p : Fin N × Fin N) : C(UnitaryMatrixGroup N, ℂ) :=
  ⟨fun k => (k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2, continuous_subtype_val.matrix_elem p.1 p.2⟩

def unitaryPolynomialStarSubalgebra (N : ℕ) : StarSubalgebra ℂ C(UnitaryMatrixGroup N, ℂ) :=
  { toSubalgebra := Algebra.adjoin ℂ (Set.range (ent (N := N)) ∪ Set.range (fun p => star (ent (N := N) p)))
    star_mem' := by
      show Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ _)
      refine Algebra.adjoin_le ?_
      rintro - (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨p, (star_star _).symm⟩) }

theorem polynomial_of_mem_unitaryPolynomialStarSubalgebra {f : C(UnitaryMatrixGroup N, ℂ)} (hf : f ∈ (unitaryPolynomialStarSubalgebra N).toSubalgebra) : ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial (f : UnitaryMatrixGroup N → ℂ) := by
  unfold ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial
  have : (unitaryPolynomialStarSubalgebra N).toSubalgebra ≤ (Algebra.adjoin ℂ (Set.range (fun p : Fin N × Fin N => fun k : UnitaryMatrixGroup N =>
      (k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2) ∪ Set.range (fun p : Fin N × Fin N => fun k : UnitaryMatrixGroup N =>
      conj ((k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2)))).comap (ContinuousMap.coeFnAlgHom ℂ) := by
    refine Algebra.adjoin_le ?_
    rintro - (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)
  exact this hf

theorem unitaryPolynomialStarSubalgebra_separatesPoints : (unitaryPolynomialStarSubalgebra N).SeparatesPoints := fun x y hxy => by
  have hne : (x : Matrix (Fin N) (Fin N) ℂ) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, j, hij⟩ : ∃ i j, (x : Matrix (Fin N) (Fin N) ℂ) i j ≠ (y : Matrix (Fin N) (Fin N) ℂ) i j := by
    by_contra! h; exact hne (Matrix.ext h)
  exact ⟨_, ⟨ent (i, j), Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩), rfl⟩, hij⟩

theorem exists_unitaryEntryPolynomial_integral_mul_ne_zero (ν : Measure (UnitaryMatrixGroup N)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (Λ : UnitaryMatrixGroup N → ℂ)
    (hΛ : Continuous Λ) (h1 : Λ 1 ≠ 0) :
    ∃ α : UnitaryMatrixGroup N → ℂ, ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial α ∧ Continuous α ∧ ∫ k, α k * Λ k ∂ν ≠ 0 := by
  by_contra! H
  let Lc : C(UnitaryMatrixGroup N, ℂ) := ⟨Λ, hΛ⟩
  have ig : ∀ a : C(UnitaryMatrixGroup N, ℂ), Integrable (fun k => a k * Λ k) ν := fun a =>
    Integrable.of_bound ((a.continuous.mul hΛ).aestronglyMeasurable) (‖a‖ * ‖Lc‖)
      (.of_forall fun k => (norm_mul _ _).le.trans
        (mul_le_mul (a.norm_coe_le_norm k) (Lc.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _)))
  let T : C(UnitaryMatrixGroup N, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∫ k, a k * Λ k ∂ν
      map_add' := fun a b => by
        simp only [ContinuousMap.add_apply, add_mul]; exact integral_add (ig a) (ig b)
      map_smul' := fun c a => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  have Tc : Continuous T := (T.mkContinuous (‖Lc‖ * ν.real Set.univ) fun a =>
    (norm_integral_le_of_norm_le_const (.of_forall fun k => (norm_mul _ _).le.trans
      (mul_le_mul (a.norm_coe_le_norm k) (Lc.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _)))).trans_eq
      (by ring)).continuous
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (unitaryPolynomialStarSubalgebra N) unitaryPolynomialStarSubalgebra_separatesPoints
  have hz : T (star Lc) = 0 :=
    closure_minimal (t := {a | T a = 0}) (fun a ha => H a (polynomial_of_mem_unitaryPolynomialStarSubalgebra ha) a.continuous)
      (isClosed_eq Tc continuous_const) (show star Lc ∈ (unitaryPolynomialStarSubalgebra N).topologicalClosure by rw [top]; trivial)
  have hz2 : ∫ k, ‖Λ k‖ ^ 2 ∂ν = 0 := by
    have e : ∀ k, (star Lc) k * Λ k = ((‖Λ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [ContinuousMap.star_apply]
      show conj (Λ k) * Λ k = _
      rw [Complex.conj_mul']; push_cast; rfl
    have : T (star Lc) = ((∫ k, ‖Λ k‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      show ∫ k, (star Lc) k * Λ k ∂ν = _
      rw [← integral_complex_ofReal]; exact integral_congr_ae (.of_forall e)
    rw [this] at hz; exact_mod_cast hz
  have hg : Continuous (fun k => ‖Λ k‖ ^ 2) := (continuous_norm.comp hΛ).pow 2
  have hgi : Integrable (fun k => ‖Λ k‖ ^ 2) ν :=
    Integrable.of_bound hg.aestronglyMeasurable (‖Lc‖ ^ 2) (.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (Lc.norm_coe_le_norm k) 2)
  have hae := (integral_eq_zero_iff_of_nonneg (fun k => by positivity) hgi).1 hz2
  have : ν.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  have h0 := (Continuous.ae_eq_iff_eq ν hg continuous_const).1 hae
  have := congrFun h0 1
  have h2 : ‖Λ 1‖ ^ 2 = 0 := this
  exact h1 (by simpa using h2)

end ArtinGaloisProofs.UnitaryAverageStoneWeierstrass

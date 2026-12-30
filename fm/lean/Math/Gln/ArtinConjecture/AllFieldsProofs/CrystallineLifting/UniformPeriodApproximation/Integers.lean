import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights

open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge
variable {p : ℕ} [Fact p.Prime] (E : ArtinSoluble.L.PField p)

theorem norm_algebraMap_padicInt (a : ℤ_[p]) : ‖((algebraMap ℤ_[p] E a : E) : PadicAlgCl p)‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E]
  show ‖algebraMap ℚ_[p] (PadicAlgCl p) (a : ℚ_[p])‖ = _
  rw [norm_algebraMap', PadicInt.norm_def]

def UnitBallSubalgebra : Subalgebra ℤ_[p] E where
  carrier := {e | ‖(e : PadicAlgCl p)‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    show ‖((x * y : E) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_mul, norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  add_mem' {x y} hx hy := by
    show ‖((x + y : E) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_add]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le hx hy)
  algebraMap_mem' a := (norm_algebraMap_padicInt E a).trans_le (PadicInt.norm_le_one a)

theorem mem_ringOfIntegers_iff_norm_le_one {e : E} : e ∈ UnitBallSubalgebra E ↔ ‖(e : PadicAlgCl p)‖ ≤ 1 := Iff.rfl

theorem exists_pow_mem (e : E) : ∃ k : ℕ, ((p : E) ^ k * e) ∈ UnitBallSubalgebra E := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (‖(e : PadicAlgCl p)‖ + 1)⁻¹ by positivity)
    (show ‖(p : PadicAlgCl p)‖ < 1 by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
      exact Padic.norm_p_lt_one)
  refine ⟨k, (mem_ringOfIntegers_iff_norm_le_one E).2 ?_⟩
  push_cast
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]; linarith [norm_nonneg (e : PadicAlgCl p)]

variable [FiniteDimensional ℚ_[p] E]

theorem integers_module_finite : Module.Finite ℤ_[p] (UnitBallSubalgebra E) := by
  let b := Module.finBasis ℚ_[p] E
  let L := b.equivFun.toLinearMap.toContinuousLinearMap
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (‖L‖ + 1)⁻¹ by positivity) (Padic.norm_p_lt_one (p := p))
  have key : ∀ (o : UnitBallSubalgebra E) i, ‖(p : ℚ_[p]) ^ k * b.repr (o : E) i‖ ≤ 1 := fun o i => by
    rw [norm_mul, norm_pow]
    have h1 : ‖b.repr (o : E) i‖ ≤ ‖L‖ :=
      (norm_le_pi_norm (L (o : E)) i).trans ((L.le_opNorm (o : E)).trans
        (mul_le_of_le_one_right (norm_nonneg L) ((mem_ringOfIntegers_iff_norm_le_one E).1 o.2)))
    refine (mul_le_mul hk.le h1 (norm_nonneg _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  let f : UnitBallSubalgebra E →ₗ[ℤ_[p]] (Fin (Module.finrank ℚ_[p] E) → ℤ_[p]) :=
    { toFun := fun o i => ⟨_, key o i⟩
      map_add' := fun o o' => funext fun i => Subtype.ext (by
        show _ = (p : ℚ_[p]) ^ k * b.repr (o : E) i + (p : ℚ_[p]) ^ k * b.repr (o' : E) i
        simp only [Subalgebra.coe_add, map_add, Finsupp.coe_add, Pi.add_apply]
        ring)
      map_smul' := fun a o => funext fun i => Subtype.ext (by
        have : ((a • o : UnitBallSubalgebra E) : E) = (a : ℚ_[p]) • (o : E) := (IsScalarTower.algebraMap_smul ℚ_[p] a (o : E)).symm
        show _ = (a : ℚ_[p]) * ((p : ℚ_[p]) ^ k * b.repr (o : E) i)
        simp only [this, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring) }
  refine Module.Finite.of_injective f fun o o' h => Subtype.ext (b.repr.injective (Finsupp.ext fun i => ?_))
  exact mul_left_cancel₀ (pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    (congrArg Subtype.val (congrFun h i))

theorem integers_module_free : Module.Free ℤ_[p] (UnitBallSubalgebra E) := by
  have := integers_module_finite E
  have : Module.IsTorsionFree ℤ_[p] (UnitBallSubalgebra E) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a o h => ?_
    have h1 := congrArg Subtype.val h
    rw [Subalgebra.coe_smul, Subalgebra.coe_zero, Algebra.smul_def, mul_eq_zero] at h1
    refine h1.imp (fun h2 => ?_) fun h2 => Subtype.ext h2
    have := norm_algebraMap_padicInt E a
    rw [h2] at this
    simpa using this.symm
  exact Module.free_of_finite_type_torsion_free'

theorem exists_basis_integers : ∃ d, Nonempty (Module.Basis (Fin d) ℤ_[p] (UnitBallSubalgebra E)) := by
  have := integers_module_finite E
  have := integers_module_free E
  exact ⟨_, ⟨Module.finBasis ℤ_[p] (UnitBallSubalgebra E)⟩⟩

theorem exists_unit_coord {κ : Type} [Fintype κ] (b : Module.Basis κ ℤ_[p] (UnitBallSubalgebra E)) :
    ∃ i, IsUnit (b.repr 1 i) := by
  by_contra h
  push Not at h
  have h1 : ∀ i, (p : ℤ_[p]) ∣ b.repr 1 i := fun i => by
    rw [← PadicInt.norm_lt_one_iff_dvd]; exact PadicInt.mem_nonunits.1 (h i)
  choose c hc using h1
  have h2 : (1 : UnitBallSubalgebra E) = (p : ℤ_[p]) • ∑ i, c i • b i := by
    rw [Finset.smul_sum]
    conv_lhs => rw [← b.sum_repr 1]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_smul]
  have h3 : ‖(((1 : UnitBallSubalgebra E) : E) : PadicAlgCl p)‖ =
      ‖((algebraMap ℤ_[p] E p * ((∑ i, c i • b i : UnitBallSubalgebra E) : E) : E) : PadicAlgCl p)‖ := by
    rw [← Algebra.smul_def, ← Subalgebra.coe_smul, ← h2]
  rw [IntermediateField.coe_mul, norm_mul, norm_algebraMap_padicInt, PadicInt.norm_p] at h3
  have h4 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h5 : (p : ℝ)⁻¹ * ‖(((∑ i, c i • b i : UnitBallSubalgebra E) : E) : PadicAlgCl p)‖ ≤ (p : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (∑ i, c i • b i : UnitBallSubalgebra E).2
  have h6 : ‖(((1 : UnitBallSubalgebra E) : E) : PadicAlgCl p)‖ = 1 := by simp
  linarith

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation

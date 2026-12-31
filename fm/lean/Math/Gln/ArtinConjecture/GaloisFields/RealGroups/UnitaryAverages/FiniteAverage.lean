import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.SmoothAverage
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_avg2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def Gen (N : ℕ) : Set (UnitaryMatrixGroup₃ N → ℂ) :=
  (Set.range (fun p : Fin N × Fin N => fun k : Matrix.unitaryGroup (Fin N) ℂ =>
      (k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2) ∪
    Set.range (fun p : Fin N × Fin N => fun k : Matrix.unitaryGroup (Fin N) ℂ =>
      conj ((k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2))) ∪ {1}

def L1 (N : ℕ) : Submodule ℂ (UnitaryMatrixGroup₃ N → ℂ) := Submodule.span ℂ (Gen N)

lemma one_mem_L1 (N : ℕ) : (1 : UnitaryMatrixGroup₃ N → ℂ) ∈ L1 N := Submodule.subset_span (Or.inr rfl)

lemma one_mem_pow (N : ℕ) : ∀ n : ℕ, (1 : UnitaryMatrixGroup₃ N → ℂ) ∈ L1 N ^ n
  | 0 => by rw [pow_zero]; exact Submodule.one_le.1 le_rfl
  | n + 1 => by rw [pow_succ]; simpa using Submodule.mul_mem_mul (one_mem_pow N n) (one_mem_L1 N)

lemma mem_pow_add {N : ℕ} {a : ℕ} (b : ℕ) {x : UnitaryMatrixGroup₃ N → ℂ} (hx : x ∈ L1 N ^ a) : x ∈ L1 N ^ (a + b) := by
  rw [pow_add]; simpa using Submodule.mul_mem_mul hx (one_mem_pow N b)

lemma poly_mem_pow {N : ℕ} {α : UnitaryMatrixGroup₃ N → ℂ} (hα : ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial α) : ∃ d : ℕ, α ∈ L1 N ^ d := by
  unfold ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial at hα
  induction hα using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact Submodule.subset_span (Or.inl hx)⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, add_mem (mem_pow_add b ha) (by rw [add_comm]; exact mem_pow_add a hb)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [pow_add]; exact Submodule.mul_mem_mul ha hb⟩

def contSub (N : ℕ) : Subalgebra ℂ (UnitaryMatrixGroup₃ N → ℂ) where
  carrier := {f | Continuous f}
  mul_mem' ha hb := Continuous.mul ha hb
  add_mem' ha hb := Continuous.add ha hb
  algebraMap_mem' _ := continuous_const

lemma L1_le_cont (N : ℕ) : L1 N ≤ Subalgebra.toSubmodule (contSub N) := by
  refine Submodule.span_le.2 ?_
  rintro f ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl)
  · show Continuous _
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val)
  · show Continuous _
    exact Complex.continuous_conj.comp
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val))
  · exact (contSub N).one_mem

lemma pow_le_cont (N : ℕ) : ∀ n : ℕ, L1 N ^ n ≤ Subalgebra.toSubmodule (contSub N)
  | 0 => by rw [pow_zero]; exact Submodule.one_le.2 (contSub N).one_mem
  | n + 1 => by
    rw [pow_succ]
    exact Submodule.mul_le.2 fun a ha b hb => (contSub N).mul_mem (pow_le_cont N n ha) (L1_le_cont N hb)

lemma cont_of_mem {N d : ℕ} {β : UnitaryMatrixGroup₃ N → ℂ} (h : β ∈ L1 N ^ d) : Continuous β := pow_le_cont N d h

def trAlg {N : ℕ} (k₀ : UnitaryMatrixGroup₃ N) : (UnitaryMatrixGroup₃ N → ℂ) →ₐ[ℂ] (UnitaryMatrixGroup₃ N → ℂ) where
  toFun f := fun k => f (k₀⁻¹ * k)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma coe_mul_unitaryGroup {N : ℕ} (a b : UnitaryMatrixGroup₃ N) :
    ((a * b : UnitaryMatrixGroup₃ N) : Matrix (Fin N) (Fin N) ℂ) = (a : Matrix (Fin N) (Fin N) ℂ) * (b : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

lemma map_L1_le {N : ℕ} (k₀ : UnitaryMatrixGroup₃ N) : Submodule.map (trAlg k₀).toLinearMap (L1 N) ≤ L1 N := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro f ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_comap]
  · have h : (trAlg k₀).toLinearMap (fun k : UnitaryMatrixGroup₃ N => (k : Matrix (Fin N) (Fin N) ℂ) i j) =
        ∑ l : Fin N, ((k₀⁻¹ : UnitaryMatrixGroup₃ N) : Matrix (Fin N) (Fin N) ℂ) i l •
          (fun k : UnitaryMatrixGroup₃ N => (k : Matrix (Fin N) (Fin N) ℂ) l j) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      show ((k₀⁻¹ * k : UnitaryMatrixGroup₃ N) : Matrix (Fin N) (Fin N) ℂ) i j = _
      rw [coe_mul_unitaryGroup, Matrix.mul_apply]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨(l, j), rfl⟩)))
  · have h : (trAlg k₀).toLinearMap (fun k : UnitaryMatrixGroup₃ N => conj ((k : Matrix (Fin N) (Fin N) ℂ) i j)) =
        ∑ l : Fin N, conj (((k₀⁻¹ : UnitaryMatrixGroup₃ N) : Matrix (Fin N) (Fin N) ℂ) i l) •
          (fun k : UnitaryMatrixGroup₃ N => conj ((k : Matrix (Fin N) (Fin N) ℂ) l j)) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      show conj (((k₀⁻¹ * k : UnitaryMatrixGroup₃ N) : Matrix (Fin N) (Fin N) ℂ) i j) = _
      rw [coe_mul_unitaryGroup, Matrix.mul_apply, map_sum]
      simp only [map_mul]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨(l, j), rfl⟩)))
  · rw [AlgHom.toLinearMap_apply, map_one]
    exact one_mem_L1 N

lemma pow_map_le {N : ℕ} (k₀ : UnitaryMatrixGroup₃ N) (n : ℕ) :
    Submodule.map (trAlg k₀).toLinearMap (L1 N ^ n) ≤ L1 N ^ n := by
  rw [Submodule.map_pow]
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (ih ha) (map_L1_le k₀ hb)

lemma integ {N : ℕ} (ν : Measure (UnitaryMatrixGroup₃ N)) [IsFiniteMeasure ν] (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hvc : ContinuousOn v {g | IsUnit g.det}) (hv0 : ∀ g, ¬ IsUnit g.det → v g = 0)
    {β : UnitaryMatrixGroup₃ N → ℂ} (hβ : Continuous β) (g : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun k : UnitaryMatrixGroup₃ N => v (g * (k : Matrix (Fin N) (Fin N) ℂ)) * β k) ν := by
  have hsc : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    exact (inferInstance : SecondCountableTopology (Fin N → Fin N → ℂ))
  by_cases hg : IsUnit g.det
  · have hc : Continuous fun k : UnitaryMatrixGroup₃ N => v (g * (k : Matrix (Fin N) (Fin N) ℂ)) :=
      hvc.comp_continuous (by exact continuous_const.matrix_mul continuous_subtype_val)
        (fun k => isUnit_det_mul_unitaryGroup hg k)
    have hsc' := @TopologicalSpace.Subtype.secondCountableTopology _ _
      (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) hsc
    exact integrable_of_cont (by exact compactSpace_unitaryGroup N) (by exact (borelSpace_unitaryGroup N).opensMeasurable)
      (by exact hsc') ν (hc.mul hβ)
  · have h0 : (fun k : UnitaryMatrixGroup₃ N => v (g * (k : Matrix (Fin N) (Fin N) ℂ)) * β k) = fun _ => 0 := by
      funext k
      rw [hv0 _ (not_isUnit_det_mul_unitaryGroup hg k), zero_mul]
    rw [h0]
    exact integrable_zero _ _ _

def PolynomialAveragingMap {N : ℕ} (ν : Measure (UnitaryMatrixGroup₃ N)) [IsFiniteMeasure ν] (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hvc : ContinuousOn v {g | IsUnit g.det}) (hv0 : ∀ g, ¬ IsUnit g.det → v g = 0) (d : ℕ) :
    ↥(L1 N ^ d) →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ → ℂ) where
  toFun β := fun g => ∫ k, v (g * (k : Matrix (Fin N) (Fin N) ℂ)) * (β : UnitaryMatrixGroup₃ N → ℂ) k ∂ν
  map_add' β γ := by
    funext g
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integ ν v hvc hv0 (cont_of_mem β.2) g) (integ ν v hvc hv0 (cont_of_mem γ.2) g)
  map_smul' c β := by
    funext g
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext k
    ring

lemma unitaryFinite_average {N : ℕ} (ν : Measure (UnitaryMatrixGroup₃ N)) [IsProbabilityMeasure ν] (hL : ν.IsMulLeftInvariant)
    (α : UnitaryMatrixGroup₃ N → ℂ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (hα : ArtinGalois.EllipticWhittakerLocal.IsUnitaryEntryPolynomial α)
    (hvc : ContinuousOn v {g | IsUnit g.det}) (hv0 : ∀ g, ¬ IsUnit g.det → v g = 0) :
    ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite (ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage ν α v) := by
  obtain ⟨d, hd⟩ := poly_mem_pow hα
  unfold ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite
  have hle : Submodule.span ℂ {f : Matrix (Fin N) (Fin N) ℂ → ℂ |
      ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f = fun g => ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage ν α v (g * k)} ≤
      LinearMap.range (PolynomialAveragingMap ν v hvc hv0 d) := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨k, hk, rfl⟩
    let k₀ : UnitaryMatrixGroup₃ N := ⟨k, hk⟩
    refine ⟨⟨trAlg k₀ α, pow_map_le k₀ d (Submodule.mem_map_of_mem hd)⟩, ?_⟩
    funext g
    show ∫ k', v (g * (k' : Matrix (Fin N) (Fin N) ℂ)) * α (k₀⁻¹ * k') ∂ν =
      ∫ k', v (g * k * (k' : Matrix (Fin N) (Fin N) ℂ)) * α k' ∂ν
    rw [← integral_mul_left_eq_self (fun k' : UnitaryMatrixGroup₃ N => v (g * (k' : Matrix (Fin N) (Fin N) ℂ)) * α (k₀⁻¹ * k')) k₀]
    congr 1
    funext k'
    simp only [coe_mul_unitaryGroup, inv_mul_cancel_left]
    rw [mul_assoc]
  have hfin : FiniteDimensional ℂ ↥(L1 N ^ d) := Module.Finite.iff_fg.2
    ((Submodule.fg_span (((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_singleton 1))).pow d)
  exact Submodule.finiteDimensional_of_le hle

end ArtinGaloisProofs.a5x_avg2

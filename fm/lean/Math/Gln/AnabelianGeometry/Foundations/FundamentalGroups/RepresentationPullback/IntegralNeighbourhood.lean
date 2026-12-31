import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def padicIntAlgebraOfPadicAlgebra (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    Algebra ℤ_[l] E :=
  ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom).toAlgebra

attribute [local instance] padicIntAlgebraOfPadicAlgebra

theorem isScalarTower_padicInt_padic₂ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    IsScalarTower ℤ_[l] ℚ_[l] E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] isScalarTower_padicInt_padic₂

theorem inPrimeSqIntegralClosure_iff {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (y : E) : HE.InPrimeSqIntegralClosure l y ↔ IsIntegral ℤ_[l] (y / (l : E) ^ 2) := by
  unfold HE.InPrimeSqIntegralClosure IsIntegral RingHom.IsIntegralElem
  simp only [Polynomial.eval_map]
  rfl

theorem eq_zero_of_forall_isIntegral_div_pow {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] (y : E) (h : ∀ m : ℕ, IsIntegral ℤ_[l] (y / (l : E) ^ m)) :
    y = 0 := by
  by_contra hy
  have halg : IsAlgebraic ℤ_[l] y⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] E).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨a, ha0, hai⟩ := halg.exists_integral_multiple
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ha : 0 < ‖(a : ℚ_[l])‖ := by
    rw [norm_pos_iff]; simpa using ha0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖(a : ℚ_[l])‖)⁻¹ hl1
  have hint : IsIntegral ℤ_[l] (algebraMap ℚ_[l] E ((a : ℚ_[l]) / (l : ℚ_[l]) ^ m)) := by
    have e : y / (l : E) ^ m * a • y⁻¹ = algebraMap ℚ_[l] E ((a : ℚ_[l]) / (l : ℚ_[l]) ^ m) := by
      rw [Algebra.smul_def]
      change _ * (algebraMap ℚ_[l] E (a : ℚ_[l]) * y⁻¹) = _
      rw [map_div₀, map_pow, map_natCast]
      field_simp
    rw [← e]; exact (h m).mul hai
  have hq : IsIntegral ℤ_[l] ((a : ℚ_[l]) / (l : ℚ_[l]) ^ m) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ_[l] ℚ_[l] E)
      (algebraMap ℚ_[l] E).injective).mp hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hle : ‖((a : ℚ_[l]) / (l : ℚ_[l]) ^ m)‖ ≤ 1 := by
    rw [← hr, PadicInt.algebraMap_apply]; exact PadicInt.norm_le_one r
  rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at hle
  have : (‖(a : ℚ_[l])‖)⁻¹ * (‖(a : ℚ_[l])‖ * (l : ℝ) ^ m) < (‖(a : ℚ_[l])‖)⁻¹ * (‖(a : ℚ_[l])‖ * (l : ℝ) ^ m) := by
    calc _ ≤ (‖(a : ℚ_[l])‖)⁻¹ * 1 := by gcongr
      _ = (‖(a : ℚ_[l])‖)⁻¹ := mul_one _
      _ < (l : ℝ) ^ m := hm
      _ = _ := by field_simp
  exact lt_irrefl _ this

theorem setOf_isIntegral_padicInt_mem_nhds_zero {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] :
    {y : E | IsIntegral ℤ_[l] y} ∈ nhds (0 : E) := by
  let b := Module.finBasis ℚ_[l] E
  have hex : ∀ i, ∃ a : ℤ_[l], a ≠ 0 ∧ IsIntegral ℤ_[l] (a • b i) := fun i =>
    ((IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] E).mpr
      (Algebra.IsAlgebraic.isAlgebraic (b i))).exists_integral_multiple
  choose a ha0 hai using hex
  let v : Fin (Module.finrank ℚ_[l] E) → E := fun i => a i • b i
  let f : (Fin (Module.finrank ℚ_[l] E) → ℚ_[l]) →ₗ[ℚ_[l]] E := Fintype.linearCombination ℚ_[l] v
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun i => b.repr y i / (a i : ℚ_[l]), ?_⟩
    simp only [f, Fintype.linearCombination_apply]
    conv_rhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (a i : ℚ_[l]) ≠ 0 := by simpa using ha0 i
    simp only [v]
    rw [← algebraMap_smul ℚ_[l] (a i) (b i), smul_smul, PadicInt.algebraMap_apply,
      div_mul_cancel₀ _ this]
  have hopen : IsOpenMap f := IsModuleTopology.isOpenMap_of_surjective hsurj
  have hT : Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℚ_[l]) 1) ∈
      nhds (0 : Fin (Module.finrank ℚ_[l] E) → ℚ_[l]) :=
    set_pi_mem_nhds Set.finite_univ fun i _ => Metric.closedBall_mem_nhds 0 one_pos
  have h1 := hopen.image_mem_nhds hT
  rw [map_zero] at h1
  refine Filter.mem_of_superset h1 ?_
  rintro _ ⟨c, hc, rfl⟩
  simp only [f, Fintype.linearCombination_apply]
  refine (integralClosure ℤ_[l] E).sum_mem fun i _ => ?_
  have hci : ‖c i‖ ≤ 1 := by simpa using hc i (Set.mem_univ _)
  let r : ℤ_[l] := ⟨c i, hci⟩
  have : c i • v i = r • v i := algebraMap_smul ℚ_[l] r (v i)
  rw [this]
  exact (integralClosure ℤ_[l] E).smul_mem (hai i) _

end G
end PadicSections

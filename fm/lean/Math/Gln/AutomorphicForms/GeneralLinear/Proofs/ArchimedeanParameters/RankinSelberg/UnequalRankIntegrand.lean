import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.UnequalRankEulerFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel th_meas th_inv th_bd hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm mul_comm_of_components_eq_one)

open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (NK_unipotent_mul_iff)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

def FinitePartStabiliserSet (F : G k m → ℂ) : Set (G k m) := {z | glInfiniteComponent z = 1 ∧ (∀ u, NK u z) ∧ ∀ x, F (jE x * z) = F (jE x)}

theorem om1 (F : G k m → ℂ) : ∀ z ∈ FinitePartStabiliserSet F, glInfiniteComponent z = 1 ∧ ∀ v, NK v z := fun _ hz => ⟨hz.1, hz.2.1⟩

theorem om2 (hm : St_mat) (C : AdelicGLComponentProperties k m) (F : G k m → ℂ) (hF : IsInvariantUnipotentTrivialColumns 0 F) (y z : G k m) (hy : Uni y) (hy1 : glInfiniteComponent y = 1) : y * z ∈ FinitePartStabiliserSet F ↔ z ∈ FinitePartStabiliserSet F := by
  have e : ∀ x, F (jE x * (y * z)) = F (jE x * z) := fun x => by
    rw [← mul_assoc, mul_comm_of_components_eq_one C (jE x) y (Or.inr hy1) (fun v => Or.inl ((C.jE x).2 v)), mul_assoc]
    exact hF y _ (((hm _ m).z0 y).2.1.1 hy)
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [map_mul, hy1, one_mul]
  simp_rw [e, NK_unipotent_mul_iff hm _ y z hy]

theorem om3 (F : G k m → ℂ) (M : (Ad k)ˣ) (hF : ∀ g σ, Near Set.univ 0 M σ → F (g * σ) = F g) (z σ : G k m) (hσ : Near Set.univ 0 M σ) : z * σ ∈ FinitePartStabiliserSet F ↔ z ∈ FinitePartStabiliserSet F := by
  have e : ∀ x, F (jE x * (z * σ)) = F (jE x * z) := fun x => by rw [← mul_assoc]; exact hF _ σ hσ
  have e2 : ∀ u, NK u (z * σ) ↔ NK u z := fun u => by
    unfold NK
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [map_mul, ← mul_assoc]
    exact Subgroup.mul_mem_cancel_right _ (hσ.2.2 u).1
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [map_mul, infinite_component_eq_one_of_near_zero hσ, mul_one]
  simp_rw [e, e2]

theorem om4 (F : G k m → ℂ) : (1 : G k m) ∈ FinitePartStabiliserSet F :=
  ⟨map_one _, fun u => ⟨1, GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart.uni_one, by rw [map_one, mul_one]; exact one_mem _⟩, fun x => by rw [mul_one]⟩

theorem supp (C : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (F F₀ : G k m → ℂ) (h1 : ∀ x, F (jE x) = F₀ (jE x))
    (h3 : ∀ z : G k m, glInfiniteComponent z = 1 → (∀ u ∉ S, NK u z) → (∃ x, F (jE x * z) ≠ 0) → (∀ u, NK u z) ∧ ∀ x, F (jE x * z) = F₀ (jE x))
    (g : G k m) (hg : F g ≠ 0) (hN : ∀ v ∉ S, NK v g) : ∃ (y : G k m) (x : GL (Fin m) (EE k)) (z : G k m), Uni y ∧ z ∈ FinitePartStabiliserSet F ∧ g = y * jE x * z := by
  have hz1 : glInfiniteComponent ((jE (glInfiniteComponent g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, (C.jE _).1, inv_mul_cancel]
  obtain ⟨a, b⟩ := h3 ((jE (glInfiniteComponent g))⁻¹ * g) hz1 (fun u hu => by
    obtain ⟨y, hy, hk⟩ := hN u hu
    exact ⟨y, hy, by rw [map_mul, map_inv, (C.jE _).2 u, inv_one, one_mul]; exact hk⟩) ⟨glInfiniteComponent g, by rw [mul_inv_cancel_left]; exact hg⟩
  exact ⟨1, glInfiniteComponent g, _, GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart.uni_one, ⟨hz1, a, fun x => by rw [b x, h1 x]⟩, by rw [one_mul, mul_inv_cancel_left]⟩

theorem invariant_unequal_rank_integrand (hpsi : St_psi) (hm : St_mat) (h3 : CoefficientColumnMeanZero) (hP : ProductOfCoefficientTowers) (hh : MirabolicExpansion.St_half) (h : m ≤ n) (h0 : 0 < m) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (hw : IsCuspidalFunction₂ w) (hφ : IsCuspidalFunction₂ φ') :
    Measurable (fun g => cutoffCoefficient h w (fun _ => 1) (fun _ => True) 0 g * co (-1) 0 φ' g) ∧ IsInvariantUnipotentTrivialColumns 0 (fun g => cutoffCoefficient h w (fun _ => 1) (fun _ => True) 0 g * co (-1) 0 φ' g) ∧
      IsInvariantUnipotentTrivialColumns 0 (fun g => ‖cutoffCoefficient h w (fun _ => 1) (fun _ => True) 0 g‖) := by
  have hT := tower_of_cuspidal hm h3 hP hh h w φ' hw hφ
  have hz : ∀ y : G k m, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => (((hm (Ad k) m).z0 y).2.2.1).1 ((((hm (Ad k) m).z0 y).2.1).2 hy)
  have a := hT.meas 0 h0
  have b := hT.invariantZ 0 h0
  rw [AA_one_eq_mul_coeff] at a b
  refine ⟨a, fun y g hy => b y g (hz y hy), fun y g hy => ?_⟩
  show ‖cutoffCoefficient h w _ _ 0 (y * g)‖ = ‖cutoffCoefficient h w _ _ 0 g‖
  rw [aW_one_eq_coeff_upper_left, aW_one_eq_coeff_upper_left]
  have := (half_coefficients_cusp_upperBlock hh h w hw).unipotentEquivariant 0 h0 y g (hz y hy)
  rw [this, norm_mul, (hpsi k).2.1, one_mul]

section
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
theorem val (hm : St_mat) (hc : St_cmp) (A : UniformInfinitePlaces k 𝕜 ι) (h : m ≤ n) (v : AdelicBoundedContinuous k n) (v' : AdelicBoundedContinuous k m) κ κ' W W' (hF : WhittakerFactorsAtInfinity A 1 v κ W) (hF' : WhittakerFactorsAtInfinity A (-1) v' κ' W')
    (x : GL (Fin m) (EE k)) : co 1 0 v (up h (jE x)) = κ 1 * ∏ i, W i (up h (A.gI i x)) ∧ co (-1) 0 v' (jE x) = κ' 1 * ∏ i, W' i (A.gI i x) := by
  have a := hF.2 1 (up h x) (map_one _)
  have b := hF'.2 1 x (map_one _)
  simp only [one_mul, Int.cast_one, Int.cast_neg, place_component_upper_left_embedding hm] at a b
  rw [upper_left_embedding_arch_embedding hm (hc k m) (hc k n)]
  exact ⟨a, b⟩
end

end GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue

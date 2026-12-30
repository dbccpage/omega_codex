import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.FinitePartDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69
open GeneralLinearForms.Proofs₂.OpenFinitePart GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem tower [AdeleTopologyProperties k] (hm : St_mat) (hb : AdeleComponentProperties k) (hpsi : St_psi) (hco1 : St_co1) (hco3 : CoefficientColumnMeanZero) (hhalf : St_half) (htowP : ProductOfCoefficientTowers) (pos : 0 < n)
    (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (v v' : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (hr : Continuous r) (Mc : (Ad k)ˣ) (hTv : IsInvariantRationalUnipotentFromRow n (T v)) (hv' : IsCuspidalFunction₂ v') :
    Tow (fun p g => cutoffCoefficient le_rfl (T v) r (cut Mc) p g * co (-1) p v' g) ∧ IsInvariantUnipotentTrivialColumns 0 (fun g => cutoffCoefficient le_rfl (T v) r (cut Mc) 0 g * co (-1) 0 v' g) ∧
      IsInvariantUnipotentTrivialColumns 0 (fun g => ‖cutoffCoefficient le_rfl (T v) r (cut Mc) 0 g‖) := by
  have hq : ∀ x, IsInvariantRationalUnipotentFromRow n (CutoffVectorFunction T v r Mc x) := fun x γ g hγ => by
    unfold CutoffVectorFunction
    split_ifs
    · rw [map_smul]
      show r (pinf ∘ x) • T v (rat γ * g) = r (pinf ∘ x) • T v g
      rw [hTv γ g hγ]
    · rfl
  have e : (fun (p : ℕ) (g : G k n) => co 1 p (CutoffVectorFunction T v r Mc (lastRow₄ g)) g) = cutoffCoefficient le_rfl (T v) r (cut Mc) := by
    funext p g; exact co_Ph_eq_aW hm (hco1 k n 1) T v r Mc p g
  have hHa : Half 1 (cutoffCoefficient le_rfl (T v) r (cut Mc)) := by
    have := hhalf k n n le_rfl 1 (CutoffVectorFunction T v r Mc) (continuous_Ph_level hb T v r hr Mc) hq
    simp only [(hm _ n).reductionTheoryField1.1] at this
    rwa [e] at this
  have hHb : Half (-1) fun (p : ℕ) (g : G k n) => co (-1) p v' g := by
    have := hhalf k n n le_rfl (-1) (fun _ => v') continuous_const (fun _ => hv'.1)
    simpa only [(hm _ n).reductionTheoryField1.1] using this
  have hTow := htowP k n _ _ hHa hHb fun p hp hp0 g => hco3 k n (-1) v' hv' p g hp0 hp
  have hz0 : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => ((hm _ n).z0 y).2.2.1.1 (((hm _ n).z0 y).2.1.2 hy)
  refine ⟨hTow, fun y g hy => hTow.invariantZ 0 pos y g (hz0 y hy), fun y g hy => ?_⟩
  show ‖cutoffCoefficient le_rfl (T v) r (cut Mc) 0 (y * g)‖ = ‖cutoffCoefficient le_rfl (T v) r (cut Mc) 0 g‖
  rw [hHa.unipotentEquivariant 0 pos y g (hz0 y hy), norm_mul, (hpsi k).2.1, one_mul]

theorem NK_mul_of_mem_integral (v : Pl k) (z σ : G k n) (hσ : gv v σ ∈ KO v n) (h : NK v z) : NK v (z * σ) := by
  obtain ⟨y, hy, hk⟩ := h
  exact ⟨y, hy, by rw [map_mul, ← mul_assoc]; exact mul_mem hk hσ⟩

def Om' (Hf : G k n → ℂ) (V : GL (Fin n) (EE k) → ℂ) : Set (G k n) := {z | glInfiniteComponent z = 1 ∧ (∀ u, NK u z) ∧ ∀ x, Hf (jE x * z) = V x}

theorem omega (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hm : St_mat) (Hf : G k n → ℂ) (V : GL (Fin n) (EE k) → ℂ) (Me : (Ad k)ˣ) (S : Finset (Pl k))
    (hZ : IsInvariantUnipotentTrivialColumns 0 Hf) (o1 : ∀ x, Hf (jE x) = V x) (o2 : ∀ g σ, Near Set.univ 0 Me σ → Hf (g * σ) = Hf g)
    (o3 : ∀ z : G k n, glInfiniteComponent z = 1 → (∀ u ∉ S, NK u z) → (∃ x, Hf (jE x * z) ≠ 0) → (∀ u, NK u z) ∧ ∀ x, Hf (jE x * z) = V x) :
    (∀ z ∈ Om' Hf V, glInfiniteComponent z = 1 ∧ ∀ v, NK v z) ∧ (∀ y z : G k n, Uni y → glInfiniteComponent y = 1 → (y * z ∈ Om' Hf V ↔ z ∈ Om' Hf V)) ∧
    (∀ z σ : G k n, Near Set.univ 0 Me σ → (z * σ ∈ Om' Hf V ↔ z ∈ Om' Hf V)) ∧ (1 : G k n) ∈ Om' Hf V ∧
    ∀ g, Hf g ≠ 0 → (∀ v ∉ S, NK v g) → ∃ (y : G k n) (x : GL (Fin n) (EE k)) (z : G k n), Uni y ∧ z ∈ Om' Hf V ∧ g = y * jE x * z := by
  refine ⟨fun z hz => ⟨hz.1, hz.2.1⟩, fun y z hy hy1 => ?_, fun z σ hσ => ?_, ?_, fun g hg hnk => ?_⟩
  · have e : ∀ x, Hf (jE x * (y * z)) = Hf (jE x * z) := fun x => by
      rw [← mul_assoc, arch_embedding_comm_of_infinite_part_eq_one hc x y hy1, mul_assoc]
      exact hZ y _ (((hm _ n).z0 y).2.1.1 hy)
    unfold Om'
    simp only [Set.mem_ofPred_eq, map_mul, hy1, one_mul, e, NK_unipotent_mul_iff hm _ y z hy]
  · have e : ∀ x, Hf (jE x * (z * σ)) = Hf (jE x * z) := fun x => by rw [← mul_assoc]; exact o2 _ σ hσ
    have e2 : ∀ u, NK u (z * σ) ↔ NK u z := fun u => ⟨fun h => by
      have := NK_mul_of_mem_integral u (z * σ) σ⁻¹ (by rw [map_inv]; exact inv_mem (hσ.2.2 u).1) h
      rwa [mul_inv_cancel_right] at this, NK_mul_of_mem_integral u z σ (hσ.2.2 u).1⟩
    unfold Om'
    simp only [Set.mem_ofPred_eq, map_mul, GeneralLinearForms.Proofs₂.NearIdentityTestVectors.infinite_component_eq_one_of_near_zero hσ, mul_one, e, e2]
  · exact ⟨map_one _, fun u => ⟨1, GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.uni_one, by simp [one_mem]⟩, fun x => by rw [mul_one]; exact o1 x⟩
  · have h3 := o3 (fin g) (ginf_fin_eq_one hc g) (fun u hu => by
      obtain ⟨y, hy, hk⟩ := hnk u hu
      exact ⟨y, hy, by rw [gv_fin_eq hc]; exact hk⟩) ⟨glInfiniteComponent g, by rw [← eq_fin g]; exact hg⟩
    exact ⟨1, glInfiniteComponent g, fin g, GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.uni_one, ⟨ginf_fin_eq_one hc g, h3.1, h3.2⟩, by rw [one_mul]; exact eq_fin g⟩

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral

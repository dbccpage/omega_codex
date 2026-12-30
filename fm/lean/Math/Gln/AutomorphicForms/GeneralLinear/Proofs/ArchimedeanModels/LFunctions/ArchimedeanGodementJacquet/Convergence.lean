import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ZetaDerivatives

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetIntegralLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.UnitarityCentralCharacter (gI_jI_eq_ite)

theorem ig0 {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {n : ℕ} (μ : Measure 𝕜) : GeneralLinearIntegral (n := n) μ (fun _ => 0) = 0 := by
  have : ∀ x : Mx n 𝕜, ex0 (fun _ : GL (Fin n) 𝕜 => (0 : ℂ)) x = 0 := fun x => by unfold ex0; split_ifs <;> rfl
  simp [GeneralLinearIntegral, this]

theorem groupIntegral_mul_const₂ {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {n : ℕ} (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  have : ∀ x : Mx n 𝕜, ex0 (fun y => F y * c) x = ex0 F x * c := fun x => by unfold ex0; split_ifs <;> simp
  unfold GeneralLinearIntegral
  simp only [this, mul_div_right_comm]
  exact integral_mul_const _ _

theorem main : ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanRankinSelberg.PrincipalSeriesWeakEquation₂ → ArchimedeanParameters.St_nz → KernelOperatorStatement → St_fkG → WhittakerCoefficientCommutesWithKernel → ModelWhittakerGodementJacquet := by
  intro hkl hggI hnz hfk hfkG hadU k _ _ _ _ 𝕜 _ _ _ μ ι _ A c f M 𝒰 L L' hSD hc hCS hL hM hlen i φ hφ
  have hc0 : (c : 𝕜) ≠ 0 := by rcases hc with h | h <;> simp [h]
  have hLG : LG (MonoidHom.id _) (Wf μ (c : 𝕜) (L' i) φ) := ((hggI 𝕜 μ hSD f.n (L' i) (hlen i) φ hφ).2 _ hc0).1
  refine ⟨hLG, fun i₀ k₀ hk₀ => ?_⟩
  obtain ⟨c₁, -, hkl'⟩ := hkl 𝕜 μ hSD.1
  obtain ⟨hKL, hKR, -⟩ := hkl' i₀ k₀ hk₀ (L i)
  rw [hfkG 𝕜 μ f.n _ (MonoidHom.id _) _ _ _ hSD hKL hKR hLG]
  intro a Ψ g₀
  obtain ⟨hKM, hfk'⟩ := hfk k 𝕜 μ ι A f.n i _ _ hSD hKL hKR
  set F := FunctionalEquationKernelDifference (n := f.n) μ (leftListKernel μ i₀ k₀ (L i)) (rightListKernel μ i₀ k₀ (L i)) a Ψ with hF
  obtain ⟨κ, ⟨y₀, hy₀, hκ⟩, hM'⟩ := hM
  choose e he he1 using fun j => hnz 𝕜 μ hSD f.n (c : 𝕜) (L' j) hc0 (hlen j)
  obtain ⟨v, hv, -, -, hco⟩ := hM' (fun j => if j = i then φ else e j) (fun j => by
    by_cases h : j = i
    · subst h; simpa using hφ
    · simpa [h] using he j)
  have hz : cJ μ A i F v = 0 := by
    funext g
    rcases (hCS.2 v hv).1 with h0 | hCl
    · subst h0; simp [cJ, ig0]
    · exact (hfk' v v.continuous ⟨‖v‖, v.norm_coe_le_norm⟩).1 (((hL.2 v hCl i).1).2 i₀ k₀ hk₀) a Ψ g
  have hK0 : IsRapidlyIntegrableKernel μ (fun _ : GL (Fin f.n) 𝕜 => (0 : ℂ)) := ⟨continuous_const, fun r => by
    have : ∀ x : Mx f.n 𝕜, ex0 (fun _ : GL (Fin f.n) 𝕜 => (0 : ℂ)) x = 0 := fun x => by unfold ex0; split_ifs <;> rfl
    simp [IGc, this]⟩
  have hco0 : ∀ g, co (c : k) 0 (0 : G k f.n → ℂ) g = 0 := by
    intro g
    have h := hadU k 𝕜 μ ι A f.n (c : k) i _ hSD.1 hK0 v g
    have e0 : cJ μ A i (fun _ => 0) v = 0 := by funext g; simp [cJ, ig0]
    rw [e0] at h
    rw [h]; simp [ig0]
  have h1 := hadU k 𝕜 μ ι A f.n (c : k) i F hSD.1 (hKM a Ψ) v (y₀ * jA A i g₀)
  rw [hz, hco0] at h1
  have h2 : ∀ x, co (c : k) 0 v (y₀ * jA A i g₀ * jA A i x) =
      Wf μ (c : 𝕜) (L' i) φ (g₀ * x) * (κ y₀ * ∏ j ∈ Finset.univ.erase i, Wf μ (c : 𝕜) (L' j) (e j) 1) := by
    intro x
    have : y₀ * jA A i g₀ * jA A i x = y₀ * jE (A.infinitePlaceEmbedding₃ i (g₀ * x)) := by
      rw [mul_assoc, ← map_mul]; rfl
    rw [this, hco _ _ hy₀, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [gI_jI_eq_ite, if_true]
    rw [Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), if_neg (Finset.ne_of_mem_erase hj)]]
    ring
  simp only [h2, ← mul_assoc] at h1
  rw [groupIntegral_mul_const₂, groupIntegral_mul_const₂] at h1
  have h3 : ∏ j ∈ Finset.univ.erase i, Wf μ (c : 𝕜) (L' j) (e j) 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => he1 j
  have h4 := h1.symm
  rw [mul_eq_zero, mul_eq_zero] at h4
  exact (h4.resolve_right h3).resolve_right hκ

end GeneralLinearForms.Proofs₂.GodementJacquetIntegralLemmas

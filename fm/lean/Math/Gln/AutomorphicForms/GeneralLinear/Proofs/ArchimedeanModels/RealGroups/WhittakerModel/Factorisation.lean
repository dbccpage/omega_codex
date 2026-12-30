import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerModel.LinearFormExtension
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerModel.InducedModel

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanModelLinearExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays

theorem main : JacquetFunctionals.St_k2 → ArchimedeanWhittaker.WhittakerFunctionalUniqueness₄ → ArchimedeanParameters.St_nz → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → FiniteAndInfiniteElementsCommute → ArchimedeanModels.St_mul → PrincipalSeriesWhittakerFunctional := by
  intro hk2 hunq hnz hco1 hco2 hcmF hmul k _ _ _ _ 𝕜 _ _ _ μ ι _ A f 𝒱 x P c hSD hc hx h𝒱 hP y hy
  have hc𝕜 : (c : 𝕜) ≠ 0 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨Lc, hLc1, hLc⟩ := (hco1 k f.n (c : k)).clm 0
  have hΦ : ∀ p : AdelicBoundedContinuous k f.n, co (c : k) 0 p y = Lc p y := fun p => by rw [hLc p]
  have hup : ∀ φ : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ i, ∀ w ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)), ∀ j, Function.update φ i w j ∈ NormalisedPrincipalSeries (mir (x j)) := by
    intro φ hφ i w hw j
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne h]; exact hφ j
  have hlen : ∀ i, (mir (x i)).length = f.n := fun i => by rw [mir, List.length_map]; exact hx i
  refine hmul ι (GL (Fin f.n) 𝕜 → ℂ) (fun i => NormalisedPrincipalSeries (mir (x i))) (fun i => lam μ (c : 𝕜) (mir (x i))) (fun φ => co (c : k) 0 (P φ) y) (fun i => ?_) (fun φ hφ i => ?_)
  · obtain ⟨e, he, he1⟩ := hnz 𝕜 μ hSD f.n (c : 𝕜) (mir (x i)) hc𝕜 (hlen i)
    have he2 : lam μ (c : 𝕜) (mir (x i)) e ≠ 0 := by
      have : Wf μ (c : 𝕜) (mir (x i)) e 1 = lam μ (c : 𝕜) (mir (x i)) e := by
        unfold Wf; congr 1; funext z; rw [mul_one]
      rwa [this] at he1
    exact ⟨(lam μ (c : 𝕜) (mir (x i)) e)⁻¹ • e, GeneralLinearForms.Proofs₂.InducedSpaceStability₂.smul_mem he _, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he2]⟩
  · obtain ⟨ℓ, hℓ⟩ := ext_lin (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i))) (fun a ha b hb t => GeneralLinearForms.Proofs₂.InducedSpaceStability₂.lin_mem ha hb t) ⟨φ i, hφ i⟩
      (fun w => co (c : k) 0 (P (Function.update φ i w)) y) (fun w hw w' hw' a => by
        have h1 := hP.lin (Function.update φ i w) (hup φ hφ i w hw) i w' hw' a
        simp only [Function.update_idem, Function.update_self] at h1
        beta_reduce
        rw [h1, hΦ, hΦ, hΦ, map_add, map_smul]
        rfl)
    have hCt : Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i))) ℓ := by
      obtain ⟨N, C, hbd⟩ := hP.bd
      choose B0 hB0 using fun j => GeneralLinearForms.Proofs₂.SmoothTranslationBounds.exB hk2 N (φ j) (hφ j).1
      refine ⟨N, C * (∏ j ∈ Finset.univ \ {i}, B0 j), fun w hw B hB => ?_⟩
      have h1 := hbd (Function.update φ i w) (hup φ hφ i w hw) (Function.update B0 i B) (fun j => by
        by_cases h : j = i
        · subst h; rw [Function.update_self, Function.update_self]; exact hB
        · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hB0 j)
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)] at h1
      rw [hℓ w hw, hΦ]
      calc ‖Lc (P (Function.update φ i w)) y‖ ≤ ‖Lc (P (Function.update φ i w))‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
        _ ≤ ‖Lc‖ * ‖P (Function.update φ i w)‖ := Lc.le_opNorm _
        _ ≤ 1 * ‖P (Function.update φ i w)‖ := by gcongr
        _ ≤ C * (∏ j ∈ Finset.univ \ {i}, B0 j) * B := by rw [one_mul]; refine h1.trans (le_of_eq ?_); ring
    have hEq : ∀ w ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)), ∀ u, Uni u → ℓ (fun z => w (z * u)) = ek ((c : 𝕜) * SymmetricFunctions.sup 0 u) * ℓ w := by
      intro w hw u hu
      have hwu : (fun z => w (z * u)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)) := by
        exact GeneralLinearForms.Proofs₂.ArchimedeanModelTransfer.iiT _ w hw u
      have h1 := hP.eq (Function.update φ i w) (hup φ hφ i w hw) i u
      simp only [Function.update_idem, Function.update_self] at h1
      rw [hℓ _ hwu, hℓ w hw]
      beta_reduce
      rw [h1]
      set p := P (Function.update φ i w) with hp
      have hInv : IsInvariantRationalUnipotentFromRow f.n (p : G k f.n → ℂ) := by
        intro γ g _
        rcases h𝒱 p (hP.mem _ (hup φ hφ i w hw)) with h | h
        · rw [h]; rfl
        · exact h.choose.inv γ g
      have e1 : (RepresentationAtInfinitePlace A i u p : G k f.n → ℂ) = fun z => p (z * jA A i u) := rfl
      rw [e1, (hco1 k f.n (c : k)).rt 0 p (jA A i u) y]
      have e2 : y * jA A i u = jA A i u * y := hcmF k f.n y (A.infinitePlaceEmbedding₃ i u) hy
      rw [e2, (hco2 k f.n (c : k) p hInv 0).2.1 _ y (Zs_jA_of_Uni A i hu), psi_intCast_mul_superdiagonal_placeEmbedding]
    obtain ⟨a, ha⟩ := hunq 𝕜 μ f.n (c : 𝕜) hSD hc𝕜 (mir (x i)) ℓ hCt hEq
    exact ⟨a, fun w hw => by rw [← ha w hw, hℓ w hw]⟩

end GeneralLinearForms.Proofs₂.ArchimedeanModelLinearExtension

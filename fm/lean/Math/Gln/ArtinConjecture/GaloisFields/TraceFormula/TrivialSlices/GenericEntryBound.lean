import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.InverseMatrixBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ws
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem norm_localComponent_conjOf_eq (hC : ConjStd) (z z₀ : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) (hz₀ : z₀.val * g.c z₀.val = 1)
    (w : RamanujanSelberg.Pl k) (h : ‖pw w z.val‖ = ‖pw w z₀.val‖) : ‖pw (conjOf w) z.val‖ = ‖pw (conjOf w) z₀.val‖ := by
  have h1 := norm_z g hC z hz w
  have h2 := norm_z g hC z₀ hz₀ w
  rw [h] at h1
  have hp : ‖pw w z₀.val‖ ≠ 0 := norm_ne_zero_iff.2 (pw_units_val_ne_zero w z₀)
  exact mul_left_cancel₀ hp (h1.trans h2.symm)

theorem of_norm_eq {N : ℕ} (w : RamanujanSelberg.Pl k) (z z₀ : (RamanujanSelberg.Ad k)ˣ) (X : RamanujanSelberg.G k N) (h : ‖pw w z.val‖ = ‖pw w z₀.val‖)
    (hk : cpt w (RamanujanSelberg.blockScalarDiagonal N z₀ * X) ∈ RamanujanSelberg.KO w N) : cpt w (RamanujanSelberg.blockScalarDiagonal N z * X) ∈ RamanujanSelberg.KO w N := by
  refine mem_KO_of_smul_mem_KO w (cpt w (RamanujanSelberg.blockScalarDiagonal N z * X)) (cpt w (RamanujanSelberg.blockScalarDiagonal N z₀ * X)) (pw w z₀.val / pw w z.val) ?_ ?_ hk
  · rw [norm_div, h, div_self (norm_ne_zero_iff.2 (pw_units_val_ne_zero w z₀))]
  · rw [component_scalar_mul₂, component_scalar_mul₂, smul_smul, div_mul_cancel₀ _ (pw_units_val_ne_zero w z)]

theorem dia_mul_eq_conj_dia_mul_act {N : ℕ} (T₀ : RamanujanSelberg.G k N) (hT : g.bar T₀ = T₀) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) :
    RamanujanSelberg.blockScalarDiagonal N z * s = T₀ * (RamanujanSelberg.blockScalarDiagonal N z * g.act s T₀) * T₀⁻¹ := by
  unfold GlobalChoices.act
  rw [hT]
  rw [show T₀ * (RamanujanSelberg.blockScalarDiagonal N z * (T₀⁻¹ * s * T₀)) * T₀⁻¹ = (T₀ * RamanujanSelberg.blockScalarDiagonal N z) * T₀⁻¹ * s by group, ← scalar_mul_comm_adelicGL z T₀]
  group

def LocalConditionNumber {N : ℕ} (T₀ : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) : ℝ :=
  (∑ a, ∑ b, ‖(cpt w T₀).val a b‖) * (∑ a, ∑ b, ‖(cpt w T₀⁻¹).val a b‖)

theorem entry_back {N : ℕ} (T₀ : RamanujanSelberg.G k N) (hT : g.bar T₀ = T₀) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k)
    (hk : cpt w (RamanujanSelberg.blockScalarDiagonal N z * g.act s T₀) ∈ RamanujanSelberg.KO w N) (a b : Fin N) :
    ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b‖ ≤ LocalConditionNumber T₀ w ∧ (cpt w T₀ = 1 → ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b‖ ≤ 1) := by
  rw [dia_mul_eq_conj_dia_mul_act g T₀ hT z s, map_mul, map_mul, map_inv]
  refine ⟨?_, fun h1 => ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    have := norm_mul_mul_apply_le₄ (cpt w T₀).val (cpt w (RamanujanSelberg.blockScalarDiagonal N z * g.act s T₀)).val (cpt w T₀)⁻¹.val
      (fun c d => norm_entry_le_one_of_mem_integralGL w hk c d) a b
    unfold LocalConditionNumber
    rw [map_inv] at *
    exact this
  · rw [h1, one_mul, inv_one, mul_one]
    exact norm_entry_le_one_of_mem_integralGL w hk a b

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem bound_A (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n)
    (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D) (hvS : v ∉ (W0 T Tw n gc).S) (hμ : ∀ p ∈ μ.support, pl p ≠ v)
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) (hne : fac g D v s ≠ 0) :
    ∃ z₀ : (RamanujanSelberg.Ad k)ˣ, z₀.val * g.c z₀.val = 1 ∧ ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 →
      ‖pw v.1 z.val‖ = ‖pw v.1 z₀.val‖ → ∀ w, (w = v.1 ∨ w = conjOf v.1) →
        cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g.act s T₀) ∈ RamanujanSelberg.KO w (2 * n + 1) := by
  obtain ⟨f, -, -, -, -, hl⟩ := hD
  obtain ⟨c, -, -, hc⟩ := hl v hvS hμ
  have h := hc (g.act s T₀) (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC hs T₀)
  dsimp only at h
  rw [act_act_inv] at h
  obtain ⟨z₀, hz₀, k1, k2⟩ := h.2 hne
  refine ⟨z₀, hz₀, fun z hz hzn w hw => ?_⟩
  rcases hw with rfl | rfl
  · exact of_norm_eq v.1 z z₀ _ hzn k1
  · exact of_norm_eq _ z z₀ _ (norm_localComponent_conjOf_eq g hC z z₀ hz hz₀ v.1 hzn) k2

end Ws
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures

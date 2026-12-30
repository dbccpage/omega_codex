import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.KFinitePetersson
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace Spa
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing
variable {K : Type} [Field K] [NumberField K]
theorem cen_s {φ : AdelicGLTwo₄ K → ℂ} (hφ : IsAdelicCuspFormGLTwo φ) :
    ∃ s : ℂ, s.re = 0 ∧ ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g := by
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 hφ.ne
  replace h₀ : φ g₀ ≠ 0 := h₀
  choose c hc using fun t : ℝ => hφ.cen (aI t)
  have ec : ∀ t, c t = φ (scA (aI t) * g₀) / φ g₀ := fun t => by rw [hc, mul_div_cancel_right₀ _ h₀]
  have cc : Continuous c := by
    rw [show c = fun t => φ (scA (aI t) * g₀) / φ g₀ from funext ec]
    exact (hφ.cont.comp ((continuous_adelicScalar.comp continuous_archimedeanScalarIdele).mul continuous_const)).div_const _
  obtain ⟨s, hs⟩ := exists_exp cc (by rw [ec, archimedeanScalarIdele_zero, adelicScalar_one, one_mul, div_self h₀]) fun a b =>
    mul_right_cancel₀ h₀ (by rw [← hc, archimedeanScalarIdele_add, adelicScalar_mul, mul_assoc, hc, hc, mul_assoc])
  refine ⟨s, ?_, fun t g => by rw [hc, hs]⟩
  obtain ⟨C, hC⟩ := hφ.bdd
  by_contra r0
  have p : 0 < ‖φ g₀‖ := norm_pos_iff.2 h₀
  have := hC (scA (aI (C / ‖φ g₀‖ / s.re)) * g₀)
  rw [hc, hs, norm_mul, Complex.norm_exp] at this
  have e : (s * ((C / ‖φ g₀‖ / s.re : ℝ) : ℂ)).re = C / ‖φ g₀‖ := by
    rw [Complex.re_mul_ofReal]; field_simp
  rw [e] at this
  have l := Real.add_one_le_exp (C / ‖φ g₀‖)
  have := mul_le_mul_of_nonneg_right l p.le
  rw [add_mul, div_mul_cancel₀ _ p.ne'] at this
  linarith
def upS (s : ℂ) : (AutomorphicRepresentationsGL.G1 K (Fin 2) → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ) := mulFn (fun g => Complex.exp (s * tG g)) ∘ₗ up
theorem upS_ap (s : ℂ) (f) (g : AdelicGLTwo₄ K) : upS s f g = Complex.exp (s * tG g) * f (pj g) := rfl
theorem res_upS (s : ℂ) (f : AutomorphicRepresentationsGL.G1 K (Fin 2) → ℂ) : res1 (upS s f) = f := funext fun g => by
  show upS s f g.1 = _
  rw [upS_ap, tG_eq_zero_of_mem_G1, normOneProj_coe]; simp
theorem map_upS (s : ℂ) (σ : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin 2) → ℂ)) : (σ.map (upS s)).map res1 = σ := by
  rw [← Submodule.map_comp, show res1 ∘ₗ upS s = LinearMap.id from LinearMap.ext (res_upS s), Submodule.map_id]
theorem cen_upS (s : ℂ) (σ : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin 2) → ℂ)) : Cen (σ.map (upS s)) s := by
  rintro _ ⟨f, hf, rfl⟩ t g
  have := cen_up (K := K) two_pos σ (up f) ⟨f, hf, rfl⟩ t g
  simp only [zero_mul, Complex.exp_zero, one_mul] at this
  rw [upS_ap, upS_ap, logNormDet_mul, tG_scA_aI, show f (pj (scA (aI t) * g)) = f (pj g) from this]
  push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
end Spa
open Spa SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing in
theorem spec1 : Spec1 := fun K _ _ φ hφ => by
  obtain ⟨s, s0, hs⟩ := cen_s hφ
  let μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin 2)) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, -, hD'⟩ := LocalHarmonicAnalysis.exists_fd (Γ1 K (Fin 2))
  have hD : IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ := hD' μ
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K 2 μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have c1 : Continuous (res1 φ) := hφ.cont.comp continuous_subtype_val
  have cL : MemLp (res1 φ) 2 (μ.restrict D) := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact MemLp.of_bound c1.aestronglyMeasurable C (.of_forall fun g => hC g.1)
  have cA : res1 φ ∈ C2 (Γ1 K (Fin 2)) (𝒩 K (Fin 2)) μ D := ⟨c1, fun γ hγ g => by
    obtain ⟨γ', e⟩ := hγ
    show φ (γ.1 * g.1) = φ g.1
    rw [show γ.1 = rationalToAdelicGL₄ K _ γ' from e.symm]; exact hφ.inv _ _, cL, hφ.cusp⟩
  have h0 : res1 φ ≠ 0 := fun e => hφ.ne (funext fun g => by
    have k := congrFun e (pj g)
    have k' : φ (pj g).1 = 0 := k
    rw [← adelicScalar_mul_normOneProj g, hs, k', mul_zero]; rfl)
  have := mt (specAbs hD Γ1_fin hf sm _ cA) h0
  push Not at this
  obtain ⟨σ, hσ, ψ₀, m₀, ne⟩ := this
  have cen := cen_upS (K := K) s σ
  have hσ' : CuspRep (Γ1 K (Fin 2)) (𝒩 K (Fin 2)) μ D ((σ.map (upS s)).map res1) := (map_upS s σ).symm ▸ hσ
  refine ⟨⟨σ.map (upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩, μ, D, ⟨hμ, hD, hσ', s, s0, cen, ?_⟩, ?_⟩
  · intro f hf t g
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    simp only [Pi.smul_apply, smul_eq_mul, hs]; ring
  · exact fin_ne (K := K) ⟨σ.map (upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩ cen hμ hD hσ' cL (ψ₀ := upS s ψ₀) ⟨_, m₀, rfl⟩
      (by rw [res_upS]; exact ne)
end GT

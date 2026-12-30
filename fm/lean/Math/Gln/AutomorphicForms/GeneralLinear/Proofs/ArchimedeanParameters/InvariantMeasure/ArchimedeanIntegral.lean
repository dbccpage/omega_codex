import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.ProductIntegral

open NumberField RamanujanSelberg Matrix MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

theorem near_one {k : Type} [Field k] [NumberField k] {m : ℕ} (M : (Ad k)ˣ) : Near Set.univ 0 M (1 : G k m) := by
  refine ⟨by simp only [map_one, Units.val_one, sub_self]; exact (norm_zero (E := Matrix (Fin m) (Fin m) (EE k))).le, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by rw [map_one]; simp⟩⟩

theorem main : ArchimedeanGLProductIdentification → St_mU → UnipotentInvariantMeasureIsProduct → ArchimedeanGLHaarIsProduct → ExistsUnipotentNormalisedWeight → ProductIwasawaIntegration → ExistsPositiveIntegralTestFunction → ReductionTheory.St_trans → AdelicAnalysis.St_cmp → St_mInf := by
  intro hgS hmU hmN hmL hth hmI hmT htr hcmp k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m ν M hν hM
  have := hμ
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨lam, ni, hlam, hsf, hae, hinv, hU⟩ := hmU k m M hM
  obtain ⟨c₁, hc₁⟩ := hmN k 𝕜 ι A μ hμ m ni hsf hae hinv
  obtain ⟨c₂, hc₂0, hc₂⟩ := hmL k 𝕜 ι A μ hμ m lam hlam
  obtain ⟨θ₀, mθ, θpos, θ1⟩ := hth 𝕜 μ hμ m
  obtain ⟨c₃, hc₃0, hI⟩ := hmI 𝕜 ι μ hμ m ν hν
  obtain ⟨hb, gc, qc, gU⟩ := hgS k 𝕜 ι A m
  have jc : Continuous (jE : GL (Fin m) (EE k) → G k m) := (hcmp k m).cont.2.1
  have K := key A μ ν M hb gc gU lam ni hU c₁ hc₁ c₂ hc₂ θ₀ mθ θ1 c₃ hI
  obtain ⟨F₀, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hmT k 𝕜 ι A μ hμ m ν M hν hM
  obtain ⟨k1, k2⟩ := K F₀ ⟨f1, f2, f3, f4⟩
  have k2' := k2 (f1.comp (jc.measurable.comp qc.measurable))
  have hc₁T : c₁ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul f5.ne'] at k2'
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f8)).ne k2'.symm
  have hc₁0 : c₁ ≠ 0 := by
    intro h
    rw [h, zero_mul] at k1
    have hm : Measurable fun x : GL (Fin m) (EE k) => F₀ (jE x) * ∏ i, θ₀ (A.gI i x) :=
      (f1.comp jc.measurable).mul (Finset.measurable_prod _ fun i _ =>
        mθ.comp ((measurable_pi_apply i).comp gc.measurable))
    have h0 := ae_iff.1 ((lintegral_eq_zero_iff hm).1 k1.symm)
    have hpos : 0 < lam {x | F₀ (jE x) ≠ 0} := Measure.measure_pos_of_mem_nhds lam f7
    have hz : lam {x | F₀ (jE x) ≠ 0} = 0 :=
      measure_mono_null (fun x hx => mul_ne_zero hx (Finset.prod_ne_zero_iff.2 fun i _ => θpos _)) h0
    rw [hz] at hpos
    exact lt_irrefl _ hpos
  have ht : 0 < c₁.toReal := ENNReal.toReal_pos hc₁0 hc₁T
  have hc : c₁ * ENNReal.ofReal (c₂ * c₃ / c₁.toReal) = ENNReal.ofReal c₂ * ENNReal.ofReal c₃ := by
    have h8 : c₁ * ENNReal.ofReal (c₂ * c₃ / c₁.toReal) =
        ENNReal.ofReal c₁.toReal * ENNReal.ofReal (c₂ * c₃ / c₁.toReal) := by rw [ENNReal.ofReal_toReal hc₁T]
    rw [h8]
    have h9 : c₁.toReal * (c₂ * c₃ / c₁.toReal) = c₂ * c₃ := by field_simp
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, h9, ENNReal.ofReal_mul hc₂0.le]
  have hgen : ∀ F : G k m → ℝ≥0∞, Adm M F → Measurable (fun v => F (jE (gQ A v))) →
      ∫⁻ g, F g ∂qm k m 0 = ENNReal.ofReal (c₂ * c₃ / c₁.toReal) *
        ∫⁻ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), F (jE (gQ A fun i => tk (p i))) * ∏ i, dl (p i)
          ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) := by
    intro F hF hΦ
    apply (ENNReal.mul_right_inj hc₁0 hc₁T).1
    rw [← mul_assoc, hc, mul_assoc]
    exact (K F hF).2 hΦ
  refine ⟨c₂ * c₃ / c₁.toReal, by positivity, fun Ψ F hFm hFz hFs hFΨ hΨ => ?_⟩
  have hFv : ∀ v, F (jE (gQ A v)) = ∏ i, Ψ i (v i) := by
    intro v
    have h1 := hFΨ (gQ A v) 1 (near_one M)
    rw [mul_one] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show A.gI i (gQ A v) = gP A (gQ A v) i from rfl, gPQ A hb.2]
  have mΨ : Measurable fun v : ι → GL (Fin m) 𝕜 => ∏ i, Ψ i (v i) :=
    Finset.measurable_prod _ fun i _ => (hΨ i).1.comp (measurable_pi_apply i)
  have mF' : Measurable fun p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜) => ∏ i, Ψ i (tk (p i)) :=
    Finset.measurable_prod _ fun i _ => (hΨ i).1.comp (measurable_tk.comp (measurable_pi_apply i))
  have T := htr (G k m) (ι → GL (Fin m) 𝕜 × (Fin m → 𝕜)) (qm k m 0)
    ((Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)).withDensity fun p => ∏ i, dl (p i)) F
    (fun p => ∏ i, Ψ i (tk (p i))) (c₂ * c₃ / c₁.toReal) (by positivity) hFm mF' (by
      intro h hh h0
      have h1 := hgen (fun g => h (F g)) ⟨hh.comp hFm, fun y g hy => congrArg h (hFz y g hy),
        fun g hg => hFs g fun h2 => hg (by simp only [h2, h0]),
        fun x σ hσ => by
          have h3 := hFΨ x 1 (near_one M)
          rw [mul_one] at h3
          simp only [hFΨ x σ hσ, h3]⟩ (by simp only [hFv]; exact hh.comp mΨ)
      have h4 := lintegral_withDensity_eq_lintegral_mul (Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin m => μ))
        (D_meas (𝕜 := 𝕜) (ι := ι) (m := m)) (hh.comp mF')
      simp only [Function.comp_apply] at h4
      rw [h1, h4]
      simp only [hFv, Pi.mul_apply, Function.comp_apply, mul_comm])
  obtain ⟨fi, fv⟩ := fin_part μ ν Ψ fun i => (hΨ i).2
  exact ⟨T.1.2 fi, by rw [T.2, fv]⟩

end GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral

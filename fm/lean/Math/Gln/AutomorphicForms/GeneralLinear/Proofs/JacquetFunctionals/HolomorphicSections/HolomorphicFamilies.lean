import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TaylorRemainder

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev DerivativeWord (n : ℕ) := List (Fin n × Fin n × Bool)
def IsHolomorphicForWord (w : DerivativeWord n) (H : ℂ → GL (Fin n) 𝕜 → ℂ) : Prop := (∀ x, Differentiable ℂ fun s => wordDerivative w (H s) x) ∧ Continuous fun p : ℂ × GL (Fin n) 𝕜 => wordDerivative w (H p.1) p.2

theorem Hw_smul_add {F F' : ℂ → GL (Fin n) 𝕜 → ℂ} (hS : ∀ s, Sm (F s)) (hS' : ∀ s, Sm (F' s)) {a : ℂ → ℂ} (ha : Differentiable ℂ a) (w : DerivativeWord n) (h : IsHolomorphicForWord w F) (h' : IsHolomorphicForWord w F') :
    IsHolomorphicForWord w fun s => a s • F s + F' s := by
  have e : ∀ s, wordDerivative w (a s • F s + F' s) = a s • wordDerivative w (F s) + wordDerivative w (F' s) := fun s => wordDeriv_smul_add₂ (hS s) (hS' s) _ w
  refine ⟨fun x => ?_, ?_⟩
  · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (ha.mul (h.1 x)).add (h'.1 x)
  · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((ha.continuous.comp continuous_fst).mul h.2).add h'.2

theorem hs_lin {F F' : ℂ → GL (Fin n) 𝕜 → ℂ} (h : HS F) (h' : HS F') {a : ℂ → ℂ} (ha : Differentiable ℂ a) : HS fun s => a s • F s + F' s :=
  ⟨fun w => Hw_smul_add h.2 h'.2 ha w (h.1 w) (h'.1 w), fun s => smooth_smul_add₃ (h.2 s) (h'.2 s) _⟩

theorem hs_zero : HS fun _ : ℂ => (0 : GL (Fin n) 𝕜 → ℂ) :=
  ⟨fun w => by simp only [wordDeriv_zero₂]; exact ⟨fun _ => differentiable_const _, continuous_const⟩, fun _ => smooth_zero_function₂⟩

theorem hs_smul {F : ℂ → GL (Fin n) 𝕜 → ℂ} (h : HS F) (c : ℂ) : HS fun s => c • F s := by
  have := hs_lin h hs_zero (differentiable_const c)
  simpa using this

theorem hs_sum {ι : Type} (S : Finset ι) (c : ι → ℂ) (G : ι → ℂ → GL (Fin n) 𝕜 → ℂ) (h : ∀ i, HS (G i)) : HS fun s => ∑ i ∈ S, c i • G i s := by
  induction S using Finset.induction_on with
  | empty => simpa using hs_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact hs_lin (h i) ih (differentiable_const _)

theorem hs_fld {F : ℂ → GL (Fin n) 𝕜 → ℂ} (h : HS F) (p : Fin n × Fin n × Bool) : HS fun s => fld p (F s) :=
  ⟨fun w => by simp only [← wordDeriv_concat₂]; exact h.1 _, fun s => Sm_fld_of_Sm₂ (h.2 s) p⟩

theorem holomorphicSection_lieDeriv {F : ℂ → GL (Fin n) 𝕜 → ℂ} (h : HS F) (X : Matrix (Fin n) (Fin n) 𝕜) : HS fun s => li X (F s) := by
  have e : (fun s => li X (F s)) = fun s => ∑ p : Fin n × Fin n × Bool, ((LieDerivativeTranslation.co p X : ℝ) : ℂ) • fld p (F s) := funext fun s => lieDeriv_eq_sum_smul_basisField (h.2 s) X
  rw [e]
  exact hs_sum _ _ _ fun p => hs_fld h p

theorem holomorphicSection_holomorphicDeriv {F : ℂ → GL (Fin n) 𝕜 → ℂ} (h : HS F) (a b : Fin n) : HS fun s => dH a b (F s) := by
  have e : (fun s => dH a b (F s)) = fun s => ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ • ((-I) • li (single a b RCLike.I) (F s) + li (single a b 1) (F s)) := by
    funext s g
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    show (li (single a b 1) (F s) g - I * li (single a b RCLike.I) (F s) g) / (Module.finrank ℝ 𝕜 : ℂ) = _
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact hs_smul (hs_lin (holomorphicSection_lieDeriv h _) (holomorphicSection_lieDeriv h _) (differentiable_const _)) _

theorem isHolomorphicForWord_translate_right (g : GL (Fin n) 𝕜) (w : DerivativeWord n) : ∀ G : ℂ → GL (Fin n) 𝕜 → ℂ, HS G → IsHolomorphicForWord w fun s x => G s (x * g) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro G hG
    refine ⟨fun x => (hG.1 []).1 (x * g), ?_⟩
    exact (hG.1 []).2.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  | append_singleton w q ih =>
    intro G hG
    have E : ∀ s, fld q (fun x : GL (Fin n) 𝕜 => G s (x * g)) =
        ∑ p : Fin n × Fin n × Bool, ((LieDerivativeTranslation.co p (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val) : ℝ) : ℂ) • (fun x : GL (Fin n) 𝕜 => fld p (G s) (x * g)) := by
      intro s
      funext z
      show li _ (fun x => G s (x * g)) z = _
      rw [lieDeriv_translate_right (hG.2 s), lieDeriv_apply_eq_sum_basisField (hG.2 s), Finset.sum_apply]
      rfl
    have S : ∀ s (p : Fin n × Fin n × Bool), Sm (fun x : GL (Fin n) 𝕜 => fld p (G s) (x * g)) := fun s p => smooth_translate_right (Sm_fld_of_Sm₂ (hG.2 s) p) g
    have e : ∀ s, wordDerivative (w ++ [q]) (fun x => G s (x * g)) = ∑ p : Fin n × Fin n × Bool, ((LieDerivativeTranslation.co p (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val) : ℝ) : ℂ) •
        wordDerivative w (fun x : GL (Fin n) 𝕜 => fld p (G s) (x * g)) := fun s => by
      rw [wordDeriv_concat₂, E, (Sm_sum_and_wdk_sum_smul _ _ _ (S s)).2 w]
    refine ⟨fun x => ?_, ?_⟩
    · simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Differentiable.fun_sum fun p _ => ((ih _ (hs_fld hG p)).1 x).const_mul _
    · simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_finset_sum _ fun p _ => continuous_const.mul (ih _ (hs_fld hG p)).2

theorem li_mul_eq_leibniz {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (X : Matrix (Fin n) (Fin n) 𝕜) : li X (f * f') = li X f * f' + f * li X f' := by
  obtain ⟨Φ, H⟩ := rep_one hf
  obtain ⟨Φ', H'⟩ := rep_one hf'
  funext x
  have h1 := H.chain (curve1 x X)
  have h2 := H'.chain (curve1 x X)
  simp only [Pi.add_apply, Pi.mul_apply, lieDeriv_eq_deriv]
  rw [h1.deriv, h2.deriv]
  have := (h1.mul h2).deriv
  simp only [oneParameterCurve_zero, mul_one] at this ⊢
  exact this

theorem isHolomorphicForWord_smooth_mul (w : DerivativeWord n) : ∀ (u : GL (Fin n) 𝕜 → ℂ) (G : ℂ → GL (Fin n) 𝕜 → ℂ), Sm u → HS G → IsHolomorphicForWord w fun s => u * G s := by
  induction w using List.reverseRecOn with
  | nil =>
    intro u G hu hG
    obtain ⟨Φ, H⟩ := rep_one hu
    refine ⟨fun x => ((hG.1 []).1 x).const_mul (u x), ?_⟩
    exact (H.cont.comp continuous_snd).mul (hG.1 []).2
  | append_singleton w q ih =>
    intro u G hu hG
    have e : ∀ s, wordDerivative (w ++ [q]) (u * G s) = wordDerivative w (fld q u * G s) + wordDerivative w (u * fld q (G s)) := fun s => by
      rw [wordDeriv_concat₂]
      have : fld q (u * G s) = (1 : ℂ) • (fld q u * G s) + u * fld q (G s) := by rw [one_smul]; exact li_mul_eq_leibniz hu (hG.2 s) _
      rw [this, wordDeriv_smul_add₂ (smooth_mul_of_smooth (Sm_fld_of_Sm₂ hu q) (hG.2 s)) (smooth_mul_of_smooth hu (Sm_fld_of_Sm₂ (hG.2 s) q)), one_smul]
    have i1 := ih (fld q u) G (Sm_fld_of_Sm₂ hu q) hG
    have i2 := ih u _ hu (hs_fld hG q)
    refine ⟨fun x => ?_, ?_⟩
    · simp only [e, Pi.add_apply]; exact (i1.1 x).add (i2.1 x)
    · simp only [e, Pi.add_apply]; exact i1.2.add i2.2

theorem main : St_k1 → LieDerivativeRules → JacquetFunctionals.St_hs := by
  intro _ _ 𝕜 _ n F F' a hF hF' ha
  exact ⟨hs_lin hF hF' ha, holomorphicSection_lieDeriv hF, holomorphicSection_holomorphicDeriv hF, fun g => ⟨fun w => isHolomorphicForWord_translate_right g w F hF, fun s => smooth_translate_right (hF.2 s) g⟩,
    fun u hu => ⟨fun w => isHolomorphicForWord_smooth_mul w u F hu hF, fun s => smooth_mul_of_smooth hu (hF.2 s)⟩⟩

end GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies

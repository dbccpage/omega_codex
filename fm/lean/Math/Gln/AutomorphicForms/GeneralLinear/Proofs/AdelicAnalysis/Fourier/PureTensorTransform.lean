import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.TransformVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureTensorFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem fourier_pureTensor_eq_integral (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) (hH : (muA k).IsAddHaarMeasure) {c : ℝ} (hc0 : 0 < c)
    (hc : ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k)))
    (hs : ∀ a : (Ad k)ˣ, (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k)
    {m : ℕ} {D M : (Ad k)ˣ} {e y : Fin m → Ad k} (f : (Fin m → EE k) → ℂ) (hD : IsDif D) (hM : pinf M.val = 1)
    (he : ∀ i, pinf (e i) = 0) (hf : Continuous f) (hy : ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i)) :
    ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y =
      ((c ^ m : ℝ) : ℂ) * Real.exp (m * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x := by
  set S : Set (Fin m → Ad k) := {x | ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))} with hSd
  set G : (Fin m → EE k) → ℂ := fun p => conj (ee (p ⬝ᵥ (pinf ∘ y))) * f p with hGd
  have hS : MeasurableSet S := by
    have : S = ⋂ i, (fun x : Fin m → Ad k => (M⁻¹).val * (x i - e i)) ⁻¹' {x | IsIntegralAdele₂ x} := by ext; simp [hSd]
    rw [this]
    exact MeasurableSet.iInter fun i => (B.opn.isOpen.preimage
      (continuous_const.mul ((continuous_apply i).sub continuous_const))).measurableSet
  have e1 : (fun x : Fin m → Ad k => (if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) * conj (psi (x ⬝ᵥ y))) =
      S.indicator (fun x => conj (psi (e ⬝ᵥ y)) * G (pinf ∘ x)) := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, if_pos (show ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) from hx), psi_key B P hD hM he hx hy, map_mul]; simp only [hGd]; ring
    · rw [Set.indicator_of_notMem hx, if_neg (show ¬ ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) from hx), zero_mul]
  have hG : Continuous G := by
    refine (continuous_conj.comp ((continuous_archAddChar_of_properties B P).comp ?_)).mul hf
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hm : Measurable (fun x : Fin m → Ad k => pinf ∘ x) :=
    (continuous_pi fun i => B.cont.1.comp (continuous_apply i)).measurable
  have e2 : ∫ x in S, G (pinf ∘ x) ∂muP k (Fin m) = ∫ p, G p ∂(((muP k (Fin m)).restrict S).map (fun x => pinf ∘ x)) :=
    (integral_map hm.aemeasurable hG.aestronglyMeasurable).symm
  unfold ft
  rw [e1, integral_indicator hS, integral_const_mul, e2, prod_dim B hH hc hs hM he, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), mul_pow, ← Real.exp_nat_mul, Complex.real_smul]
  push_cast
  ring

theorem main : St_bas → St_mu → AllIdeleLogNormProperties → St_scal → St_psi → St_avg → CongruenceIndicatorFourierTransform := by
  intro hB hmu _ hsc hps hav k _ _ _ m
  have B := hB k
  have P : AdditiveCharacterProperties k := ps_of hps
  obtain ⟨hH, _, c, hc0, hc⟩ := hmu k
  refine ⟨c ^ m, pow_pos hc0 m, fun D M e y f hD hM he hf _ => ?_⟩
  split_ifs with hy
  · exact fourier_pureTensor_eq_integral B P hH hc0 hc (hsc k) f hD hM he hf hy
  · obtain ⟨t, h0, h1, h2⟩ := psi_non B hD hy
    exact fourier_pureTensor_eq_zero B P (hav k (Fin m)).haar f h0 h1 h2

end GeneralLinearForms.Proofs₂.PureTensorFourierTransform

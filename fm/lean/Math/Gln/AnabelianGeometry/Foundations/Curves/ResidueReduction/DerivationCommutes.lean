import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.CoefficientReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.CommonIndependentFamily

noncomputable section

open Classical

namespace PadicSections.G.ReductionOfDerivation

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ReductionDerivationResidue PadicSections.G.FunctionReductionAdditive PadicSections.G.ReductionLinearCombination PadicSections.G.SpanClosureRatio

theorem derivation_inv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (x : C.F)
    (hx : x ≠ 0) : Δ.dr x⁻¹ = -(x⁻¹ * x⁻¹ * Δ.dr x) := by
  have h : Δ.dr (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h2 : Δ.dr x⁻¹ = x⁻¹ * (x * Δ.dr x⁻¹) := by field_simp
  rw [h2, show x * Δ.dr x⁻¹ = -(x⁻¹ * Δ.dr x) by linear_combination h]
  ring

theorem derivation_sum_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) {n : ℕ}
    (c : Fin n → Ω) (e : Fin n → C.F) : Δ.dr (∑ i, c i • e i) = ∑ i, c i • Δ.dr (e i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul]

theorem dr2_of (hDe2 : DerivationStatementTwo) : DerivationCommutesWithReduction₃ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR φ
  obtain ⟨-, hloc, hc, hfix, -⟩ := hR
  have hFL : C.FunctionSubfieldOver ⊤ = ⊤ := hC.2.2.2.2.1
  have hli := hC.2.2.2.2.2.1
  have hdK : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), Δ.dr f ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2
  obtain ⟨y, hy, z, hz, hz0, hf⟩ := ratio C hFL (φ : C.F)
  obtain ⟨n, e, a, b, he0, heli, rfl, rfl⟩ := common C hli y z hy hz
  have he : ∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => by
    unfold Cv.FunctionSubfieldOver
    exact Subfield.subset_closure (Or.inl (he0 i))
  have hde : ∀ i, Δ.dr (e i) ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => hdK _ (he i)
  have hne : ∃ i, b i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hz0
    simp [h0]
  obtain ⟨j, hj0, hj⟩ := exists_max (w := s.w) b hne
  set Q' := ∑ i, (b i / b j) • e i with hQ'
  set P' := ∑ i, (a i / b j) • e i with hP'
  have exists_pow_mul_mem₂ : ∀ c : Fin n → Ω, ∑ i, (c i / b j) • e i = (b j)⁻¹ • ∑ i, c i • e i := by
    intro c
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hQne : ∑ i, b i • e i ≠ 0 := hz0
  have hbinv : (b j)⁻¹ ≠ 0 := inv_ne_zero hj0
  have hfPQ : (φ : C.F) = P' * Q'⁻¹ := by
    have hc0 : algebraMap Ω C.F (b j)⁻¹ ≠ 0 := (map_ne_zero _).2 hbinv
    rw [hf, hP', hQ', exists_pow_mul_mem₂, exists_pow_mul_mem₂, Algebra.smul_def, Algebra.smul_def, mul_inv,
      mul_mul_mul_comm, mul_inv_cancel₀ hc0, one_mul, div_eq_mul_inv]
  obtain ⟨hQred, hqne⟩ := coef_red_ne hc hfix e he heli (fun i => b i / b j) hj j (div_self hj0)
  have hQu : Q' ∈ u := hQred.1
  have hPu : P' ∈ u := by
    have hQne' : Q' ≠ 0 := by
      rw [hQ', exists_pow_mul_mem₂]; exact smul_ne_zero hbinv hQne
    have : P' = (φ : C.F) * Q' := by rw [hfPQ, mul_assoc, inv_mul_cancel₀ hQne', mul_one]
    rw [this]; exact u.mul_mem _ _ φ.2 hQu
  have hQne' : Q' ≠ 0 := by rw [hQ', exists_pow_mul_mem₂]; exact smul_ne_zero hbinv hQne
  have hα := coef_mem hc hfix e he heli (fun i => a i / b j) hPu
  have hPred := red_comb hc hfix (fun i => a i / b j) hα e he
  have hGred := red_comb hc hfix (fun i => a i / b j) hα (fun i => Δ.dr (e i)) hde
  have hHomologyReduction := red_comb hc hfix (fun i => b i / b j) hj (fun i => Δ.dr (e i)) hde
  have : IsLocalHom rd := hloc
  have hQinv := red_inv hQred hqne
  set q := ∑ i, s.ρ ⟨b i / b j, hj i⟩ • e i with hq
  set p' := ∑ i, s.ρ ⟨a i / b j, hα i⟩ • e i with hp'
  have hdf : Δ.dr (φ : C.F) = P' * (-(Q'⁻¹ * Q'⁻¹ * Δ.dr Q')) + Q'⁻¹ * Δ.dr P' := by
    rw [hfPQ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_inv Δ Q' hQne']
  have hQinv' : Red rd Q'⁻¹ q⁻¹ := hQinv
  have hPred' : Red rd P' p' := hPred
  have hHred' : Red rd (Δ.dr Q') (∑ i, s.ρ ⟨b i / b j, hj i⟩ • Δ.dr (e i)) := by
    rw [hQ', derivation_sum_smul]; exact hHomologyReduction
  have hGred' : Red rd (Δ.dr P') (∑ i, s.ρ ⟨a i / b j, hα i⟩ • Δ.dr (e i)) := by
    rw [hP', derivation_sum_smul]; exact hGred
  have hred := red_add (red_mul hPred' (red_neg (red_mul (red_mul hQinv' hQinv') hHred')))
    (red_mul hQinv' hGred')
  rw [← hdf] at hred
  obtain ⟨hmem, hval⟩ := hred
  refine ⟨hmem, hval.trans ?_⟩
  have hrd : rd φ = p' * q⁻¹ := red_unique (⟨φ.2, rfl⟩ : Red rd (φ : C.F) (rd φ))
    (hfPQ ▸ red_mul hPred' hQinv')
  rw [hrd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_inv Δ q hqne, hq, hp', derivation_sum_smul, derivation_sum_smul]

end PadicSections.G.ReductionOfDerivation

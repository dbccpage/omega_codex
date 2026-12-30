import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.MaximalIdeal
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.GlobalRegularity

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O TensorProduct Module PadicSections.G.RegularFormTensorAction PadicSections.G.DifferentialsRegularAtPlace PadicSections.G.DifferentialCharPower

theorem hReg_holds : LogDerivRegularity := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD ω hω I hI hIT σ hσ0 hσ
  classical
  have hσM : ∀ r, σ r ∈ VariablesIdeal₂ k g := fun r => hMax_of_cc (σ r) (hσ0 r)
  have hnil : ∀ r, IsNilpotent (Ideal.Quotient.mk I (σ r)) := fun r =>
    ⟨p ^ g + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hI (Ideal.pow_mem_pow (hσM r) _)⟩
  refine ⟨hnil, ?_⟩
  set σ' := fun r => Ideal.Quotient.mk I (σ r) with hσ'
  set D := KaehlerDifferential.D k F
  set Nn : (MvPowerSeries (Fin g) k ⧸ I) ⊗[k] F := ∑ r, σ' r ⊗ₜ[k] gb r with hNn
  have hNnil : IsNilpotent Nn := by
    refine mem_nilradical.1 (Ideal.sum_mem _ fun r _ => mem_nilradical.2 ?_)
    obtain ⟨m, hm⟩ := hnil r
    exact ⟨m, by rw [Algebra.TensorProduct.tmul_pow, hm, zero_tmul]⟩
  obtain ⟨K0, hK0⟩ := hNnil
  set G : (MvPowerSeries (Fin g) k ⧸ I) ⊗[k] F := 1 - Nn with hG
  set Ginv := ∑ i ∈ Finset.range K0, Nn ^ i with hGinv
  have hGG : G * Ginv = 1 := by rw [hG, hGinv, mul_neg_geom_sum, hK0, sub_zero]
  set y := act (M := KaehlerDifferential k F) Ginv (dl D G) with hydef
  have hy : act G y = dl D G := by
    rw [hydef, ← LinearMap.comp_apply, ← act_mul, hGG, act_one, LinearMap.id_apply]
  have H : ∀ (j : Fin g) (s : Fin p), Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, s)) =
      ∑ r, σ' r * Ideal.Quotient.mk I (HPsEnt p j s (a r j)) := by
    intro j s
    have := hσ (j, s)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero] at this
    simpa only [map_mul] using this
  have hyR : ∀ V t0, IsUnif V t0 → y ∈ Tsub (RegularFormsAtPlace₂ V) := fun V t0 ht0 =>
    y_mem p hF hD I hI σ' K0 hK0 H V t0 ht0
  have hyW : ∀ l, ev l y ∈ Submodule.span k (Set.range ω) := fun l =>
    hω.2.2 _ (formIn_of fun V t0 ht0 => (mem_Tsub.1 (hyR V t0 ht0) l) t0 ht0)
  let bs := Basis.ofVectorSpace k (MvPowerSeries (Fin g) k ⧸ I)
  obtain ⟨ss, hss⟩ := decomp bs y
  have hy_eq := hss ss le_rfl
  choose μ hμ using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hyW (bs.coord i))
  set cc : Fin g → MvPowerSeries (Fin g) k ⧸ I := fun l => ∑ i ∈ ss, μ i l • bs i with hcc
  have hyc : y = ∑ l, cc l ⊗ₜ[k] ω l := by
    conv_lhs => rw [hy_eq]
    simp only [← hμ, TensorProduct.tmul_sum, hcc, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    exact Finset.sum_comm
  refine ⟨cc, ?_, ?_⟩
  ·
    let e0 : MvPowerSeries (Fin g) k →ₐ[k] k :=
      { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin g) k →+* k) with
        commutes' := fun c => by simp [← MvPowerSeries.c_eq_algebraMap] }
    have hIc : ∀ f ∈ I, e0 f = 0 := by
      intro f hf
      by_contra h
      apply hIT
      exact Ideal.eq_top_of_isUnit_mem _ hf
        (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h))
    let ε := Ideal.Quotient.liftₐ I e0 hIc
    have hεσ : ∀ r, ε (σ' r) = 0 := fun r => hσ0 r
    have h1 := congrArg (ev ε.toLinearMap) hy
    simp only [hG, hNn, map_sub, act_one, LinearMap.sub_apply, LinearMap.id_apply, map_sum,
      LinearMap.sum_apply, ev_alg, hεσ, zero_smul, Finset.sum_const_zero, sub_zero, tensorEval_tensorDerivation,
      Algebra.TensorProduct.one_def, ev_tmul, map_one, one_smul,
      Derivation.map_one_eq_zero] at h1
    simp only [AlgHom.toLinearMap_apply, hεσ, map_one, zero_smul, one_smul, map_zero,
      Finset.sum_const_zero, sub_zero, Derivation.map_one_eq_zero] at h1
    rw [hyc] at h1
    simp only [map_sum, ev_tmul, AlgHom.toLinearMap_apply] at h1
    intro l
    have h2 := Fintype.linearIndependent_iff.1 hω.1 (fun l => ε (cc l)) h1 l
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (cc l)
    rw [← hf] at h2 ⊢
    exact Ideal.mem_map_of_mem _ (hMax_of_cc f h2)
  ·
    unfold HLogId
    have e1 : dl D G = -(∑ r, σ' r ⊗ₜ[k] D (gb r)) := by
      simp only [hG, hNn, map_sub, map_sum, dl_apply_tmul_derivation, Algebra.TensorProduct.one_def,
        Derivation.map_one_eq_zero, tmul_zero, zero_sub]
    have e2 : act G (∑ l, cc l ⊗ₜ[k] ω l) = (∑ i, cc i ⊗ₜ[k] ω i) -
        ∑ r, ∑ i, (σ' r * cc i) ⊗ₜ[k] (gb r • ω i) := by
      simp only [hG, hNn, map_sub, act_one, LinearMap.sub_apply, LinearMap.id_apply, map_sum,
        LinearMap.sum_apply, act_tmul_tmul]
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have : -(∑ r, σ' r ⊗ₜ[k] D (gb r)) = (∑ i, cc i ⊗ₜ[k] ω i) -
        ∑ r, ∑ i, (σ' r * cc i) ⊗ₜ[k] (gb r • ω i) := by
      rw [← e1, ← hy, hyc, e2]
    exact this

end G
end PadicSections

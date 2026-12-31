import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.LawA

theorem compact_unitary (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem second_unitary (n : ℕ) : SecondCountableTopology (unitaryGroup (Fin n) ℂ) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem exists_group {H : Type} [Group H] [TopologicalSpace H] {ι : Type} [Finite ι] {d : ι → ℕ} (ρ : ∀ i, URep H (d i)) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : IsProbabilityMeasure μ) (φ : H →ₜ* G),
      DenseRange φ ∧ (∀ g h : G, g ≠ h → ∃ (e : ℕ) (σ : URep G e), σ g ≠ σ h) ∧ ∀ i, ∃ σ : URep G (d i), ∀ h, σ (φ h) = ρ i h := by
  have := compact_unitary
  have := second_unitary
  let ψ : H →* ∀ i, unitaryGroup (Fin (d i)) ℂ := MonoidHom.pi fun i => (ρ i).toMonoidHom
  have c : Continuous ψ := continuous_pi fun i => (ρ i).continuous
  let G := ψ.range.topologicalClosure
  have : CompactSpace G := isCompact_iff_compactSpace.1 ψ.range.isClosed_topologicalClosure.isCompact
  have sc : SecondCountableTopology G := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, sc, inferInstance, inferInstance, Measure.haarMeasure ⊤, inferInstance,
    ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩, ⟨ψ.codRestrict G fun g => subset_closure ⟨g, rfl⟩, c.subtype_mk _⟩, fun x => ?_, fun g h ne => ?_, fun i => ?_⟩
  · refine closure_subtype.2 ?_
    rw [← Set.range_comp]
    exact x.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne)
    exact ⟨_, ⟨(Pi.evalMonoidHom _ i).comp G.subtype, (continuous_apply i).comp continuous_subtype_val⟩, hi⟩
  · exact ⟨⟨(Pi.evalMonoidHom _ i).comp G.subtype, (continuous_apply i).comp continuous_subtype_val⟩, fun _ => rfl⟩

section
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {d : ℕ}

theorem cont (σ : URep G d) : Continuous fun g => (σ g).val := continuous_subtype_val.comp σ.continuous

theorem commute_dense {φ : H →ₜ* G} (h : DenseRange φ) (σ : URep G d) {M : Matrix (Fin d) (Fin d) ℂ} (k : ∀ u, Commute M (σ (φ u)).val) (g : G) :
    Commute M (σ g).val :=
  congrFun (h.equalizer (g := fun g => M * (σ g).val) (h := fun g => (σ g).val * M) (continuous_const.mul (cont σ)) ((cont σ).mul continuous_const) (funext k)) g

theorem trace_dense {φ : H →ₜ* G} (h : DenseRange φ) (σ : URep G d) (k : (fun u => (σ (φ u)).val.trace) = 1) : (fun g => (σ g).val.trace) = 1 :=
  h.equalizer (cont σ).matrix_trace continuous_const k

theorem exists_smul (ρ : URep H d) {η : H → ℂ} (c : Continuous η) (n : ∀ u, ‖η u‖ = 1) (m : ∀ g h, η (g * h) = η g * η h) :
    ∃ σ : URep H d, ∀ u, (σ u).val = η u • (ρ u).val := by
  have mem u : η u • (ρ u).1 ∈ unitaryGroup (Fin d) ℂ := by
    have : η u * star (η u) = 1 := by rw [RCLike.star_def, Complex.mul_conj', n]; simp
    rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, this, one_smul]
    exact (ρ u).2.2
  exact ⟨⟨MonoidHom.mk' (fun u => ⟨_, mem u⟩) fun g h => Subtype.ext (by simp [m, smul_smul, mul_comm]),
    (c.smul (cont ρ)).subtype_mk _⟩, fun _ => rfl⟩

theorem exists_untwist (ρ : URep H d) {pos : H → ℝ} (c : Continuous pos) (m : ∀ g h, pos (g * h) = pos g + pos h) {real : ℝ → H} (pr : ∀ t, pos (real t) = t)
    {s : ℝ} (fr : ∀ t : ℝ, (ρ (real t)).val = Complex.exp (s * t * Complex.I) • 1) (irr : ∀ M, (∀ g, Commute M (ρ g).val) → ∃ c : ℂ, M = c • 1) :
    ∃ σ : URep H d, (∀ M, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1) ∧ (∀ t, σ (real t) = 1) ∧
      ∀ u, (ρ u).val.trace = Complex.exp (s * pos u * Complex.I) * (σ u).val.trace := by
  obtain ⟨σ, e⟩ := exists_smul ρ (η := fun u => Complex.exp (-(s * pos u * Complex.I))) (by fun_prop)
    (fun u => by rw [Complex.norm_exp]; simp) (fun g h => by rw [← Complex.exp_add, m]; congr 1; push_cast; ring)
  have e' u : (ρ u).val = Complex.exp (s * pos u * Complex.I) • (σ u).val := by
    rw [e, smul_smul, ← Complex.exp_add]; simp
  refine ⟨σ, fun M k => irr M fun g => ?_, fun t => Subtype.ext ?_, fun u => ?_⟩
  · rw [e']; exact (k g).smul_right _
  · rw [e, fr, smul_smul, ← Complex.exp_add, pr]; simp
  · rw [e', trace_smul, smul_eq_mul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]

theorem integral_schur (σ : URep G d) (d0 : 0 < d) (irr : ∀ M, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1) (ne : (fun g => (σ g).val.trace) ≠ 1) :
    ∫ g, (σ g).val.trace ∂μ = 0 := by
  have int {f : G → ℂ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ce i j : Continuous fun g => (σ g).val i j := (cont σ).matrix_elem i j
  let P : Matrix (Fin d) (Fin d) ℂ := .of fun i j => ∫ g, (σ g).val i j ∂μ
  have tr : P.trace = ∫ g, (σ g).val.trace ∂μ := (integral_finset_sum _ fun i _ => int (ce i i)).symm
  have left g : (σ g).val * P = P := by
    ext i j
    have := integral_mul_left_eq_self (μ := μ) (fun x => (σ x).val i j) g
    simp only [map_mul, Submonoid.coe_mul, mul_apply] at this
    rw [integral_finset_sum (f := fun k x => (σ g).val i k * (σ x).val k j) _ fun k _ => int (continuous_const.mul (ce k j))] at this
    simpa only [integral_const_mul, mul_apply, P, of_apply] using this
  have inv g : star (σ g).val = (σ g⁻¹).val := by rw [map_inv]; rfl
  have sq : star P * P = P := by
    ext i j
    have h1 : ∀ g, ∑ k, conj ((σ g).val k i) * P k j = P i j := fun g => by
      have := congrFun₂ (left g⁻¹) i j
      rw [← inv, mul_apply] at this
      exact this
    have h2 : ∫ g, ∑ k, conj ((σ g).val k i) * P k j ∂μ = P i j := by simp only [h1]; simp
    rw [integral_finset_sum (f := fun k g => conj ((σ g).val k i) * P k j) _ fun k _ => int ((Complex.continuous_conj.comp (ce k i)).mul continuous_const)] at h2
    rw [← h2, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, integral_conj]
    rfl
  have self : star P = P := sq ▸ IsSelfAdjoint.star_mul_self P
  have right g : P * (σ g).val = P := by
    have := congrArg star (left g⁻¹)
    rwa [star_mul, self, inv, inv_inv] at this
  obtain ⟨c, e⟩ := irr P fun g => (right g).trans (left g).symm
  by_cases c0 : c = 0
  · rw [← tr, e, c0, zero_smul, trace_zero]
  refine (ne (funext fun g => ?_)).elim
  have one g : (σ g).val = 1 := by
    have := left g
    rw [e, Matrix.mul_smul, Matrix.mul_one] at this
    exact smul_right_injective _ c0 this
  obtain ⟨a, ea⟩ := irr (single ⟨0, d0⟩ ⟨0, d0⟩ 1) fun g => by rw [one]; exact Commute.one_right _
  have a1 : a = 1 := by simpa using (congrFun₂ ea ⟨0, d0⟩ ⟨0, d0⟩).symm
  rw [a1, one_smul] at ea
  rw [one, ← ea]
  simp
end

theorem window_twist {ι : Type} (w g : ι → ℂ) (ℓ : ι → ℝ)
    (h : ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u → Tendsto (fun x : ℝ => (∑' v, w v * g v * u (ℓ v - x)).re) atTop (𝓝 0))
    (s : ℝ) (a : ℂ) (u : ℝ → ℂ) (c : Continuous u) (k : HasCompactSupport u) :
    Tendsto (fun x : ℝ => (∑' v, w v * (a * (Complex.exp (s * ℓ v * Complex.I) * g v)) * u (ℓ v - x)).re) atTop (𝓝 0) := by
  have full (u : ℝ → ℂ) (c : Continuous u) (k : HasCompactSupport u) : Tendsto (fun x : ℝ => ∑' v, w v * g v * u (ℓ v - x)) atTop (𝓝 0) := by
    refine Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.2 ((h u c k).prodMk_nhds ?_)
    have k' : HasCompactSupport (u · * Complex.I) := k.mono (Function.support_mul_subset_left _ _)
    simpa [← mul_assoc, tsum_mul_right] using (h (u · * Complex.I) (by fun_prop) k').neg
  have k' : HasCompactSupport fun y : ℝ => u y * (a * Complex.exp (s * y * Complex.I)) := k.mono (Function.support_mul_subset_left _ _)
  have t := tendsto_zero_iff_norm_tendsto_zero.1 (full _ (by fun_prop) k')
  refine squeeze_zero_norm (fun x => (Complex.abs_re_le_norm _).trans (le_of_eq ?_)) t
  have n : ‖Complex.exp (s * x * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [← one_mul ‖∑' v, w v * g v * _‖, ← n, ← norm_mul, ← tsum_mul_left]
  refine congrArg _ (tsum_congr fun v => ?_)
  have : Complex.exp (s * ℓ v * Complex.I) = Complex.exp (s * x * Complex.I) * Complex.exp (s * (ℓ v - x : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

end UnramifiedPlaces.PotentialAutomorphy.LawA

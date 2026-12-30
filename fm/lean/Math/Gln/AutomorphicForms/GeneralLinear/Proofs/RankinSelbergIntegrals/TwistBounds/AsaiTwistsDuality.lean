import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiTwistBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem isChar_mul {k : Type} [Field k] [NumberField k] {χ χ' : (Ad k)ˣ →* ℂ} (h : IsChar χ) (h' : IsChar χ') : IsChar (χ * χ') :=
  ⟨by
    have : (⇑(χ * χ') : (Ad k)ˣ → ℂ) = fun z => χ z * χ' z := rfl
    rw [this]; exact h.cont.mul h'.cont,
   fun z => by rw [MonoidHom.mul_apply, norm_mul, h.abs, h'.abs, mul_one],
   fun x => by rw [MonoidHom.mul_apply, h.triv, h'.triv, mul_one]⟩

theorem ChAt_mul_mul {k : Type} [Field k] [NumberField k] {χ χ' : (Ad k)ˣ →* ℂ} {v : Pl k} {e e' : ℂ} (h : IsUnramifiedWithValueAt χ v e) (h' : IsUnramifiedWithValueAt χ' v e') :
    IsUnramifiedWithValueAt (χ * χ') v (e * e') := fun t j ht => by
  rw [MonoidHom.mul_apply, h t j ht, h' t j ht, mul_zpow]

theorem core {k : Type} [Field k] [NumberField k] (hps : EulerProductPoles.PowerSumTensorRules) (hpatch : St_patch) (hext : St_ext2) (hapi : satakeSystemTheory.CuspClosureRules k)
    (S₁ S : Finset (Pl k)) (hSS : S₁ ⊆ S) (κ l : Pl k → ℂ) (a : Sys k) (hκ : ∀ v ∉ S₁, ‖κ v‖ = 1) (ha : satakeSystemTheory.Cusp S₁ a)
    (hl : ∀ v ∉ S₁, ‖l v‖ = 1) (u σ₀ : ℝ) (hσ : 1 ≤ σ₀) (e' : Pl k → ℂ) (he' : ∀ v ∉ S, ‖e' v‖ = 1) (γ : Sys k)
    (hγ : ∀ v ∉ S, γ v = asP (a v) (l v * e' v) (l v * e' v * κ v)) (C R : ℝ) (hR : 1 < R) (P : Prop)
    (hG : ∀ R', 1 < R' → ∃ B, Good S (fun v => eulerFactorPolynomial (γ v)) (1 + u * I) σ₀ R' B P)
    (hG' : Good S (fun v => eulerFactorPolynomial (γ v)) (1 + u * I) σ₀ (max R (σ₀ + 1)) (Real.exp (C * lg S)) P) :
    ∃ H : ℂ → ℂ, (DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖H s‖ ≤ Real.exp (C * lg S)) ∧
      IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => H s / (s - 1 - u * I)) ∧ (H (1 + u * I) ≠ 0 → P) := by
  have hre : (1 + u * I : ℂ).re = 1 := by simp
  obtain ⟨H, h1, h2, h3, h4⟩ := hpatch k S (fun v => eulerFactorPolynomial (γ v)) (1 + u * I) σ₀ P hre hσ hG
  obtain ⟨n, -, hn⟩ := hapi.card S₁ a ha
  have hsm : Small S (n * n) γ := fun v hv => by
    have hv1 : v ∉ S₁ := fun h => hv (hSS h)
    rw [hγ v hv, hps.asP_card, hn v hv1]
    refine ⟨le_rfl, fun z hz => (hps.asP_lt _ _ _ (q v) ?_ ?_ ((hapi.uni S₁ a ha v hv1).2) z hz).le⟩
    · rw [norm_mul, hl v hv1, he' v hv, mul_one]
    · rw [norm_mul, norm_mul, hl v hv1, he' v hv, hκ v hv1, mul_one, mul_one]
  refine ⟨H, ⟨h1, fun s hs1 hs2 => ?_, ?_⟩, h3⟩
  · have hRR : R ≤ max R (σ₀ + 1) := le_max_left _ _
    refine h4 _ _ (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hG' s (lt_of_le_of_lt ?_ hs1) (hs2.trans_le hRR)
    exact one_div_le_one_div_of_le (by linarith) hRR
  · have := hext k S (n * n) γ H (1 + u * I) σ₀ hsm hre h1 h2
    have e : (fun s : ℂ => H s / (s - 1 - u * I)) = fun s => H s / (s - (1 + u * I)) := by
      funext s; rw [sub_add_eq_sub_sub]
    rw [e]; exact this

theorem concl {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (S₁ S : Finset (Pl k)) (hSS : S₁ ⊆ S)
    (κ l e e' : Pl k → ℂ) (a : Sys k) (u : ℝ) (hQ : QuadLaw k' κ S₁) (hee : ∀ v ∉ S, κ v = 1 → e' v = e v)
    (hP : ∀ v ∉ S, ∀ w w' : Pl k', w ≠ w' → w.under (𝓞 k) = v → w'.under (𝓞 k) = v →
      res k' a w = (res k' a w').map fun z => (qs v (u * I))⁻¹ / (l v * e' v) / z) :
    ∀ v ∉ S, κ v = 1 → a v = (a v).map fun z => (qs v (u * I))⁻¹ / (l v * e v) / z := by
  intro v hv hk
  rcases hQ v (fun h => hv (hSS h)) with ⟨-, w, w', hne, hw, hf, hf'⟩ | ⟨h, -⟩
  · have h1 := (hw w).2 (Or.inl rfl)
    have h2 := (hw w').2 (Or.inr rfl)
    have := hP v hv w w' hne h1 h2
    simp only [res, h1, h2, hf, hf', pow_one, Multiset.map_id'] at this
    rw [hee v hv hk] at this
    exact this
  · rw [hk] at h; norm_num at h

end GeneralLinearForms.Proofs₂.AsaiTwistBound

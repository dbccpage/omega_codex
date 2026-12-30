import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.FirstCoefficient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.FactorialNorms

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries Filter Topology

noncomputable section

section Map
variable {L K : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [NontriviallyNormedField K]
  [IsUltrametricDist K] (φ : L →+* K)

theorem polyradiusGaussNorm_map (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : MvPowerSeries (Fin 1) L) :
    (MvPowerSeries.map φ f ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)) → f ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) ∧
    polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (MvPowerSeries.map φ f) = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) f := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (MvPowerSeries.map φ f) := h
    show MvPowerSeries.IsRestricted _ f
    rw [isRestricted_one_iff_tendsto_norm_coeff] at h' ⊢
    simpa only [coeff_map, hφ] using h'
  · unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    simp only [coeff_map, hφ]

theorem map_twistedSeries (lam : L) (m : L →+* L) (σ : K →+* K) (h : ∀ x, φ (m x) = σ (φ x))
    (f : MvPowerSeries (Fin 1) L) :
    MvPowerSeries.map φ (twistedSeries lam m f) = twistedSeries (φ lam) σ (MvPowerSeries.map φ f) := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_map, coeff_twF, coeff_twF, coeff_map, map_mul, map_pow, h]

theorem map_expSeriesOneVar (b : L) : MvPowerSeries.map φ (expSeriesOneVar b) = expSeriesOneVar (φ b) := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_map]
  show φ (b ^ (t 0) / ((t 0).factorial : L)) = φ b ^ (t 0) / ((t 0).factorial : K)
  rw [map_div₀, map_pow, map_natCast]

theorem closedSubfield_expSeries_estimate_of_isometry [CompleteSpace L] [CharZero L] (hφ : ∀ x, ‖φ x‖ = ‖x‖) {g k : MvPowerSeries (Fin 1) L}
    (hg : MvPowerSeries.map φ g ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)))
    (hk : MvPowerSeries.map φ k ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)))
    (hg0 : g ≠ 0) (hk0 : k ≠ 0) {β : L} {Lb : ℝ} (hLb1 : 1 ≤ Lb)
    (hLb : ∀ b : ℕ, ‖φ β ^ b / (b.factorial : K)‖ ≤ Lb ^ b) :
    ∃ v : ℕ → L, (1 < ‖φ β‖ → ‖φ (v 1)‖ = ‖φ β‖) ∧
      (∀ N : ℕ, 1 < ‖φ β ^ N / (N.factorial : K)‖ → ∃ j, 1 ≤ j ∧ j ≤ N ∧ 1 < ‖φ (v j)‖ * Lb ^ N) ∧
      ∀ (lam c βs : L) (m : L →+* L) (σ : K →+* K) (ε : ℝ), (∀ x, φ (m x) = σ (φ x)) → (∀ x, ‖σ x‖ = ‖x‖) →
        ‖φ lam‖ = 1 → φ c ≠ 0 → φ lam * σ (φ β) = φ βs + φ β →
        MvPowerSeries.C (φ c) * expSeriesOneVar (φ βs) ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)) →
        (∀ n : ℕ, 1 ≤ n → ‖φ βs ^ n / (n.factorial : K)‖ < 1) → ε < 1 →
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
          (twistedSeries (φ lam) σ (MvPowerSeries.map φ g) * (MvPowerSeries.C (φ c) * expSeriesOneVar (φ βs)) *
            MvPowerSeries.map φ k - MvPowerSeries.map φ g * twistedSeries (φ lam) σ (MvPowerSeries.map φ k)) ≤
          ε * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
            (MvPowerSeries.map φ g * twistedSeries (φ lam) σ (MvPowerSeries.map φ k)) →
        ‖φ lam * σ (φ (v 1)) - φ (v 1)‖ ≤ ε ∧
          ∀ j, ‖φ lam ^ j * σ (φ (v j)) - φ (v j)‖ ≤ Lb ^ j * ε := by
  have hg' := (polyradiusGaussNorm_map φ hφ g).1 hg
  have hk' := (polyradiusGaussNorm_map φ hφ k).1 hk
  have he : ∀ (b : L) (n : ℕ), ‖φ b ^ n / (n.factorial : K)‖ = ‖b ^ n / (n.factorial : L)‖ := by
    intro b n; rw [← hφ, map_div₀, map_pow, map_natCast]
  simp only [he] at hLb
  refine ⟨unitRatioExpCoeff g k β, fun h => ?_, fun N hN => ?_, ?_⟩
  · rw [hφ] at h; rw [hφ, hφ]; exact v1_norm hg' hk' hg0 hk0 h
  · rw [he] at hN
    simpa only [hφ] using exists_large_unitRatioExpCoeff hg' hk' hg0 hk0 hLb1 hLb hN
  intro lam c βs m σ ε hm hσ hlam hc hβ hex hsm hε hcl
  rw [hφ] at hlam
  have hm' : ∀ x, ‖m x‖ = ‖x‖ := fun x => by rw [← hφ, hm, hσ, hφ]
  have hc' : c ≠ 0 := fun h => hc (by rw [h, map_zero])
  have hβ' : lam * m β = βs + β := φ.injective (by rw [map_mul, hm, map_add, hβ])
  have eE : MvPowerSeries.C (φ c) * expSeriesOneVar (φ βs) =
      MvPowerSeries.map φ (MvPowerSeries.C c * expSeriesOneVar βs) := by
    rw [map_mul, map_C, map_expSeriesOneVar]
  rw [eE] at hex hcl
  have hex' := (polyradiusGaussNorm_map φ hφ _).1 hex
  simp only [he] at hsm
  rw [← map_twistedSeries φ lam m σ hm, ← map_twistedSeries φ lam m σ hm, ← map_mul, ← map_mul, ← map_mul, ← map_sub,
    (polyradiusGaussNorm_map φ hφ _).2, (polyradiusGaussNorm_map φ hφ _).2] at hcl
  refine ⟨?_, fun j => ?_⟩
  · rw [← hm, ← map_mul, ← map_sub, hφ]
    exact norm_twist_unitRatioExpCoeff_one_sub_le hg' hk' hg0 hk0 hlam m hm' hc' hβ' hex' hsm hε hcl
  · rw [← hm, ← map_pow, ← map_mul, ← map_sub, hφ]
    exact norm_twisted_coeff_sub_le hg' hk' hg0 hk0 hlam m hm' hc' hβ' hex' hsm hε hcl hLb1 hLb j
end Map

theorem closedSubfield_expSeries_estimate {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (F : Subfield K) (hF : IsClosed (F : Set K))
    {g k : MvPowerSeries (Fin 1) K}
    (hg : g ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ))) (hk : k ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)))
    (hgF : ∀ t, coeff t g ∈ F) (hkF : ∀ t, coeff t k ∈ F)
    (hg0 : g ≠ 0) (hk0 : k ≠ 0) {β : K} (hβF : β ∈ F) {Lb : ℝ} (hLb1 : 1 ≤ Lb)
    (hLb : ∀ b : ℕ, ‖β ^ b / (b.factorial : K)‖ ≤ Lb ^ b) :
    ∃ v : ℕ → K, (∀ j, v j ∈ F) ∧ (1 < ‖β‖ → ‖v 1‖ = ‖β‖) ∧
      (∀ N : ℕ, 1 < ‖β ^ N / (N.factorial : K)‖ → ∃ j, 1 ≤ j ∧ j ≤ N ∧ 1 < ‖v j‖ * Lb ^ N) ∧
      ∀ (lam c βs : K) (σ : K →+* K) (ε : ℝ), lam ∈ F → c ∈ F → βs ∈ F → (∀ x ∈ F, σ x ∈ F) →
        (∀ x, ‖σ x‖ = ‖x‖) → ‖lam‖ = 1 → c ≠ 0 → lam * σ β = βs + β →
        MvPowerSeries.C c * expSeriesOneVar βs ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)) →
        (∀ n : ℕ, 1 ≤ n → ‖βs ^ n / (n.factorial : K)‖ < 1) → ε < 1 →
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
          (twistedSeries lam σ g * (MvPowerSeries.C c * expSeriesOneVar βs) * k - g * twistedSeries lam σ k) ≤
          ε * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (g * twistedSeries lam σ k) →
        ‖lam * σ (v 1) - v 1‖ ≤ ε ∧ ∀ j, ‖lam ^ j * σ (v j) - v j‖ ≤ Lb ^ j * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨⟨(p : K)⁻¹, inv_mem (natCast_mem F p)⟩, by
        show 1 < ‖(p : K)⁻¹‖
        rw [norm_inv, hp, inv_inv]; exact hp1⟩ }
  haveI : IsUltrametricDist F := IsUltrametricDist.subtype _
  haveI : CompleteSpace F := hF.completeSpace_coe
  have hφ : ∀ x : F, ‖F.subtype x‖ = ‖x‖ := fun _ => rfl
  have hlift : ∀ f : MvPowerSeries (Fin 1) K, (∀ t, coeff t f ∈ F) →
      ∃ f' : MvPowerSeries (Fin 1) F, MvPowerSeries.map F.subtype f' = f := fun f hf =>
    ⟨fun t => ⟨coeff t f, hf t⟩, MvPowerSeries.ext fun t => rfl⟩
  obtain ⟨g', rfl⟩ := hlift g hgF
  obtain ⟨k', rfl⟩ := hlift k hkF
  obtain ⟨v, h1, h2, h3⟩ := closedSubfield_expSeries_estimate_of_isometry F.subtype hφ hg hk (fun h => hg0 (by rw [h, map_zero]))
    (fun h => hk0 (by rw [h, map_zero])) (β := ⟨β, hβF⟩) hLb1 hLb
  refine ⟨fun j => (v j : K), fun j => (v j).2, h1, h2, ?_⟩
  intro lam c βs σ ε hl hc hb hσF
  exact h3 ⟨lam, hl⟩ ⟨c, hc⟩ ⟨βs, hb⟩
    ((σ.comp F.subtype).codRestrict F fun x => hσF x x.2) σ ε (fun _ => rfl)

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

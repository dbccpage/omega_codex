import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.ZerosNearPlace.UltrafilterLimitPlace

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsAlgClosed K] {F : Type} [Field F]
  [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]

theorem ne_lim (Q : ℕ → Place K F) (𝒰 : Ultrafilter ℕ) (P : Place K F) (ψ : F)
    (hψ' : ∀ W : Place K F, W ≠ P → ψ ∈ W.1) (r : ℕ → K)
    (hr : ∀ᶠ N in (𝒰 : Filter ℕ), (Q N).1.valuation (ψ - algebraMap K F (r N)) < 1)
    (norms_le_uniformBound : ∀ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), B < ‖r N‖) (x : F) (d : ℕ → K) (hx : P.1.valuation x < 1)
    (hd : ∀ᶠ N in (𝒰 : Filter ℕ), (Q N).1.valuation (x - algebraMap K F (d N)) < 1) :
    Tendsto d 𝒰 (𝓝 0) := by
  have hn : ψ ∉ ne_O Q 𝒰 := fun h => by
    obtain ⟨B, hB⟩ := (ne_mem_O Q 𝒰 ψ).mp h
    obtain ⟨N, ⟨c, h1, h2⟩, h3, h4⟩ := (hB.and (hr.and (norms_le_uniformBound B))).exists
    rw [ne_uniq (Q N) h2 h3] at h1
    exact absurd h1 (not_le.mpr h4)
  let Qp : Place K F := ⟨ne_O Q 𝒰, fun c => ne_bd_const Q 𝒰 c, fun h => hn (h ▸ trivial)⟩
  have hQ : Qp = P := by_contra fun h => hn (hψ' Qp h)
  have hmem : ∀ y : F, y ∈ P.1 ↔ ne_Bd Q 𝒰 y := fun y => by rw [← hQ]; exact Iff.rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hne
  have hfar := Ultrafilter.eventually_not.mpr hne
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨N, h1, h2⟩ := (hfar.and hd).exists
    have : d N = 0 := ne_uniq (Q N) h2 (by simp)
    rw [this, dist_self] at h1
    exact h1 hε
  have hb : ne_Bd Q 𝒰 x⁻¹ := by
    refine ⟨ε⁻¹, (hfar.and hd).mono fun N ⟨h1, h2⟩ => ?_⟩
    rw [dist_zero_right, not_lt] at h1
    have hd0 : d N ≠ 0 := by
      rintro h; rw [h, norm_zero] at h1; exact absurd h1 (not_le.mpr hε)
    refine ⟨(d N)⁻¹, ?_, ne_inv (Q N) hd0 h2⟩
    rw [norm_inv]
    exact inv_anti₀ hε h1
  have h1 := (P.1.valuation_le_one_iff _).mpr ((hmem _).mpr hb)
  rw [map_inv₀] at h1
  have h2 : 0 < P.1.valuation x := (Valuation.pos_iff _).mpr hx0
  exact absurd ((inv_le_one₀ h2).mp h1) (not_le.mpr hx)

end AbsoluteGrothendieck.W83.GenusFunctionFields

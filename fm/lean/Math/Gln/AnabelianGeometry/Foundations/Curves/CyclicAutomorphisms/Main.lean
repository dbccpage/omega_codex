import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.InvariantCoordinate
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard PadicSections.G.LtL_MC_A PadicSections.G.LtL_MC_B PadicSections.G.LtL_MC_I PadicSections.G.LtL_MC_J

theorem MC_of (hMP : ArtinSchreierPicard.CyclotomicMinimalPolynomial) : SourceDataMember := by
  intro l _ Ω κ F _ _ _ _ b k₀ τ T φ θ hLo hMc hV
  obtain ⟨i, m, y, ξ, z, w, ζ, ζm, θ₀, hcv, hξ, hθ₀, hζ, hζm, hτ, hφ⟩ := hMc
  have hcv' := hcv
  obtain ⟨⟨-, hl2, hi1, him, -⟩, ⟨hz, hS, hw⟩⟩ := hcv'
  have hAc := hLo.ac
  have hlpos : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set N := l ^ (m' + 1) with hNdef
  have hN : 0 < N := pow_pos hlpos _
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hN.ne'
  have hξinv : ξ ^ (N - 1) = ξ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, Nat.sub_add_cancel hN, hξ.pow_eq_one]
  obtain ⟨t, ht, hζt, hτt⟩ := exists_transcendental_fixed hAc hz hζ hτ
  obtain ⟨u, hu, -⟩ := EquivariantMatrixRingMap.pow_ex T ζ (l ^ m')
  have hunK : OnK u 1 := fun c => by
    rw [hu, (pow_gen hζ _).2.2]; rfl
  have hul : u.σ ^ l = 1 := by
    rw [hu, ← pow_mul, ← pow_succ]; exact pow_one_of hS hζ _ hξ.pow_eq_one
  obtain ⟨kz, hkz⟩ := hAc.smooth₅ z
  obtain ⟨kw, hkw⟩ := hAc.smooth₅ w
  obtain ⟨kx, hkx⟩ := hAc.smooth₅ (algebraMap Ω F ξ)
  haveI := kz.2; haveI := kw.2; haveI := kx.2
  let k₁ : FinitePadicSubfield l := ⟨kz.1 ⊔ kw.1 ⊔ kx.1, inferInstance⟩
  refine ⟨t, ζ, u, {z, w, algebraMap Ω F ξ}, k₁, ht, hζt, hτt, commute_of_fixes_generators hS hζ, fun M k hMt hk => ?_⟩
  have down : ∀ (k' : FinitePadicSubfield l) σ, k'.1 ≤ k₁.1 → IsIsometryFixingField k σ → IsIsometryFixingField k' σ := fun k' σ h hσ =>
    ⟨hσ.1, fun a ha => hσ.2 a (hk (h ha))⟩
  refine ⟨hLo, hζ.1, hunK, hMt, fun σ hσ => ?_, fun σ hσ => ?_, m', ?_⟩
  · refine commute_of_fixes_generators hS hζ (τ σ) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hkz σ (down kz σ (le_sup_left.trans le_sup_left) hσ)
    · exact hkw σ (down kw σ (le_sup_right.trans le_sup_left) hσ)
    · exact hkx σ (down kx σ le_sup_right hσ)
  · obtain ⟨g, β, h⟩ := hτ σ hσ
    exact sign T hcv hξ hθ₀ hζ hζm hφ hV (τ σ) g β h (hLo.cm σ hσ)
  · by_cases hy : y = 0
    · rw [if_pos hy] at hφ
      obtain ⟨hφe, hθe⟩ := hφ
      refine ⟨X + X ^ (N - 1), hu, hul, ?_, fun p hp => ?_⟩
      · have hzm := eq_pow_pred_of_Tz_inv N hS hξinv hζ hζm
        rw [hφe, map_add, map_pow, aeval_X, ← LtL_MC_H.pic_pow T ζ (N - 1) ζm hzm]
        rfl
      · rw [hθe] at hp
        exact LtL_MC_F.sc_b hMP m' hl2 θ₀ hθ₀ p hp
    · rw [if_neg hy] at hφ
      obtain ⟨hφe, hθe⟩ := hφ
      refine ⟨X, hu, hul, ?_, fun p hp => ?_⟩
      · rw [hφe, aeval_X]
      · rw [hθe] at hp
        exact LtL_MC_F.sc_a hMP m' hl2 θ₀ hθ₀ p hp

end PadicSections.G.LocalCurveModels

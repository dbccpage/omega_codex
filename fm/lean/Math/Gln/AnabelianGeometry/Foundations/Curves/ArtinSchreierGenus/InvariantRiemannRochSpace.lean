import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.LinearPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.RiemannRochMembership
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.UnipotentAutomorphism
noncomputable section
open Classical
namespace PadicSections.G.PulledBackPlace
open PadicSections.B PadicSections.G.UniformizerUnderAutomorphism

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L]

theorem valuation_le_zpow_neg_three_iff (W : HPlace k L) {x u : L} (hu : u ≠ 0) :
    W.1.valuation x ≤ W.1.valuation u ^ (-(3 : ℤ)) ↔ x * u ^ 3 ∈ W.1 := by
  have h := le_iff W (a := x) (b := (u ^ 3)⁻¹) (inv_ne_zero (pow_ne_zero 3 hu))
  rw [inv_inv, map_inv₀, map_pow] at h
  rw [zpow_neg, ← h]; norm_cast

def comapPlace₃ (γ : L ≃ₐ[F] L) (Q : HPlace k L) : HPlace k L :=
  ⟨Q.1.comap (γ : L →+* L), fun c => by
      rw [ValuationSubring.mem_comap, RingHom.coe_coe, IsScalarTower.algebraMap_apply k F L,
        AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact Q.2.1 c,
    fun h => Q.2.2 (by
      ext y
      simp only [ValuationSubring.mem_top, iff_true]
      have : γ.symm y ∈ Q.1.comap (γ : L →+* L) := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap, RingHom.coe_coe, AlgEquiv.apply_symm_apply] at this
      exact this)⟩

theorem comapPlace₃_mem (γ : L ≃ₐ[F] L) (Q : HPlace k L) (x : L) : x ∈ (comapPlace₃ γ Q).1 ↔ γ x ∈ Q.1 := Iff.rfl

theorem comapPlace₃_over (γ : L ≃ₐ[F] L) (Q : HPlace k L) :
    (comapPlace₃ γ Q).1.comap (algebraMap F L) = Q.1.comap (algebraMap F L) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, comapPlace₃_mem, AlgEquiv.commutes]

theorem inL_sub {D : HDiv k L} {a b : L} (ha : InL D a) (hb : InL D b) : InL D (a - b) :=
  fun Q s hs => (Valuation.map_sub _ _ _).trans (max_le (ha Q s hs) (hb Q s hs))

theorem inL_map (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    (huniq : ∀ W' : HPlace k L, W'.1.comap (algebraMap F L) = V.1 → W' = W)
    (hunif : ∀ Q : HPlace k L, ∃ s : L, IsUnif Q s) (γ : L ≃ₐ[F] L) {h : L}
    (hh : InL (Finsupp.single W 3) h) : InL (Finsupp.single W 3) (γ h) := by
  obtain ⟨t', ht'⟩ := hunif W
  have hWγ : comapPlace₃ γ W = W := huniq _ ((comapPlace₃_over γ W).trans hW)
  have hmem : ∀ x, γ.toRingEquiv x ∈ W.1 ↔ x ∈ W.1 := fun x => by
    show γ x ∈ W.1 ↔ x ∈ W.1
    rw [← comapPlace₃_mem γ W x, hWγ]
  have hs := unif_map W γ.toRingEquiv hmem ht'
  rw [inL_single_iff W 3 hunif ht'] at hh
  rw [inL_single_iff W 3 hunif hs]
  refine ⟨fun Q hQ => ?_, ?_⟩
  · have hne : comapPlace₃ γ Q ≠ W := by
      intro he
      apply hQ
      exact huniq Q ((comapPlace₃_over γ Q).symm.trans (he ▸ hW))
    exact hh.1 _ hne
  · have h2 := (valuation_le_zpow_neg_three_iff W (unif_ne W ht')).1 hh.2
    rw [valuation_le_zpow_neg_three_iff W (unif_ne W hs)]
    have := (hmem _).2 h2
    simpa [map_mul, map_pow] using this

end PadicSections.G.PulledBackPlace

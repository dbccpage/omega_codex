import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorConjugacy

open B FrattiniFrame CanonicalInertiaGenerator

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem canonicalGenerator_conj₂ (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W W' : towerPlace k L A l S)
    (g : towerGaloisGroup₂ k L A l S) (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) :
    cw z W' = g * cw z W * g⁻¹ :=
  (canonical_inertia_generators k L A l S hb z hz W').1.unique (twCan_cw hb hz W')
    (twCanConj k L A l S hb z hz W W' g _ h (twCan_cw hb hz W))

theorem can_cls (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (V : HPlace k L)
    (W1 : towerPlace k L A l S) (hW1 : W1.1.comap (algebraMap L _) = V.1) (b J : ℕ)
    (x : towerGaloisGroup₂ k L A l S ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) :
    (∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 ∧ ∃ β : ℕ,
        x = QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (cw z W) ^ (1 + l ^ b * β)) ↔
      ∃ y, ∃ β : ℕ, x = y * QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) (cw z W1) ^ (1 + l ^ b * β) * y⁻¹ := by
  constructor
  · rintro ⟨W, hW, β, rfl⟩
    obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main L (twT k L A l S) (tower_isGalois k L A l S) W1.1 W.1
      (fun a => by
        have h1 : algebraMap L _ a ∈ W1.1 ↔ a ∈ W1.1.comap (algebraMap L _) := Iff.rfl
        have h2 : algebraMap L _ a ∈ W.1 ↔ a ∈ W.1.comap (algebraMap L _) := Iff.rfl
        rw [h1, h2, hW, hW1])
    have hc := canonicalGenerator_conj₂ hb hz W1 W σ (fun a => by
      have := hσ (σ.symm a); rwa [AlgEquiv.apply_symm_apply] at this)
    refine ⟨QuotientGroup.mk' _ σ, β, ?_⟩
    rw [hc, ← conj_pow, map_mul, map_mul, map_inv]
  · rintro ⟨y, β, rfl⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective (frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l J) y
    refine ⟨LimitLayerStabilizers.galoisActPlace σ W1, (LimitLayerStabilizers.galoisActPlace_comap σ W1).trans hW1, β, ?_⟩
    rw [canonicalGenerator_conj₂ hb hz W1 (LimitLayerStabilizers.galoisActPlace σ W1) σ (fun a => LimitLayerStabilizers.galoisActPlace_mem σ W1 a),
      ← conj_pow, map_mul, map_mul, map_inv]

end CanonicalGeneratorConjugacy
end G
end PadicSections

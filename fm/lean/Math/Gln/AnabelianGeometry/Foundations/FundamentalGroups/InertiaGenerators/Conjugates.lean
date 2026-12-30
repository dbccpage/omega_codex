import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.CanonicalGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.ConjugacyStableSet
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ConjugacyClass
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorsOverPlace

open B FrattiniFrame CyclicSubgroupClosure ConjugacyStableCyclicCoset LimitLayerStabilizers

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem base_of (h : twTowHyp k L A l S) : twBase k L A l :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

def HasY (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b : ℕ)
    (S : Set (HPlace k L)) : Prop :=
  ∀ (W : towerPlace k L A l S), twOverSet k L S _ W.1 →
    ∀ (V : HPlace k L), W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
      ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1

variable (hT : twTowHyp k L A l S) {b : ℕ} (hY : HasY k L A l b S) {z : ℕ → k} (hz : twRoots k l z)
include hT hY hz

theorem canonicalGenerator_iff_mem_coset_at_place (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1) (si : towerGaloisGroup₂ k L A l S) :
    IsCanonicalGeneratorAtLevel l b (z b) W si ↔ ∃ w ∈ zc (CanonicalInertiaGenerator.cw z W ^ (l ^ b)), si = CanonicalInertiaGenerator.cw z W * w := by
  have hb := base_of hT
  have hc := CanonicalInertiaGenerator.twCan_cw hb hz W
  have hst : twStab W = zc (CanonicalInertiaGenerator.cw z W) := ((canonical_inertia_generators k L A l S hb z hz W).2 _ hc)
  obtain ⟨V, -, hV⟩ := id hW
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hT.2.2.1 V
  obtain ⟨y, hy0, hy⟩ := hY W hW V hV t ht
  exact CanonicalInertiaGenerators.canonicalGenerator_iff_mem_coset hT.2.2.2.2.1 (hz b).1 hT.2.2.2.2.2.1.pos (CanonicalGeneratorUniqueness.isCanonicalGeneratorAtLevel_of_canonical hc b) hst hV ht hy0 hy si

theorem canSet_orbit (V : HPlace k L) (hVS : V ∈ S) (W₀ : towerPlace k L A l S)
    (hW₀ : W₀.1.comap (algebraMap L _) = V.1) :
    {si | ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 ∧ IsCanonicalGeneratorAtLevel l b (z b) W si} =
      {x | ∃ τ : towerGaloisGroup₂ k L A l S, ∃ w ∈ zc (CanonicalInertiaGenerator.cw z W₀ ^ (l ^ b)),
        x = τ * (CanonicalInertiaGenerator.cw z W₀ * w) * τ⁻¹} := by
  ext x
  constructor
  · rintro ⟨W, hW, hx⟩
    obtain ⟨w, hw, rfl⟩ := (canonicalGenerator_iff_mem_coset_at_place hT hY hz W ⟨V, hVS, hW⟩ x).1 hx
    obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S (base_of hT) W₀ W (by rw [hW, hW₀])
    have hc := CanonicalGeneratorConjugacy.canonicalGenerator_conj₂ (base_of hT) hz W₀ W g hg
    have hw' : w ∈ (zc (CanonicalInertiaGenerator.cw z W ^ (l ^ b)) : Set (towerGaloisGroup₂ k L A l S)) := hw
    rw [hc, conj_pow, ← conj_image_cyclicClosure] at hw'
    obtain ⟨w', hw'', rfl⟩ := hw'
    exact ⟨g, w', hw'', by rw [hc]; group⟩
  · rintro ⟨τ, w, hw, rfl⟩
    have hW : (galoisActPlace τ W₀).1.comap (algebraMap L _) = V.1 := (galoisActPlace_comap τ W₀).trans hW₀
    refine ⟨galoisActPlace τ W₀, hW, ?_⟩
    have hc := CanonicalGeneratorConjugacy.canonicalGenerator_conj₂ (base_of hT) hz W₀ (galoisActPlace τ W₀) τ (galoisActPlace_mem τ W₀)
    rw [canonicalGenerator_iff_mem_coset_at_place hT hY hz (galoisActPlace τ W₀) ⟨V, hVS, hW⟩]
    refine ⟨τ * w * τ⁻¹, ?_, by rw [hc]; group⟩
    show _ ∈ (zc (CanonicalInertiaGenerator.cw z (galoisActPlace τ W₀) ^ (l ^ b)) : Set (towerGaloisGroup₂ k L A l S))
    rw [hc, conj_pow, ← conj_image_cyclicClosure]
    exact ⟨w, hw, rfl⟩

theorem canonicalGenerator_ne_one (hb1 : 1 < l ^ b) (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1)
    {si : towerGaloisGroup₂ k L A l S} (h : IsCanonicalGeneratorAtLevel l b (z b) W si) : si ≠ 1 := by
  rintro rfl
  obtain ⟨V, -, hV⟩ := id hW
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hT.2.2.1 V
  obtain ⟨y, hy0, hy⟩ := hY W hW V hV t ht
  have h1 := h.2 V hV t ht 1 y hy0 hy
  have h2 : W.1.valuation ((algebraMap L (twT k L A l S)).comp (algebraMap k L) 1 -
      (algebraMap L (twT k L A l S)).comp (algebraMap k L) (z b)) < 1 := by
    simpa [div_self hy0] using h1
  have := CanonicalGeneratorTransport₂.const_eq ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) W.1
    (fun c => W.2.2 c) _ _ h2
  exact (hz b).1.ne_one hb1 this.symm

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit hY hz in
theorem sep_norm (hsep : InertiaGroupsSeparated) (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1)
    {κ x : towerGaloisGroup₂ k L A l S} (hx : x ∈ twStab W) (hx1 : x ≠ 1) (hκ : κ * x * κ⁻¹ ∈ twStab W) :
    κ ∈ twStab W := by
  have hmem : κ * x * κ⁻¹ ∈ twStab (galoisActPlace κ W) := fun a => by
    rw [galoisActPlace_mem, galoisActPlace_mem]
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact hx (κ.symm a)
  by_cases hWW : galoisActPlace κ W = W
  · intro a
    have h1 : κ a ∈ (galoisActPlace κ W).1 ↔ κ a ∈ W.1 := by rw [hWW]
    rw [galoisActPlace_mem, AlgEquiv.symm_apply_apply] at h1
    exact h1.symm
  · obtain ⟨V, hV, hVW⟩ := hW
    have h2 := (hsep k L A l S hT).2 W (galoisActPlace κ W) ⟨V, hV, hVW⟩
      ⟨V, hV, (galoisActPlace_comap κ W).trans hVW⟩ (Ne.symm hWW)
    have h3 : κ * x * κ⁻¹ ∈ twStab W ⊓ twStab (galoisActPlace κ W) := ⟨hκ, hmem⟩
    rw [h2, Subgroup.mem_bot] at h3
    exact absurd (by simpa using h3) hx1

end CanonicalGeneratorsOverPlace
end G
end PadicSections

end

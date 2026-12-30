import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorTransport₃

open B FrattiniFrame CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
  {thK : k ≃+* k'} {thL : L ≃+* L'}

theorem unif_of {V : HPlace k L} {V' : HPlace k' L'} (hV : PlacesCorrespond thL V V') {t : L} :
    IsUnif V t → IsUnif V' (thL t) := by
  rintro ⟨h1, h2⟩
  refine ⟨(valuation_lt_one_iff_map_of_mem_iff thL hV t).1 h1, fun a' ha' => ?_⟩
  have h3 : V.1.valuation (thL.symm a') < 1 := by
    rw [valuation_lt_one_iff_map_of_mem_iff thL hV, RingEquiv.apply_symm_apply]; exact ha'
  have h4 := (valuation_le_iff_map_of_mem_iff thL hV _ _).1 (h2 _ h3)
  rwa [RingEquiv.apply_symm_apply] at h4

def placePullback (hk : Compat thK thL) (V' : HPlace k' L') : HPlace k L :=
  ⟨valuationSubringMap thL.symm V'.1, fun c => by
      change thL.symm.symm (algebraMap k L c) ∈ V'.1
      exact (show thL (algebraMap k L c) ∈ V'.1 by rw [hk]; exact V'.2.1 _),
    fun h => V'.2.2 ((valuationSubring_eq_top_iff_of_mem_iff thL (W := valuationSubringMap thL.symm V'.1) (W' := V'.1) fun _ => Iff.rfl).1 h)⟩

theorem placePullback_plC (hk : Compat thK thL) (V' : HPlace k' L') : PlacesCorrespond thL (placePullback hk V') V' :=
  fun _ => Iff.rfl

section
variable {l b : ℕ} {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}

theorem isCanonicalGeneratorAtLevel_conjAutMulEquiv (hk : Compat thK thL) (tE : twT k L A l S ≃+* twT k' L' A' l S')
    (hc : Compat thL tE) {W : towerPlace k L A l S} {W' : towerPlace k' L' A' l S'} (hR : PlR tE W W')
    (ze : k) (si : towerGaloisGroup₂ k L A l S) :
    IsCanonicalGeneratorAtLevel l b ze W si → IsCanonicalGeneratorAtLevel l b (thK ze) W' (conjAutMulEquiv thL tE hc si) := by
  rintro ⟨h1, h2⟩
  refine ⟨by rw [← stab_map tE hc hR]; exact ⟨si, h1, rfl⟩, fun V' hV' t' ht' m y' hy' hv => ?_⟩
  have hV := placePullback_plC hk V'
  have hWV := (comap_iff tE hc hR hV).2 hV'
  have ht := unif_of (placesCorrespond_symm hV) ht'
  have hy : tE.symm y' ≠ 0 := by simpa using hy'
  have e1 : tE (tE.symm y' ^ (l ^ b) * algebraMap L _ (thL.symm t') ^ (-m)) =
      y' ^ (l ^ b) * algebraMap L' _ t' ^ (-m) := by
    rw [map_mul, map_pow, map_zpow₀, hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have h3 := h2 (placePullback hk V') hWV (thL.symm t') ht m (tE.symm y') hy (by
    rw [valuation_eq_one_iff_map_of_mem_iff tE hR, e1]; exact hv)
  rw [valuation_lt_one_iff_map_of_mem_iff tE hR] at h3
  have e2 : tE (si (tE.symm y') / tE.symm y' - algebraMap L _ (algebraMap k L ze) ^ m) =
      (conjAutMulEquiv thL tE hc si) y' / y' - algebraMap L' _ (algebraMap k' L' (thK ze)) ^ m := by
    rw [map_sub, map_div₀, map_zpow₀, hc, hk, RingEquiv.apply_symm_apply, conjAutMulEquiv_apply]
  rwa [e2] at h3

end

end CanonicalGeneratorTransport₃
end G
end PadicSections

import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.TwoPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlacesOverLayer

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twoH (hT : twTowHyp k L A l S) (b : ℕ) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ (V1 V2 : HPlace k (towerLayerField H)), V1 ∈ layerPlaces₂ H → V2 ∈ layerPlaces₂ H → V1 ≠ V2 →
    ∀ (W : towerPlace k L A l S), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V1.1 →
    ∀ t : L, t ≠ 0 →
      ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1 := by
  letI := layerConstantAlgebra H
  intro V1 V2 hV1 hV2 hne W hW t ht0
  obtain ⟨hk, hFb, hL, hA, halg, hl, hl0, -⟩ := hT
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  have base := PadicSections.V.CBaseT_base k (towerLayerField H) hF
  set tK : towerLayerField H := algebraMap L (towerLayerField H) t with htKdef
  have htK : tK ≠ 0 := (map_ne_zero _).2 ht0
  obtain ⟨Dt, hDt⟩ := base.2.2.1 tK htK
  obtain ⟨π, hπ⟩ := base.2.1 V1
  set e : ℤ := Dt V1
  set X : HDiv k (towerLayerField H) := e • (Finsupp.single V1 1 - Finsupp.single V2 1) with hXdef
  have hX : X ∈ DegreeZeroDivisors k (towerLayerField H) := by
    show degHom k (towerLayerField H) X = 0
    rw [hXdef, map_zsmul, map_sub]
    show e • (HDiv.deg _ - HDiv.deg _) = 0
    have d1 : ∀ V : HPlace k (towerLayerField H), HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
      intro V
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp), base.2.2.2.2.2.1 V]
      simp
    rw [d1, d1, sub_self, smul_zero]
  have hN : 1 ≤ l ^ b := Nat.one_le_pow _ _ hl.pos
  have hN0 : ((l ^ b : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hl0
  obtain ⟨yP, hyP⟩ := PadicSections.K.ClTorDivP_main k (towerLayerField H) (Or.inr hFb) hF (l ^ b) hN hN0
    (QuotientAddGroup.mk ⟨X, hX⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective yP
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hyP
  obtain ⟨f, hf, hfD⟩ := hyP
  set N : ℤ := ((l ^ b : ℕ) : ℤ)
  have hfD' : IsDivOf k (towerLayerField H) f (-(N • (E : HDiv k (towerLayerField H))) + X) := by
    convert hfD using 1
    skip
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hK := towerKummerTheory_of_layerTowerEqTower twLayer k L A l S hB z hz H hH b
  obtain ⟨y, hy⟩ := hK.1 (Units.mk0 f hf) ⟨_, hfD', fun U hU => by
    have h1 : U ≠ V1 := fun h => hU (h ▸ hV1)
    have h2 : U ≠ V2 := fun h => hU (h ▸ hV2)
    simp [hXdef, h1.symm, h2.symm, N]⟩
  have hy' : y ^ (l ^ b) = algebraMap (towerLayerField H) (twT k L A l S) f := hy
  have hπ0 : π ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero V1 hπ; rw [h0, map_zero]
  have hv0 : V1.1.valuation π ≠ 0 := Voc_unif_ne_zero V1 hπ
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy'
    exact hf ((algebraMap (towerLayerField H) (twT k L A l S)).injective (by rw [← hy', map_zero]))
  set n : ℤ := (E : HDiv k (towerLayerField H)) V1
  refine ⟨y * algebraMap (towerLayerField H) _ π ^ n, mul_ne_zero hy0 (zpow_ne_zero _ ((map_ne_zero _).2 hπ0)), ?_⟩
  have hLt : algebraMap L (twT k L A l S) t = algebraMap (towerLayerField H) (twT k L A l S) tK := rfl
  have hpow : (y * algebraMap (towerLayerField H) (twT k L A l S) π ^ n) ^ (l ^ b) *
      algebraMap L (twT k L A l S) t ^ (-1 : ℤ) =
      algebraMap (towerLayerField H) (twT k L A l S) (f * π ^ (n * N) * tK ^ (-1 : ℤ)) := by
    rw [mul_pow, hy', hLt, map_mul, map_mul, map_zpow₀, map_zpow₀, zpow_mul]
    congr 2
    rw [show N = ((l ^ b : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hpow]
  apply TwoPlaceKummerRoot.val_one W.1 V1 hW
  have hc : ((-(N • (E : HDiv k (towerLayerField H))) + X : HDiv k (towerLayerField H)) V1) = -(N * n) + e := by
    simp [hXdef, Finsupp.single_apply, hne, n]
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hfD' V1 π hπ, hc, hDt V1 π hπ, ← zpow_mul,
    ← zpow_add₀ hv0, ← zpow_add₀ hv0]
  rw [show -(N * n) + e + n * N + e * -1 = 0 by ring, zpow_zero]

end TwoPlacesOverLayer
end G
end PadicSections

end

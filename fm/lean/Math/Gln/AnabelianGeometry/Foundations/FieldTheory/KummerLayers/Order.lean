import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.ValuationCongruences
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.CongruentConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.ValuationChainUnion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerCharacterAtPlaceEqOrder_of_roots_of_index (hR : LayerKummerRootsInTower) (hI : KummerRamificationIndex) : KummerCharacterAtPlaceEqOrder := by
  intro k L A _ _ _ _ _ l S hB z hz H hH c
  letI := layerConstantAlgebra H
  intro f hf ch hrel W si hcan V hWV
  obtain ⟨b, hb, hval⟩ := hI k L A l S hB z hz H hH W si hcan V hWV
  obtain ⟨y, hy⟩ := hR k L A l S hB H hH c f hf
  obtain ⟨hk, hLf, hAc, hAlg, hl, hlk⟩ := hB
  have : IsAlgClosed k := hk
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hsetne : {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Nat.sInf_empty] at hb
    exact pow_ne_zero b hl.ne_zero hb.symm
  have hemem := Nat.sInf_mem hsetne
  rw [hb] at hemem
  have hsiH : si ^ (l ^ b) ∈ H := by simpa using hemem.2
  have hev : sdEval H ch (placeElement₂ H si 1) = Multiplicative.toAdd (ch ⟨si ^ (l ^ b), hsiH⟩) := by
    have hpl : placeElement₂ H si 1 = si ^ (l ^ b) := by
      unfold placeElement₂; rw [hb]; simp
    rw [hpl]; unfold sdEval; rw [dif_pos hsiH]
  rw [hev]
  have hζ := isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact f.ne_zero (Subtype.ext hy.symm)
  set j := (Multiplicative.toAdd (ch ⟨si ^ (l ^ b), hsiH⟩)).val with hj
  have hsiy : (si ^ (l ^ b)) y = algebraMap L _ (algebraMap k L (z c)) ^ j * y :=
    hrel ⟨si ^ (l ^ b), hsiH⟩ y hy
  have hFun := isFunField_openLayer hk hLf H hH
  obtain ⟨tV, htV⟩ := (PadicSections.V.CBaseT_base k (towerLayerField H) hFun).2.1 V
  obtain ⟨D, hD, -⟩ := hf
  set m := PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) V with hm
  have hordV : V.1.valuation (f : towerLayerField H) = V.1.valuation tV ^ m :=
    PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec htV (hD V tV htV) tV htV
  have hvtV := Voc_unif_ne_zero V htV
  have htV0 : tV ≠ 0 := fun h0 => hvtV (by rw [h0, map_zero])
  have hAlgT : Algebra.IsAlgebraic L (twT k L A l S) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (hAlg.isAlgebraic (x : A))⟩
  let x : HPlace k L := ⟨W.1.comap (algebraMap L (twT k L A l S)),
    fun c => ValuationSubring.mem_comap.mpr (W.2.2 c), valuationSubring_comap_ne_top_of_isAlgebraic₃ W.1 W.2.1⟩
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hLf).2.1 x
  have hvt := Voc_unif_ne_zero x ht
  have ht0 : t ≠ 0 := fun h0 => hvt (by rw [h0, map_zero])
  have hunitV : V.1.valuation ((f : towerLayerField H) * tV ^ (-m)) = 1 := by
    rw [map_mul, map_zpow₀, hordV, ← zpow_add₀ hvtV, add_neg_cancel, zpow_zero]
  have hu0 : (f : towerLayerField H) * tV ^ (-m) ≠ 0 := mul_ne_zero f.ne_zero (zpow_ne_zero _ htV0)
  have hunitW := valuation_map_eq_one_of_comap_eq (algebraMap (towerLayerField H) (twT k L A l S)) W.1 V.1 hWV hu0 hunitV
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀] at hunitW
  have hne : W.1.valuation (algebraMap (towerLayerField H) (twT k L A l S) tV) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr htV0)
  have hWf : W.1.valuation (algebraMap (towerLayerField H) _ (f : towerLayerField H)) =
      W.1.valuation (algebraMap (towerLayerField H) (twT k L A l S) tV) ^ m := by
    rw [zpow_neg, mul_inv_eq_one₀ (zpow_ne_zero _ hne)] at hunitW
    exact hunitW
  have hWt : W.1.valuation ((algebraMap (towerLayerField H) (twT k L A l S) tV) ^ (l ^ b)) =
      W.1.valuation (algebraMap L _ t) := hval tV htV x rfl t ht
  have hcanH : W.1.valuation (y ^ (l ^ (c + b)) * algebraMap L _ t ^ (-m)) = 1 := by
    rw [pow_add, pow_mul, hy, map_mul, map_zpow₀, map_pow,
      show ((f : towerLayerField H) : twT k L A l S) = algebraMap (towerLayerField H) _ (f : towerLayerField H) from rfl, hWf,
      ← hWt, map_pow]
    generalize W.1.valuation (algebraMap (towerLayerField H) (twT k L A l S) tV) = a at hne ⊢
    rw [← zpow_natCast, ← zpow_natCast a, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hne,
      show m * ((l ^ b : ℕ) : ℤ) + ((l ^ b : ℕ) : ℤ) * -m = 0 by ring, zpow_zero]
  have hcong := hcan.2 x rfl t ht (c + b) m y hy0 hcanH
  have hstab : ∀ a, si a ∈ W.1 ↔ a ∈ W.1 := hcan.1
  have hkW : ∀ c0 : k, ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) c0 ∈ W.1 :=
    fun c0 => W.2.2 c0
  have hne' : z (c + b) ≠ 0 := (hz (c + b)).1.ne_zero (pow_ne_zero _ hl.ne_zero)
  have hv' : W.1.valuation (algebraMap L (twT k L A l S) (algebraMap k L (z (c + b)))) = 1 :=
    valuation_const_eq_one₅ ((algebraMap L _).comp (algebraMap k L)) W.1 hkW hne'
  have hw : si (algebraMap L (twT k L A l S) (algebraMap k L (z (c + b))) ^ m) =
      algebraMap L (twT k L A l S) (algebraMap k L (z (c + b))) ^ m := by
    rw [map_zpow₀, tower_aut_fixes_const]
  have hw1 : W.1.valuation (algebraMap L (twT k L A l S) (algebraMap k L (z (c + b))) ^ m) = 1 := by
    rw [map_zpow₀, hv', one_zpow]
  have hiter := valuation_pow_ratio_sub_pow_lt_one W.1 si hstab hw hw1 hy0 hcong (l ^ b)
  rw [hsiy, mul_div_cancel_right₀ _ hy0] at hiter
  have hpowz : (algebraMap L (twT k L A l S) (algebraMap k L (z (c + b))) ^ m) ^ (l ^ b) =
      (algebraMap L (twT k L A l S) (algebraMap k L (z c))) ^ m := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, ← map_pow,
      rootSystem_add_pow_eq hz c b]
  rw [hpowz] at hiter
  have hzk : z c ^ j = z c ^ m := by
    apply const_eq_of_valuation_sub_lt_one ((algebraMap L _).comp (algebraMap k L)) W.1 hkW
    simpa [map_zpow₀, map_pow] using hiter
  have := zmod_cast_eq_of_primitiveRoot_pow_eq_zpow (hz c).1 j m hzk
  rw [← this, hj, ZMod.natCast_zmod_val]

end G
end PadicSections

end

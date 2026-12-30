import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.OrderNotDivisible

noncomputable section

namespace PadicSections
namespace G

open B

section Hen
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem coe_geometricLevelField_eq_sub_one_mul (H : Subgroup (proLGeometricGroup ka K l)) (a b : proLLayerConstants (geometricLevelField H)) :
    ((((a - 1) * b : proLLayerConstants (geometricLevelField H)) : geometricLevelField H) : proL ka K l) =
      ((((a : geometricLevelField H)) : proL ka K l) - 1) * (((b : geometricLevelField H)) : proL ka K l) := by
  rw [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul,
    AddSubgroupClass.coe_sub, OneMemClass.coe_one]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem not_dvd_ord_of_moves_root (hL : GeometricLevelProperties) (hl : l.Prime) (hlk : (l : ka) ≠ 0) (hK : IsFunField ka K)
    (H : Subgroup (proLGeometricGroup ka K l)) (hH : IsKrullOpenSubgroup H) (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l))
    (hE : geometricLevelField H ≤ E) (Ut : ValuationSubring (proL ka K l)) (hUt : Ut ≠ ⊤) (f : geometricLevelField H)
    (y : proL ka K l) (hy : y ^ l = (f : proL ka K l)) (hyE : y ∈ E) (j : proLGeometricGroup ka K l)
    (hj : j ∈ H) (hjU : valuationSubringRestrict E (valuationSubringGaloisImage j Ut) = valuationSubringRestrict E Ut) (hjy : j y ≠ y)
    (m : ℤ) (hm : HasOrderAtValuation (valuationSubringRestrict (geometricLevelField H) Ut) f m) : ¬ (l : ℤ) ∣ m := by
  obtain ⟨hac, hF, hk⟩ := proLLayerConstants_mem_valuationSubring hL hK H hH
  haveI := hac
  have hx : valuationSubringRestrict (geometricLevelField H) Ut ≠ ⊤ := fun h => hUt (((hL.res ka K l hK H hH).1 Ut).1 h)
  have hf0 : f ≠ 0 := aRes5H5_ne_zero hx hm
  rintro ⟨n, rfl⟩
  obtain ⟨t, ht1, htm, hvf⟩ := hm
  have ht0 : t ≠ 0 := by
    intro h0; apply aRes5H1_unif_ne hx htm; rw [h0, map_zero]
  set x := valuationSubringRestrict (geometricLevelField H) Ut with hxdef
  have hT := tGenLeaf (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) hac hF hk
  let P : HPlace (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) := ⟨x, hk x, hx⟩
  set u : geometricLevelField H := f * t ^ (-((l : ℤ) * n)) with hu
  have hvt0 : x.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hvu : x.valuation u = 1 := by
    rw [hu, map_mul, map_zpow₀, hvf, ← zpow_add₀ hvt0, add_neg_cancel, zpow_zero]
  have huV : u ∈ P.1 := (x.valuation_le_one_iff u).1 hvu.le
  obtain ⟨c, hc⟩ := degreeOnePlace_res P (hT.deg_one P) u huV
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : x.valuation (u - algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) 0) < 1 := hc
    rw [map_zero, sub_zero] at h0
    exact absurd hvu (ne_of_lt h0)
  letI : Algebra (proLLayerConstants (geometricLevelField H)) (proL ka K l) :=
    ((algebraMap (geometricLevelField H) (proL ka K l)).comp (algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H))).toAlgebra
  have ecM : ((algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) c : geometricLevelField H) : proL ka K l) =
      algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) c := rfl
  have hcM : Ut.valuation ((u : proL ka K l) - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) c) < 1 := by
    have := (valuationSubringRestrict_valuation_lt_one_iff (geometricLevelField H) Ut (u - algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) c)).1 hc
    rwa [AddSubgroupClass.coe_sub, ecM] at this
  have hz : ∀ (s : geometricLevelField H) (z : ℤ), ((s ^ z : geometricLevelField H) : proL ka K l) = (s : proL ka K l) ^ z :=
    fun s z => map_zpow₀ (geometricLevelField H).val s z
  obtain ⟨ρ, hρ⟩ : ∃ ρ : proL ka K l, ρ = y * (t : proL ka K l) ^ (-n) := ⟨_, rfl⟩
  have hρl : ρ ^ l = (u : proL ka K l) := by
    rw [hρ, hu, mul_pow, hy, MulMemClass.coe_mul, hz, ← zpow_natCast, ← zpow_mul]
    congr 2; ring
  have hroot : Ut.valuation (ρ ^ l - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) c) < 1 := by
    rw [hρl]; exact hcM
  obtain ⟨d, hd, hρd⟩ := degreeOnePlace_root Ut hl.ne_zero c ρ hroot
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hf0; apply Subtype.ext
    rw [← hy, zero_pow hl.ne_zero]; rfl
  have hd0 : d ≠ 0 := by rintro rfl; apply hc0; rw [← hd, zero_pow hl.ne_zero]
  have hjf : j (f : proL ka K l) = f := apply_geometricLevelField_eq_of_mem hj f
  have hjt : j (t : proL ka K l) = t := apply_geometricLevelField_eq_of_mem hj t
  have hjd : j (algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d) =
      algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d := apply_geometricLevelField_eq_of_mem hj (d : geometricLevelField H)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : proL ka K l, ζ = j y / y := ⟨_, rfl⟩
  have hjy' : j y = ζ * y := by rw [hζ, div_mul_cancel₀ _ hy0]
  have hζl : ζ ^ l = 1 := by
    rw [hζ, div_pow, ← map_pow, hy, hjf, div_self (by rw [← hy]; exact pow_ne_zero _ hy0)]
  have hζ1 : ζ ≠ 1 := by intro h1; apply hjy; rw [hjy', h1, one_mul]
  obtain ⟨ζk, hζk⟩ := exists_proLLayerConstants_coe_eq hL H (isProLTowerConstant_of_pow_eq_one hl hlk ζ hζl)
  have hζk' : algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) ζk = ζ := hζk
  have hjρ : j ρ = ζ * ρ := by rw [hρ, map_mul, map_zpow₀, hjt, hjy', mul_assoc]
  have htE : (t : proL ka K l) ∈ E := hE t.2
  have hdE : algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d ∈ E := hE (d : geometricLevelField H).2
  have hζE : ζ ∈ E := by rw [← hζk]; exact hE (ζk : geometricLevelField H).2
  have hρE : ρ ∈ E := by
    rw [hρ]; exact E.mul_mem hyE (by rw [← hz]; exact hE (t ^ (-n)).2)
  obtain ⟨a, ha⟩ : ∃ a : proL ka K l, a = ρ - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d := ⟨_, rfl⟩
  have hja : j a = ζ * ρ - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d := by
    rw [ha, map_sub, hjρ, hjd]
  have hjaE : j a ∈ E := by rw [hja]; exact E.sub_mem (E.mul_mem hζE hρE) hdE
  have hva : Ut.valuation a < 1 := by rw [ha]; exact hρd
  have hvja : Ut.valuation (j a) < 1 := by
    by_cases hja0 : j a = 0
    · rw [hja0, map_zero]; exact zero_lt_one
    have ha0 : a ≠ 0 := fun h => hja0 (by rw [h, map_zero])
    rw [valuation_lt_one_iff_inv_not_mem₅ Ut hja0]
    intro hmem
    have h2 : (⟨(j a)⁻¹, E.inv_mem hjaE⟩ : E) ∈ valuationSubringRestrict E (valuationSubringGaloisImage j Ut) := by rw [hjU]; exact hmem
    rw [mem_valuationSubringRestrict_iff, mem_valuationSubringGaloisImage_iff] at h2
    change j.symm (j a)⁻¹ ∈ Ut at h2
    rw [map_inv₀, AlgEquiv.symm_apply_apply] at h2
    exact ((valuation_lt_one_iff_inv_not_mem₅ Ut ha0).1 hva) h2
  have hζv : Ut.valuation ζ = 1 := valuation_eq_one_of_pow_eq_one₈ Ut hl.ne_zero hζl
  have key : (ζ - 1) * algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d =
      (ζ * ρ - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d) -
        ζ * (ρ - algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d) := by ring
  have hlt : Ut.valuation ((ζ - 1) * algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [← hja]; exact hvja
    · rw [map_mul, hζv, one_mul, ← ha]; exact hva
  have he : ((ζk - 1) * d : proLLayerConstants (geometricLevelField H)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.2 fun h => hζ1 ?_) hd0
    rw [← hζk', h, map_one]
  have hVk : ∀ c : proLLayerConstants (geometricLevelField H), algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) c ∈ Ut :=
    fun c => hk (valuationSubringRestrict (geometricLevelField H) Ut) c
  have h3 : Ut.valuation (algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) ((ζk - 1) * d)) = 1 :=
    degreeOnePlace_const (k := proLLayerConstants (geometricLevelField H)) (F := proL ka K l) Ut hVk he
  have e3 : algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) ((ζk - 1) * d) =
      (ζ - 1) * algebraMap (proLLayerConstants (geometricLevelField H)) (proL ka K l) d := by
    rw [← hζk]
    exact coe_geometricLevelField_eq_sub_one_mul H ζk d
  rw [e3] at h3
  exact absurd h3 (ne_of_lt hlt)

end Hen

end G
end PadicSections

end

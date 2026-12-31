import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.StabilizerMovesRoot
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues

noncomputable section
namespace PadicSections
namespace G
open B

section Hen
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem aRes5H6_main (hl : l.Prime) (hlk : (l : ka) ≠ 0) (hK : IsFunField ka K)
    (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H) (E : IntermediateField K (M ka K l))
    (hE : FixedFieldInfDelta H ≤ E) (Ut : ValuationSubring (M ka K l)) (hUt : Ut ≠ ⊤) (f : FixedFieldInfDelta H)
    (y : M ka K l) (hy : y ^ l = (f : M ka K l)) (hyE : y ∈ E) (j : Gal ka K l)
    (hj : j ∈ H ⊓ Delta ka K l) (hjU : restrictValuationSubring E (galoisImageValuationSubring j Ut) = restrictValuationSubring E Ut) (hjy : j y ≠ y)
    (m : ℤ) (hm : HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta H) Ut) f m) : ¬ (l : ℤ) ∣ m := by
  letI := FixedFieldConstantsAlgebra H
  obtain ⟨hac, hF, hk⟩ := aRes5H2_lev ka K l hK H hH
  have hx : restrictValuationSubring (FixedFieldInfDelta H) Ut ≠ ⊤ := fun h => hUt (((tResLeaf ka K l hK H hH).1 Ut).1 h)
  have hf0 : f ≠ 0 := aRes5H5_ne_zero hx hm
  rintro ⟨n, rfl⟩
  obtain ⟨t, ht1, htm, hvf⟩ := hm
  have ht0 : t ≠ 0 := by
    intro h0; apply aRes5H1_unif_ne hx htm; rw [h0, map_zero]
  set x := restrictValuationSubring (FixedFieldInfDelta H) Ut with hxdef
  have hT := tGenLeaf (AkM ka K l) (FixedFieldInfDelta H) hac hF hk
  let P : HPlace (AkM ka K l) (FixedFieldInfDelta H) := ⟨x, hk x, hx⟩
  set u : FixedFieldInfDelta H := f * t ^ (-((l : ℤ) * n)) with hu
  have hvt0 : x.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hvu : x.valuation u = 1 := by
    rw [hu, map_mul, map_zpow₀, hvf, ← zpow_add₀ hvt0, add_neg_cancel, zpow_zero]
  have huV : u ∈ P.1 := (x.valuation_le_one_iff u).1 hvu.le
  obtain ⟨c, hc⟩ := degreeOnePlace_res P (hT.deg_one P) u huV
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hc
    exact absurd hvu (ne_of_lt hc)
  haveI := hac
  have ecM : ((algebraMap (AkM ka K l) (FixedFieldInfDelta H) c : FixedFieldInfDelta H) : M ka K l) = (c : M ka K l) := rfl
  have hcM : Ut.valuation ((u : M ka K l) - (c : M ka K l)) < 1 := by
    have := (aRes5H1_lt (FixedFieldInfDelta H) Ut (u - algebraMap (AkM ka K l) (FixedFieldInfDelta H) c)).1 hc
    rwa [AddSubgroupClass.coe_sub, ecM] at this
  have hz : ∀ (s : FixedFieldInfDelta H) (z : ℤ), ((s ^ z : FixedFieldInfDelta H) : M ka K l) = (s : M ka K l) ^ z :=
    fun s z => map_zpow₀ (FixedFieldInfDelta H).val s z
  set ρ : M ka K l := y * (t : M ka K l) ^ (-n) with hρ
  have hρl : ρ ^ l = (u : M ka K l) := by
    rw [hρ, hu, mul_pow, hy, MulMemClass.coe_mul, hz, ← zpow_natCast,
      ← zpow_mul]
    congr 2; ring
  have hroot : Ut.valuation (ρ ^ l - algebraMap (AkM ka K l) (M ka K l) c) < 1 := by
    rw [hρl]; exact hcM
  obtain ⟨d, hd, hρd⟩ := degreeOnePlace_root Ut hl.ne_zero c ρ hroot
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hf0; apply Subtype.ext
    rw [← hy, zero_pow hl.ne_zero]; rfl
  have hd0 : d ≠ 0 := by rintro rfl; apply hc0; rw [← hd, zero_pow hl.ne_zero]
  have hjf : j (f : M ka K l) = f := aRes5H5_fix hj f
  have hjt : j (t : M ka K l) = t := aRes5H5_fix hj t
  have hjd : j (d : M ka K l) = d := aRes5H5_fix hj ⟨d, constantField_le_fixK H d.2⟩
  set ζ : M ka K l := j y / y with hζ
  have hjy' : j y = ζ * y := by rw [hζ, div_mul_cancel₀ _ hy0]
  have hζl : ζ ^ l = 1 := by
    rw [hζ, div_pow, ← map_pow, hy, hjf, div_self (by rw [← hy]; exact pow_ne_zero _ hy0)]
  have hζ1 : ζ ≠ 1 := by intro h1; apply hjy; rw [hjy', h1, one_mul]
  have hζA : ζ ∈ AkM ka K l := aRes5H2_root_const hl hlk ζ hζl
  have hjρ : j ρ = ζ * ρ := by rw [hρ, map_mul, map_zpow₀, hjt, hjy', mul_assoc]
  have htE : (t : M ka K l) ∈ E := hE t.2
  have hdE : (d : M ka K l) ∈ E := hE (constantField_le_fixK H d.2)
  have hζE : ζ ∈ E := hE (constantField_le_fixK H hζA)
  have hρE : ρ ∈ E := E.mul_mem hyE (by rw [← hz]; exact hE (t ^ (-n)).2)
  set a : M ka K l := ρ - (d : M ka K l) with ha
  have hja : j a = ζ * ρ - d := by rw [ha, map_sub, hjρ, hjd]
  have hjaE : j a ∈ E := by rw [hja]; exact E.sub_mem (E.mul_mem hζE hρE) hdE
  have hva : Ut.valuation a < 1 := hρd
  have hvja : Ut.valuation (j a) < 1 := by
    by_cases hja0 : j a = 0
    · rw [hja0, map_zero]; exact zero_lt_one
    have ha0 : a ≠ 0 := fun h => hja0 (by rw [h, map_zero])
    rw [valuation_lt_one_iff_inv_not_mem₅ Ut hja0]
    intro hmem
    have h2 : (⟨(j a)⁻¹, E.inv_mem hjaE⟩ : E) ∈ restrictValuationSubring E (galoisImageValuationSubring j Ut) := by rw [hjU]; exact hmem
    rw [aRes5H1_mem_restrictValuationSubring, aRes5H1_mem_galoisImageValuationSubring] at h2
    change j.symm (j a)⁻¹ ∈ Ut at h2
    rw [map_inv₀, AlgEquiv.symm_apply_apply] at h2
    exact ((valuation_lt_one_iff_inv_not_mem₅ Ut ha0).1 hva) h2
  have hζ0 : (⟨ζ, hζA⟩ : AkM ka K l) ≠ 0 := by
    intro h0
    have h00 : ζ = 0 := by simpa using congrArg Subtype.val h0
    rw [h00, zero_pow hl.ne_zero] at hζl
    exact zero_ne_one hζl
  have hζv : Ut.valuation ζ = 1 := aRes5H2_const_val Ut ⟨ζ, hζA⟩ hζ0
  have key : (ζ - 1) * (d : M ka K l) = (ζ * ρ - d) - ζ * (ρ - d) := by ring
  have hlt : Ut.valuation ((ζ - 1) * (d : M ka K l)) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [← hja]; exact hvja
    · rw [map_mul, hζv, one_mul]; exact hva
  have he : ((⟨ζ, hζA⟩ - 1) * d : AkM ka K l) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.2 fun h => hζ1 ?_) hd0
    simpa using congrArg Subtype.val h
  have h3 := aRes5H2_const_val Ut _ he
  have e3 : ((((⟨ζ, hζA⟩ : AkM ka K l) - 1) * d : AkM ka K l) : M ka K l) = (ζ - 1) * d := by
    simp
  rw [e3] at h3
  exact absurd h3 (ne_of_lt hlt)

end Hen

end G
end PadicSections
end

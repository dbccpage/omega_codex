import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.SimplePolePair

noncomputable section

namespace PadicSections
namespace Z

open B V

section Gen

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem RResPairGlue_vconst (V : HPlace K L) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K L c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap K L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem RResPairGlue_reg {D : HDiv K L} {ω : KaehlerDifferential K L} (hF : PadicSections.O.FormIn D ω)
    (V : HPlace K L) (hV : D V ≤ 0) : FormRes V ω 0 := by
  intro t h ht hdt heq
  obtain ⟨h', e', v'⟩ := hF V t ht
  have hh : h = h' := smul_left_injective L hdt (heq.symm.trans e')
  subst hh
  have hn : -(D V) = (((-(D V)).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hn, zpow_natCast] at v'
  have hv1 : V.1.valuation h ≤ 1 := v'.trans (pow_le_one₀ zero_le ht.1.le)
  simp only [Int.cast_zero, map_zero, sub_zero, map_mul]
  calc V.1.valuation t * V.1.valuation h ≤ V.1.valuation t * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact ht.1

theorem RResPairGlue_resSmul {V : HPlace K L} {ω : KaehlerDifferential K L} {r c : K}
    (hr : FormRes V ω r) (hc : c ≠ 0) : FormRes V (c • ω) (c * r) := by
  intro t h ht hdt heq
  have hc1 : algebraMap K L c * algebraMap K L c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have e : ω = (algebraMap K L c⁻¹ * h) • KaehlerDifferential.D K L t := by
    rw [mul_smul, ← heq, ← algebraMap_smul L c ω, smul_smul, mul_comm, hc1, one_smul]
  have := hr t _ ht hdt e
  have e2 : t * h - algebraMap K L (c * r) =
      algebraMap K L c * (t * (algebraMap K L c⁻¹ * h) - algebraMap K L r) := by
    rw [map_mul]; linear_combination (-(t * h)) * hc1
  rw [e2, map_mul, RResPairGlue_vconst V hc, one_mul]; exact this

theorem RResPairGlue_inSmul {D : HDiv K L} {ω : KaehlerDifferential K L} (hF : PadicSections.O.FormIn D ω)
    (c : K) : PadicSections.O.FormIn D (c • ω) := by
  intro V t ht
  obtain ⟨h, e, v⟩ := hF V t ht
  refine ⟨algebraMap K L c * h, ?_, ?_⟩
  · rw [e, mul_smul, algebraMap_smul]
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans v

end Gen

end Z
end PadicSections

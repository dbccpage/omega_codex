import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.ResidueDegree
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.PrimitiveMultiple

noncomputable section

namespace PadicSections
namespace G
namespace KummerValuationUniqueness

open ResidueMapLocalExtension ResidueFieldAlgebraicExtension Polynomial

variable {L M : Type} [Field L] [Field M] [Algebra L M] {Ot : ValuationSubring L}
  {W : ValuationSubring M} (hW : W.comap (algebraMap L M) = Ot)

include hW in
theorem crit {l : ℕ} (hl : l.Prime) {y : M} {f : L} (hf : f ∈ Ot)
    (hyf : y ^ l = algebraMap L M f) (hirr : Irreducible (X ^ l - C (IsLocalRing.residue Ot ⟨f, hf⟩)))
    (q : Polynomial L) (hdeg : q.natDegree < l) : aeval y q ∈ W ↔ ∀ i, q.coeff i ∈ Ot := by
  have hy := y_mem hW hl hf hyf
  constructor
  · intro hz
    by_contra hne
    push Not at hne
    obtain ⟨m, hm⟩ := hne
    have hq : q ≠ 0 := by rintro rfl; exact hm (by simp)
    obtain ⟨c, i0, hc, hcO, hc1⟩ := GaussRingNormalisation.normalize Ot q hq
    have hinv : c⁻¹ ∉ Ot := by
      intro hci; apply hm
      have e : q.coeff m = c⁻¹ * (c * q.coeff m) := by field_simp
      rw [e]; exact mul_mem hci (hcO m)
    have hlift : C c * q ∈ Polynomial.lifts Ot.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro i; rw [coeff_C_mul]; exact ⟨⟨_, hcO i⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := hlift
    rw [Polynomial.coe_mapRingHom] at hQ
    have hQi0 : Q.coeff i0 = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => Polynomial.coeff p i0) hQ
      simp only [coeff_map, coeff_C_mul] at this
      exact this.trans hc1
    have hqb : Q.map (IsLocalRing.residue Ot) ≠ 0 := by
      intro h0
      have := congrArg (fun p => Polynomial.coeff p i0) h0
      simp only [coeff_map, hQi0, map_one, coeff_zero] at this
      exact one_ne_zero this
    have hdQ : (Q.map (IsLocalRing.residue Ot)).natDegree < l := by
      have h1 := natDegree_map_le (f := IsLocalRing.residue Ot) (p := Q)
      have h2 : Q.natDegree = (C c * q).natDegree := by
        rw [← hQ, natDegree_map_eq_of_injective Subtype.val_injective]
      have h3 := natDegree_C_mul_le c q
      omega
    have hns := no_small_root hW hl hf hyf hirr _ hqb hdQ
    rw [eval_red hW] at hns
    set z' := Q.eval₂ (phi Ot W hW) ⟨y, hy⟩
    have hu : IsUnit z' := by
      by_contra hnu
      apply hns
      rw [IsLocalRing.residue_eq_zero_iff]; exact hnu
    have hz' : (z' : M) = algebraMap L M c * aeval y q := by
      rw [eval_coe hW, hQ, map_mul, aeval_C]
    obtain ⟨v, hv⟩ := hu
    have hv0 : ((v : W) : M) ≠ 0 := by
      intro h0
      have := congrArg (fun t : W => (t : M)) v.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [h0, zero_mul] at this; exact zero_ne_one this
    have hinvW : ((v : W) : M)⁻¹ ∈ W := by
      have := congrArg (fun t : W => (t : M)) v.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [← eq_inv_of_mul_eq_one_right this]; exact ((v⁻¹ : Wˣ) : W).2
    apply hinv
    apply mem_O hW
    have hcz : algebraMap L M c⁻¹ = aeval y q * ((v : W) : M)⁻¹ := by
      rw [hv, hz', map_inv₀]
      have hc' : algebraMap L M c ≠ 0 := (map_ne_zero_iff _ (algebraMap L M).injective).mpr hc
      have hq' : aeval y q ≠ 0 := by
        intro h0; apply hv0; rw [hv, hz', h0, mul_zero]
      field_simp
    rw [hcz]; exact mul_mem hz hinvW
  · intro h
    have hlift : q ∈ Polynomial.lifts Ot.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro i; exact ⟨⟨_, h i⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := hlift
    rw [Polynomial.coe_mapRingHom] at hQ
    have := eval_coe hW Q ⟨y, hy⟩
    rw [hQ] at this
    rw [← this]; exact (Q.eval₂ (phi Ot W hW) ⟨y, hy⟩).2

end KummerValuationUniqueness
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.PointEquivalence
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section G
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L}
theorem val_add {f g : L} {c d : κ} (hf : Val W f c) (hg : Val W g d) : Val W (f + g) (c + d) := by
  unfold Val PadicSections.V.IsValueAtPlace at *
  have : f + g - algebraMap κ L (c + d) = (f - algebraMap κ L c) + (g - algebraMap κ L d) := by
    rw [map_add]; ring
  rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hf hg)
theorem val_neg {f : L} {c : κ} (hf : Val W f c) : Val W (-f) (-c) := by
  unfold Val PadicSections.V.IsValueAtPlace at *
  have : -f - algebraMap κ L (-c) = -(f - algebraMap κ L c) := by rw [map_neg]; ring
  rw [this, Valuation.map_neg]; exact hf
theorem val_sub {f g : L} {c d : κ} (hf : Val W f c) (hg : Val W g d) : Val W (f - g) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact val_add hf (val_neg hg)
theorem val_alg (c : κ) : Val W (algebraMap κ L c) c := by
  unfold Val PadicSections.V.IsValueAtPlace; simp
theorem val_one {f : L} {c : κ} (hf : Val W f c) (hc : c ≠ 0) : W.1.valuation f = 1 := by
  have h1 : W.1.valuation (algebraMap κ L c) = 1 := valuation_const_eq_one hc
  have h2 : W.1.valuation (f - algebraMap κ L c) < W.1.valuation (algebraMap κ L c) := by rw [h1]; exact hf
  have := Valuation.map_add_eq_of_lt_left W.1.valuation h2
  rwa [add_sub_cancel, h1] at this
theorem val_const_eq {c d : κ} (h : Val W (algebraMap κ L c) d) : c = d := val_uniq (val_alg c) h
theorem int_mem {R : Subring L} (V : ValuationSubring L) (hR : R ≤ V.toSubring) {a : L} (ha : IsIntegral R a) : a ∈ V := by
  obtain ⟨p, hpm, hp⟩ := ha
  let ψ : R →+* V.toSubring := Subring.inclusion hR
  have hint : IsIntegral V.toSubring a := by
    refine ⟨p.map ψ, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap V.toSubring L).comp ψ = algebraMap R L := RingHom.ext fun _ => rfl
    rw [e1]; exact hp
  have hv : (V.valuation).Integers V.toSubring :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun r => (V.valuation_le_one_iff _).2 r.2
      exists_of_le_one := fun x hx => ⟨⟨x, (V.valuation_le_one_iff _).1 hx⟩, rfl⟩ }
  exact (V.valuation_le_one_iff _).1 (hv.isIntegral_iff_v_le_one.1 hint)
end G
section C
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (hF : IsFunField Ω F) (O : ValuationSubring Ω)
  (Q : HPlace Ω F)
include hF
def cmp : ValuationSubring F where
  carrier := {x | x ∈ Q.1 ∧ ∃ e ∈ O, Val Q x e}
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, by unfold Val PadicSections.V.IsValueAtPlace; simp⟩
  one_mem' := ⟨one_mem _, 1, one_mem _, by unfold Val PadicSections.V.IsValueAtPlace; simp⟩
  add_mem' := by
    rintro x y ⟨hx, e, he, hxe⟩ ⟨hy, d, hd, hyd⟩
    exact ⟨add_mem hx hy, e + d, add_mem he hd, val_add hxe hyd⟩
  mul_mem' := by
    rintro x y ⟨hx, e, he, hxe⟩ ⟨hy, d, hd, hyd⟩
    exact ⟨mul_mem hx hy, e * d, mul_mem he hd, val_mul hxe hyd hy⟩
  neg_mem' := by
    rintro x ⟨hx, e, he, hxe⟩
    exact ⟨neg_mem hx, -e, neg_mem he, val_neg hxe⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ Q.1
    · obtain ⟨e, hxe⟩ := val_ex hF Q hx
      by_cases he : e ∈ O
      · exact Or.inl ⟨hx, e, he, hxe⟩
      · right
        have he0 : e ≠ 0 := fun h => he (h ▸ zero_mem _)
        have hv : Q.1.valuation x = 1 := val_one hxe he0
        have hxi : x⁻¹ ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
        refine ⟨hxi, e⁻¹, ?_, val_inv hxe he0 hxi⟩
        rcases O.mem_or_inv_mem e with h | h
        · exact absurd h he
        · exact h
    · right
      have h := inv_max hx
      exact ⟨(Q.1.valuation_le_one_iff _).1 (le_of_lt h), 0, zero_mem _, val_zero_of_lt h⟩
theorem mem_cmp {x : F} : x ∈ cmp hF O Q ↔ x ∈ Q.1 ∧ ∃ e ∈ O, Val Q x e := Iff.rfl
theorem cmp_unit {x : F} {e : Ω} (hxe : Val Q x e) (he0 : e ≠ 0) (hu : e⁻¹ ∈ O) : x⁻¹ ∈ cmp hF O Q := by
  have hv : Q.1.valuation x = 1 := val_one hxe he0
  have hxi : x⁻¹ ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
  exact ⟨hxi, e⁻¹, hu, val_inv hxe he0 hxi⟩
end C
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels

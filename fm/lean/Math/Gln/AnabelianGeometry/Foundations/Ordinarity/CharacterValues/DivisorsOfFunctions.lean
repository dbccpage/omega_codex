import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.ValuesAtPlaces

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_add₁₇ {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hg : IsDivOf k F g E) :
    IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₁₀ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_div_sub₃ {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hg : IsDivOf k F g E) :
    IsDivOf k F (f / g) (D - E) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact isDivOf_mul_add₁₇ hf (isDivOf_inv_neg₁₀ hg)

theorem isDivOf_pow_nsmul₁₀ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) (n • D) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₁₇ ih hf

theorem isDivOf_algebraMap_zero₉ {c : k} (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 :=
  fun V t ht => by rw [CPDeg1_vconst V hc]; simp

theorem isDivOf_map_push (s : ConstantPreservingAut₃ k F) {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F (s.σ f) (HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

theorem divisor_push_apply (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (V : HPlace k F) :
    HDiv.push s D V = D (HPlace.push s.inv V) := by
  conv_lhs => rw [← HPlace.push_inv s V]
  exact HDiv.push_apply s D _

theorem placeValue_push_frobenius [IsAlgClosed k] (hF : IsFunField k F) {q : ℕ} (m : FrobeniusModel q k F)
    (V : HPlace k F) {a : F} (ha : a ∈ V.1) :
    PlaceValue₂ (HPlace.push m.pi V) (m.pi.σ a) = PlaceValue₂ V a ^ m.Q := by
  · obtain ⟨c, hc⟩ := CPDeg1_value hF V ha
    rw [placeValue_eq_of_valuation_sub_lt_one₂ V hc]
    apply placeValue_eq_of_valuation_sub_lt_one₂
    have e1 : m.pi.σ.symm (m.pi.σ a - algebraMap k F (c ^ m.Q)) = a - algebraMap k F c := by
      have h2 : m.pi.σ (algebraMap k F c) = algebraMap k F (c ^ m.Q) := m.const c
      rw [map_sub, RingEquiv.symm_apply_apply, ← h2, RingEquiv.symm_apply_apply]
    have h3 := (HPlace.push_lt_iff m.pi V (m.pi.σ a - algebraMap k F (c ^ m.Q)) 1).2
      (by rw [e1, map_one, map_one]; exact hc)
    rwa [map_one] at h3

end O
end PadicSections

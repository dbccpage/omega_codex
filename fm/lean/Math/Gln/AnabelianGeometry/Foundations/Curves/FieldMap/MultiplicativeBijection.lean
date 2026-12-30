import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.NormalisedImage

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

open Classical in
noncomputable def NormalizedPartner (be : HPlace k L ≃ HPlace k' L') (P Q : HPlace k L) (h : L) : L' :=
  if h = 0 then 0 else Classical.epsilon (IsNormalizedPartner be (ValueRatioMap be P Q) h)

theorem normalizedPartner_zero (be : HPlace k L ≃ HPlace k' L') (P Q : HPlace k L) : NormalizedPartner be P Q 0 = 0 := by
  simp [NormalizedPartner]

variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
  (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
  {P Q : HPlace k L} (hPQ : P ≠ Q)
include hF hF' exists_place_above₆ hprin hPQ

theorem normalizedPartner_spec {h : L} (h0 : h ≠ 0) : IsNormalizedPartner be (ValueRatioMap be P Q) h (NormalizedPartner be P Q h) := by
  unfold NormalizedPartner
  rw [if_neg h0]
  exact Classical.epsilon_spec (IsNormalizedPartner.exists hF hF' exists_place_above₆ hprin hPQ h0)

theorem normalizedPartner_ne {h : L} (h0 : h ≠ 0) : NormalizedPartner be P Q h ≠ 0 :=
  ((normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ h0).1.ne_zero hF hF').2

theorem normalizedPartner_const_mul {h : L} (h0 : h ≠ 0) {μ : k} (hμ : μ ≠ 0) :
    NormalizedPartner be P Q (algebraMap k L μ * h) = algebraMap k' L' (ValueRatioMap be P Q μ) * NormalizedPartner be P Q h := by
  have t := normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ h0
  have hμh : algebraMap k L μ * h ≠ 0 := mul_ne_zero (by simpa using hμ) h0
  obtain ⟨X, hX, -, e, -⟩ := exists_place_placeValue_ne_zero_pair hF h0 h0
  have p := t.1.const_smul hμ (valueRatioMap_ne_zero hF hF' exists_place_above₆ hprin hPQ hμ)
  have mX : algebraMap k L μ * h ∈ X.1 := X.1.mul_mem _ _ (X.2.1 μ) hX
  have eX : PlaceValue X (algebraMap k L μ * h) = μ * PlaceValue X h := placeValue_const_mul hF hX μ
  refine (IsNormalizedPartner.eq_of hF hF' exists_place_above₆ hprin hPQ p (normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ hμh) mX
    (by rw [eX]; exact mul_ne_zero hμ e) ?_).symm
  rw [placeValue_const_mul hF' ((t.1.mem_iff hF hF' X).1 hX), placeValue_eq (t.2 X hX), eX,
    valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ]

theorem normalizedPartner_mul {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    NormalizedPartner be P Q (a * b) = NormalizedPartner be P Q a * NormalizedPartner be P Q b := by
  have ta := normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ ha
  have tb := normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ hb
  obtain ⟨X, mXa, mXb, ea, eb⟩ := exists_place_placeValue_ne_zero_pair hF ha hb
  have mX : a * b ∈ X.1 := X.1.mul_mem _ _ mXa mXb
  have eX : PlaceValue X (a * b) = PlaceValue X a * PlaceValue X b := placeValue_mul₂ hF mXa mXb
  refine (IsNormalizedPartner.eq_of hF hF' exists_place_above₆ hprin hPQ (ta.1.mul tb.1)
    (normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ (mul_ne_zero ha hb)) mX (by rw [eX]; exact mul_ne_zero ea eb)
    ?_).symm
  rw [placeValue_mul₂ hF' ((ta.1.mem_iff hF hF' X).1 mXa) ((tb.1.mem_iff hF hF' X).1 mXb),
    placeValue_eq (ta.2 X mXa), placeValue_eq (tb.2 X mXb), eX, valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ]

theorem normalizedPartner_one : NormalizedPartner be P Q 1 = 1 := by
  obtain ⟨X, mX, -, e, -⟩ := exists_place_placeValue_ne_zero_pair hF (one_ne_zero (α := L)) (one_ne_zero (α := L))
  refine (IsNormalizedPartner.eq_of hF hF' exists_place_above₆ hprin hPQ IsDivisorPartner.one
    (normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ one_ne_zero) mX e ?_).symm
  rw [placeValue_one₃, placeValue_one₃, valueRatioMap_one hF hF' exists_place_above₆ hprin hPQ]

end G
end PadicSections

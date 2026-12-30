import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.ChordIsometry
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def IsNearImage {S₀ S₁ : Type} [NormedField S₀] [NormedField S₁] (s : S₀ → S₁) (ρ : ℝ) (a : S₀) (a' : S₁) : Prop :=
  ‖a‖ ≤ 1 ∧ ‖a'‖ ≤ 1 ∧ ‖a' - s a‖ ≤ ρ

section MO
variable {S₀ S₁ : Type} [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁] [IsUltrametricDist S₁] {s : S₀ → S₁} {ρ : ℝ}

theorem approximateHom_norm_le_one (hs : IsApproximateHom s ρ) (hρ : ρ ≤ 1) {a : S₀} (ha : ‖a‖ ≤ 1) : ‖s a‖ ≤ 1 :=
  ((hs.2 a 0 ha (by simp)).1).trans (max_le ha hρ)

theorem isNearImage_add (hs : IsApproximateHom s ρ) {a b : S₀} {a' b' : S₁} (ha : IsNearImage s ρ a a') (hb : IsNearImage s ρ b b') :
    IsNearImage s ρ (a + b) (a' + b') := by
  refine ⟨norm_add_le_of_norm_le_ultrametric ha.1 hb.1, norm_add_le_of_norm_le_ultrametric ha.2.1 hb.2.1, ?_⟩
  have e : a' + b' - s (a + b) = (a' - s a) + ((b' - s b) + -(s (a + b) - s a - s b)) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric ha.2.2 (norm_add_le_of_norm_le_ultrametric hb.2.2 (by rw [norm_neg]; exact (hs.2 a b ha.1 hb.1).2.1))

theorem isNearImage_neg (hs : IsApproximateHom s ρ) {a : S₀} {a' : S₁} (ha : IsNearImage s ρ a a') : IsNearImage s ρ (-a) (-a') := by
  refine ⟨by rw [norm_neg]; exact ha.1, by rw [norm_neg]; exact ha.2.1, ?_⟩
  have h1 := (hs.2 a (-a) ha.1 (by rw [norm_neg]; exact ha.1)).2.1
  rw [add_neg_cancel] at h1
  have h0 : ‖s 0‖ ≤ ρ := ((hs.2 0 0 (by simp) (by simp)).1).trans (by rw [norm_zero]; exact max_le ((norm_nonneg _).trans ha.2.2) le_rfl)
  have e : -a' - s (-a) = -(a' - s a) + ((s 0 - s a - s (-a)) + -s 0) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric (by rw [norm_neg]; exact ha.2.2) (norm_add_le_of_norm_le_ultrametric h1 (by rw [norm_neg]; exact h0))

theorem approximateImage_sub (hs : IsApproximateHom s ρ) {a b : S₀} {a' b' : S₁} (ha : IsNearImage s ρ a a') (hb : IsNearImage s ρ b b') :
    IsNearImage s ρ (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact isNearImage_add hs ha (isNearImage_neg hs hb)

theorem approximateImage_mul (hs : IsApproximateHom s ρ) (hρ : ρ ≤ 1) {a b : S₀} {a' b' : S₁} (ha : IsNearImage s ρ a a')
    (hb : IsNearImage s ρ b b') : IsNearImage s ρ (a * b) (a' * b') := by
  refine ⟨norm_mul_le_one_of_norm_le_one ha.1 _ hb.1, norm_mul_le_one_of_norm_le_one ha.2.1 _ hb.2.1, ?_⟩
  have e : a' * b' - s (a * b) = a' * (b' - s b) + ((a' - s a) * s b + -(s (a * b) - s a * s b)) := by ring
  rw [e]
  refine norm_add_le_of_norm_le_ultrametric ?_ (norm_add_le_of_norm_le_ultrametric ?_ (by rw [norm_neg]; exact (hs.2 a b ha.1 hb.1).2.2))
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.1).trans hb.2.2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (approximateHom_norm_le_one hs hρ hb.1)).trans ha.2.2

theorem approximateImage_div (hs : IsApproximateHom s ρ) (hρ : ρ < 1) {a b : S₀} {a' b' : S₁} (ha : IsNearImage s ρ a a')
    (hb : IsNearImage s ρ b b') (hb1 : ‖b‖ = 1) (hb1' : ‖b'‖ = 1) : IsNearImage s ρ (a / b) (a' / b') := by
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have hb0' : b' ≠ 0 := fun h => by rw [h, norm_zero] at hb1'; exact zero_ne_one hb1'
  have hab : ‖a / b‖ ≤ 1 := by rw [norm_div, hb1, div_one]; exact ha.1
  refine ⟨hab, by rw [norm_div, hb1', div_one]; exact ha.2.1, ?_⟩
  have hsab := approximateHom_norm_le_one hs hρ.le hab
  have hm := (hs.2 (a / b) b hab hb.1).2.2
  rw [div_mul_cancel₀ _ hb0] at hm
  have e : a' / b' - s (a / b) = ((a' - s a) + ((s a - s (a / b) * s b) + s (a / b) * (s b - b'))) / b' := by
    field_simp
    ring
  rw [e, norm_div, hb1', div_one]
  refine norm_add_le_of_norm_le_ultrametric ha.2.2 (norm_add_le_of_norm_le_ultrametric hm ?_)
  rw [norm_mul, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hsab).trans hb.2.2
end MO

end PadicSections.G.LocalCurveModels

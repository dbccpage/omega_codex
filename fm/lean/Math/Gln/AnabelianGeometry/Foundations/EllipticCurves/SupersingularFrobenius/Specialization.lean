import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.SpecializationFunctorial
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Reduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section E4S
variable {κ : Type} [Field κ]

theorem value_coords_of_pointValue {L : Type} [Field L] [Algebra κ L] {a : κ} {u : PtL a L} {Q : HPlace κ L} {x₁ y₁ : κ}
    (h₁ : (LegendreAffineCurve a).Nonsingular x₁ y₁) (hv : vp a u Q = .some x₁ y₁ h₁) {X Y : L} (hu : HasAffineCoordinates₂ u X Y) :
    Val Q X x₁ ∧ Val Q Y y₁ := by
  unfold vp im at hv
  split_ifs at hv with hex
  · obtain ⟨x0, y0, x1, y1, h0, s1, s2, h3⟩ := hex.choose_spec
    rw [hv] at h3
    obtain ⟨e1, e2⟩ := coords_unique₂ h3 ⟨h₁, rfl⟩
    obtain ⟨e3, e4⟩ := coords_unique₂ h0 hu
    subst e1 e2 e3 e4
    exact ⟨s1, s2⟩

theorem place_value_pow {L : Type} [Field L] [Algebra κ L] {Q : HPlace κ L} {f : L} {c : κ} (h : Val Q f c) (n : ℕ) :
    Val Q (f ^ n) (c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have := LtL_E2_A.val_cst Q (1 : κ)
    rwa [map_one] at this
  | succ n ih => rw [pow_succ, pow_succ]; exact LtL_E2_A.val_mul Q ih h

theorem isSupersingularParameter_of_genericPoint {l : ℕ} (hl : l.Prime) [IsAlgClosed κ] [CharP κ l] {a : κ} (ha : IsLegendreParameter a)
    (haq : a ^ l ^ 2 = a) {F : Type} [Field F] [Algebra κ F] {u₀ : PtL a F} (hG : H.IsGenericLegendrePoint a u₀) (ε : ℤˣ)
    (hgen : ∀ x y, HasAffineCoordinates₂ u₀ x y → HasAffineCoordinates₂ (((ε : ℤ) * l) • u₀) (x ^ l ^ 2) (y ^ l ^ 2)) : IsSupersingularParameter l ε a := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨-, hbij, -, huniv⟩ := (H.genericPointStatement₄_holds κ a ha).2 F u₀ hG
  obtain ⟨x₀, y₀, ⟨hn0, hu0⟩, -⟩ := hG.2
  obtain ⟨hnq, hq⟩ := hgen x₀ y₀ ⟨hn0, hu0⟩
  refine ⟨ha, haq, ?_⟩
  intro L _ _ P x y hP
  set m : ℤ := (ε : ℤ) * l
  by_cases hNc : IsNonconstantPoint a P
  · obtain ⟨e, he⟩ := huniv L P hNc
    obtain ⟨φ, hφ⟩ := PadicSections.G.LegendreSpecialization.map_add_gen e.toRingHom (algebraMap κ F a) (algebraMap κ L a) (e.commutes a)
      (PadicSections.G.LegendreSpecialization.legendreParameter_map₂ (algebraMap κ L) ha)
    have hmp : ∀ w, H.mp a e w = φ w := fun w => (hφ w).symm
    obtain ⟨h1, e1⟩ := PadicSections.G.LegendreSpecialization.mp_some e ha hn0
    obtain ⟨h2, e2⟩ := PadicSections.G.LegendreSpecialization.mp_some e ha hnq
    have hPc : HasAffineCoordinates₂ P (e x₀) (e y₀) := by rw [← he, hu0, e1]; exact ⟨h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := coords_unique₂ hP hPc
    have : m • P = .some (e (x₀ ^ l ^ 2)) (e (y₀ ^ l ^ 2)) h2 := by
      rw [← he, hmp, ← map_zsmul, ← hmp, hq, e2]
    rw [this]
    simp only [map_pow]
    exact ⟨_, rfl⟩
  · rw [IsNonconstantPoint, not_not] at hNc
    obtain ⟨P₀, rfl⟩ := hNc
    rcases P₀ with _ | ⟨x₁, y₁, h₁⟩
    · change HasAffineCoordinates₂ (ct a (0 : Pt a) : PtL a L) x y at hP
      rw [ct_zero₂] at hP
      exact absurd rfl (ne_zero_of_coords hP)
    obtain ⟨hc1, ec1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ L) (a := a) rfl h₁
    have hPc : HasAffineCoordinates₂ (ct a (.some x₁ y₁ h₁) : PtL a L) (algebraMap κ L x₁) (algebraMap κ L y₁) := by
      unfold ct; rw [ec1]; exact ⟨hc1, rfl⟩
    obtain ⟨rfl, rfl⟩ := coords_unique₂ hP hPc
    have hF : IsFunField κ F := hG.1
    obtain ⟨Q, hQ⟩ := hbij.2 (.some x₁ y₁ h₁)
    obtain ⟨vx, vy⟩ := value_coords_of_pointValue h₁ hQ ⟨hn0, hu0⟩
    have e₁ := legendre_equation_of_coords (⟨h₁, rfl⟩ : HasAffineCoordinates₂ (.some x₁ y₁ h₁ : Pt a) x₁ y₁)
    have hq1 : (y₁ ^ l ^ 2) ^ 2 = x₁ ^ l ^ 2 * (x₁ ^ l ^ 2 - 1) * (x₁ ^ l ^ 2 - a) := by
      have := congrArg (· ^ l ^ 2) e₁
      rw [← pow_mul, mul_comm, pow_mul, this, mul_pow, mul_pow, sub_pow_char_pow, sub_pow_char_pow, one_pow, haq]
    have h20 : (2 : κ) ≠ 0 := ha.1
    have hnQ : (LegendreAffineCurve a).Nonsingular (x₁ ^ l ^ 2) (y₁ ^ l ^ 2) := legendre_nonsingular_of_equation₂ h20 ha.2.1 ha.2.2 hq1
    have hvq : vp a (.some (x₀ ^ l ^ 2) (y₀ ^ l ^ 2) hnq : PtL a F) Q = .some (x₁ ^ l ^ 2) (y₁ ^ l ^ 2) hnQ :=
      LtL_E2_A.vp_some_of_val a Q hnq hnQ (place_value_pow vx _) (place_value_pow vy _)
    obtain ⟨ψ, hψ⟩ := LtL_E2_A.exists_addMonoidHom_pointValue a hF E1_holds ha Q
    have hm0 : m • (.some x₁ y₁ h₁ : Pt a) = .some (x₁ ^ l ^ 2) (y₁ ^ l ^ 2) hnQ := by
      rw [← hQ, ← hψ, ← map_zsmul, hψ, hq, hvq]
    obtain ⟨χ, hχ⟩ := PadicSections.G.LegendreSpecialization.map_add_gen (algebraMap κ L) a (algebraMap κ L a) rfl
      (PadicSections.G.LegendreSpecialization.legendreParameter_map₂ (algebraMap κ L) ha)
    have hct : ∀ w : Pt a, (ct a w : PtL a L) = χ w := fun w => (hχ w).symm
    obtain ⟨hc2, ec2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ L) (a := a) rfl hnQ
    rw [hct, ← map_zsmul, hm0, ← hct]
    unfold ct; rw [ec2]
    simp only [map_pow]
    exact ⟨_, rfl⟩

end E4S
end PadicSections.G.LocalCurveModels

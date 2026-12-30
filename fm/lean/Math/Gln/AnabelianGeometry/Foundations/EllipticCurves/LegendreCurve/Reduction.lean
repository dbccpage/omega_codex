import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.ReductionAdditive
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreReduction
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] {V : ValuationSubring K}

theorem red_zero (R : V →+* L) (a : V) (ha : IsLegendreParameter (R a)) : red R a ha 0 = 0 := rfl

theorem ex_some {F : Type} [Field F] {a : F} (P : Pt a) (h : P ≠ 0) : ∃ x y h', P = Point.some x y h' := by
  rcases P with _ | ⟨x, y, h'⟩
  · exact absurd rfl h
  · exact ⟨_, _, h', rfl⟩

theorem red_neg (R : V →+* L) (a : V) (ha : IsLegendreParameter (R a)) (P : Pt (a : K)) : red R a ha (-P) = -red R a ha P := by
  by_cases hP : P = 0
  · subst hP; rfl
  obtain ⟨x, y, h, rfl⟩ := ex_some P hP
  rw [Point.neg_some]
  by_cases hx : x ∈ V
  · simp only [red, dif_pos hx, Point.neg_some]
    apply PadicSections.G.LegendreNegation.some_eq _ _ rfl
    rw [PadicSections.G.LegendreNegation.negY_eq (R a) (R _), ← map_neg]
    congr 1
    exact Subtype.ext (by push_cast; rw [PadicSections.G.LegendreNegation.negY_eq])
  · simp only [red, dif_neg hx, neg_zero]

theorem red_key (R : V →+* L) [IsLocalHom R] (a : V) (ha : IsLegendreParameter (R a)) (P Q S : Pt (a : K)) (h : P + Q + S = 0) :
    red R a ha P + red R a ha Q + red R a ha S = 0 := by
  by_cases hP : P = 0
  · subst hP
    rw [zero_add] at h
    have : S = -Q := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [this, red_neg, red_zero]; abel
  by_cases hQ : Q = 0
  · subst hQ
    rw [add_zero] at h
    have : S = -P := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [this, red_neg, red_zero]; abel
  by_cases hS : S = 0
  · subst hS
    rw [add_zero] at h
    have : Q = -P := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [this, red_neg, red_zero]; abel
  obtain ⟨x0, y0, h0, rfl⟩ := ex_some P hP
  obtain ⟨x1, y1, h1, rfl⟩ := ex_some Q hQ
  obtain ⟨x2, y2, h2, rfl⟩ := ex_some S hS
  exact tri R a ha h0 h1 h2 h

theorem red_add (R : V →+* L) [IsLocalHom R] (a : V) (ha : IsLegendreParameter (R a)) (P Q : Pt (a : K)) :
    red R a ha (P + Q) = red R a ha P + red R a ha Q := by
  have := red_key R a ha P Q (-(P + Q)) (add_neg_cancel _)
  rw [red_neg] at this
  exact (add_neg_eq_zero.mp this).symm

theorem red_im (R : V →+* L) (a : V) (ha : IsLegendreParameter (R a)) (P : Pt (a : K)) :
    red R a ha P = im (R a) (fun x x' => ∃ h : x ∈ V, R ⟨x, h⟩ = x') P := by
  unfold im
  by_cases hP : P = 0
  · subst hP
    rw [dif_neg]
    · rfl
    · rintro ⟨P', x, y, x', y', ⟨h, e⟩, _⟩
      exact Point.some_ne_zero h e.symm
  obtain ⟨x, y, h, rfl⟩ := ex_some P hP
  by_cases hx : x ∈ V
  · have ex : ∃ P' : Pt (R a), ∃ x1 y1 x' y', HasAffineCoordinates₂ (Point.some x y h) x1 y1 ∧ (∃ h : x1 ∈ V, R ⟨x1, h⟩ = x') ∧
        (∃ h : y1 ∈ V, R ⟨y1, h⟩ = y') ∧ HasAffineCoordinates₂ P' x' y' :=
      ⟨red R a ha (Point.some x y h), x, y, _, _, ⟨h, rfl⟩, ⟨hx, rfl⟩, ⟨ymem hx h, rfl⟩,
        by simp only [red, dif_pos hx]; exact ⟨_, rfl⟩⟩
    rw [dif_pos ex]
    obtain ⟨x1, y1, x', y', ⟨h1, e1⟩, ⟨gx, rx⟩, ⟨gy, ry⟩, ⟨h', e'⟩⟩ := ex.choose_spec
    rw [e']
    obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e1
    subst rx; subst ry
    simp only [red, dif_pos hx]
  · rw [dif_neg]
    · simp only [red, dif_neg hx]
    · rintro ⟨P', x1, y1, x', y', ⟨h1, e1⟩, ⟨gx, _⟩, _⟩
      obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e1
      exact hx gx

theorem _root_.PadicSections.G.LocalCurveModels.E1_holds : PadicSections.G.LocalCurveModels.E1 := by
  intro K L _ _ V R a hR ha
  exact ⟨AddMonoidHom.mk' (red R a ha) (red_add R a ha), fun P => red_im R a ha P⟩

end PadicSections.G.LegendreReduction

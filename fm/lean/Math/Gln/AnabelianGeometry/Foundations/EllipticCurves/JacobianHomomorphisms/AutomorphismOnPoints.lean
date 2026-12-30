import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
noncomputable section
open Classical
namespace PadicSections.G.AutomorphismOnCurvePoints
open PadicSections.B PadicSections.G.LocalCurveModels

section I
variable {K L : Type} [Field K] [Field L]

theorem co_unique {a : K} {P : Pt a} {x y x' y' : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, e⟩ := h'
  injection e with hx hy
  exact ⟨hx, hy⟩

theorem co_ne_zero {a : K} {P : Pt a} {x y : K} (h : HasAffineCoordinates₂ P x y) : P ≠ 0 := by
  obtain ⟨h1, rfl⟩ := h; exact WeierstrassCurve.Affine.Point.some_ne_zero h1

theorem co_eq {a : K} {P P' : Pt a} {x y : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P' x y) : P = P' := by
  obtain ⟨h1, rfl⟩ := h; obtain ⟨h2, rfl⟩ := h'; rfl

theorem im_eq {a : K} (a' : L) (s : K → L → Prop) (hs : ∀ x x1 x2, s x x1 → s x x2 → x1 = x2) {P : Pt a} {P' : Pt a'}
    {x y : K} {x' y' : L} (hP : HasAffineCoordinates₂ P x y) (hP' : HasAffineCoordinates₂ P' x' y') (hx : s x x') (hy : s y y') : im a' s P = P' := by
  have hex : ∃ P'' : Pt a', ∃ x y x' y', HasAffineCoordinates₂ P x y ∧ s x x' ∧ s y y' ∧ HasAffineCoordinates₂ P'' x' y' := ⟨P', x, y, x', y', hP, hx, hy, hP'⟩
  unfold im
  rw [dif_pos hex]
  obtain ⟨x0, y0, x0', y0', h1, h2, h3, h4⟩ := hex.choose_spec
  obtain ⟨rfl, rfl⟩ := co_unique h1 hP
  have e1 := hs _ _ _ h2 hx
  have e2 := hs _ _ _ h3 hy
  subst e1; subst e2
  exact co_eq h4 hP'

theorem im_coords {a : K} (a' : L) (s : K → L → Prop) (hs : ∀ x x1 x2, s x x1 → s x x2 → x1 = x2) {P : Pt a} {P' : Pt a'}
    {x' y' : L} (himP : im a' s P = P') (hP' : HasAffineCoordinates₂ P' x' y') : ∃ x y, HasAffineCoordinates₂ P x y ∧ s x x' ∧ s y y' := by
  unfold im at himP
  split_ifs at himP with hex
  · obtain ⟨x0, y0, x0', y0', h1, h2, h3, h4⟩ := hex.choose_spec
    rw [himP] at h4
    obtain ⟨rfl, rfl⟩ := co_unique h4 hP'
    exact ⟨x0, y0, h1, h2, h3⟩
  · exact absurd himP.symm (co_ne_zero hP')

theorem im_zero {a : K} (a' : L) (s : K → L → Prop) : im a' s (0 : Pt a) = 0 := by
  unfold im
  rw [dif_neg]
  rintro ⟨P'', x, y, x', y', h1, -⟩
  exact co_ne_zero h1 rfl

theorem im_of_not {a : K} (a' : L) (s : K → L → Prop) {P : Pt a}
    (h : ¬ ∃ P'' : Pt a', ∃ x y x' y', HasAffineCoordinates₂ P x y ∧ s x x' ∧ s y y' ∧ HasAffineCoordinates₂ P'' x' y') : im a' s P = 0 := by
  unfold im; rw [dif_neg h]

end I

section S
variable {κ : Type} [Field κ]

theorem supersingular_smul_pow_coords_eq_frobenius {l : ℕ} {ε : ℤˣ} {a : κ} (hSs : IsSupersingularParameter l ε a) : ∀ (m : ℕ) (P : Pt a) (x y : κ), HasAffineCoordinates₂ P x y →
    HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ m) • P) (x ^ (l ^ (2 * m))) (y ^ (l ^ (2 * m))) := by
  intro m
  induction m with
  | zero => intro P x y h; simpa using h
  | succ m ih =>
    intro P x y h
    have h1 := ih P x y h
    have h2 := hSs.2.2 κ (((((ε : ℤ) * l) ^ m) • P : Pt a) : PtL a κ) _ _ h1
    rw [pow_succ', mul_zsmul]
    have e : ∀ z : κ, (z ^ (l ^ (2 * m))) ^ (l ^ 2) = z ^ (l ^ (2 * (m + 1))) := fun z => by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [← e, ← e]
    exact h2

theorem nonsingular_map_of_fixed {a : κ} (g : κ ≃+* κ) (hga : g a = a) {x y : κ} (h : (LegendreAffineCurve a).Nonsingular x y) :
    (LegendreAffineCurve a).Nonsingular (g x) (g y) := by
  rw [PadicSections.G.LegendreNegation.legendre_nonsingular_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg g h1
    simpa [map_mul, map_sub, map_pow, map_one, hga] using this
  · rcases h2 with h2 | h2
    · left
      intro h3
      apply h2
      apply g.injective
      simpa [map_mul, map_sub, map_add, map_pow, map_ofNat, hga] using h3
    · right
      intro h3
      apply h2
      apply g.injective
      simpa using h3

end S

end PadicSections.G.AutomorphismOnCurvePoints

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
noncomputable section
open Classical
namespace PadicSections.G.LtL_TR_A
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H
open WeierstrassCurve.Affine

variable {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']

theorem co_eq {b : L} {P : Pt b} {x y x' y' : L} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, e⟩ := h'
  rw [Point.some.injEq] at e
  exact e

theorem co_uniq {b : L} {P P' : Pt b} {x y : L} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P' x y) : P = P' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem legendre_nonsingular_algHom (a : K) (e : L →ₐ[K] L') {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) :
    (LegendreAffineCurve (algebraMap K L' a)).Nonsingular (e x) (e y) := by
  rw [LegendreNegation.legendre_nonsingular_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg e h1
    simpa [map_mul, map_sub, map_pow, AlgHom.commutes] using this
  · rcases h2 with h2 | h2
    · left; intro c; apply h2
      apply e.toRingHom.injective
      simpa [map_mul, map_sub, map_add, map_pow, map_ofNat, AlgHom.commutes] using c
    · right; intro c; apply h2
      apply e.toRingHom.injective
      simpa using c

theorem legendre_nonsingular_of_algHom (a : K) (e : L →ₐ[K] L') {x y : L} (h : (LegendreAffineCurve (algebraMap K L' a)).Nonsingular (e x) (e y)) :
    (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y := by
  rw [LegendreNegation.legendre_nonsingular_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · apply e.toRingHom.injective
    simpa [map_mul, map_sub, map_pow, AlgHom.commutes] using h1
  · rcases h2 with h2 | h2
    · left; intro c; apply h2
      have := congrArg e c
      simpa [map_mul, map_sub, map_add, map_pow, map_ofNat, AlgHom.commutes] using this
    · right; intro c; apply h2
      have := congrArg e c
      simpa using this

theorem co_mp (a : K) (e : L →ₐ[K] L') {u : PtL a L} {x y : L} (hu : HasAffineCoordinates₂ u x y) :
    HasAffineCoordinates₂ (mp a e u) (e x) (e y) := by
  have hns : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y := by obtain ⟨h, -⟩ := hu; exact h
  have hex : ∃ P' : PtL a L', ∃ x y x' y', HasAffineCoordinates₂ u x y ∧ e x = x' ∧ e y = y' ∧ HasAffineCoordinates₂ P' x' y' :=
    ⟨_, x, y, e x, e y, hu, rfl, rfl, ⟨legendre_nonsingular_algHom a e hns, rfl⟩⟩
  simp only [mp, im]
  rw [dif_pos hex]
  obtain ⟨x0, y0, x', y', h0, hx, hy, h1⟩ := hex.choose_spec
  obtain ⟨rfl, rfl⟩ := co_eq hu h0
  subst hx; subst hy; exact h1

theorem mp_zero (a : K) (e : L →ₐ[K] L') : mp a e (0 : PtL a L) = 0 := by
  have hn : ¬ ∃ P' : PtL a L', ∃ x y x' y', HasAffineCoordinates₂ (0 : PtL a L) x y ∧ e x = x' ∧ e y = y' ∧ HasAffineCoordinates₂ P' x' y' := by
    rintro ⟨_, x, y, _, _, ⟨h, hc⟩, -⟩
    exact Point.some_ne_zero h hc.symm
  simp only [mp, im]
  rw [dif_neg hn]

theorem co_cases {b : L} (P : Pt b) : P = 0 ∨ ∃ x y, HasAffineCoordinates₂ P x y := by
  rcases P with _ | ⟨x, y, h⟩
  · left; rfl
  · right; exact ⟨x, y, h, rfl⟩

end PadicSections.G.LtL_TR_A

namespace PadicSections.G.LtL_TR_A
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H
open WeierstrassCurve.Affine

theorem mp_comp {K L L' L'' : Type} [Field K] [Field L] [Field L'] [Field L''] [Algebra K L] [Algebra K L']
    [Algebra K L''] (a : K) (e : L →ₐ[K] L') (g : L' →ₐ[K] L'') (u : PtL a L) :
    mp a g (mp a e u) = mp a (g.comp e) u := by
  rcases co_cases u with h0 | ⟨x, y, h⟩
  · rw [h0, mp_zero, mp_zero, mp_zero]
  · exact co_uniq (co_mp a g (co_mp a e h)) (co_mp a (g.comp e) h)

theorem exists_addMonoidHom_valueAtPlace (hE2 : E2) {K N : Type} [Field K] [IsAlgClosed K] [Field N] [Algebra K N] (a : K)
    (hN : IsFunField K N) (ha : IsLegendreParameter a) (U : HPlace K N) :
    ∃ f : PtL a N →+ Pt a, ∀ v, f v = vp a v U := by
  have hadd : ∀ v w : PtL a N, vp a (v + w) U = vp a v U + vp a w U := by
    intro v w
    rw [← (hE2 K N a hN ha (v + w)).1 U, (hE2 K N a hN ha v).2.1 w, AddMonoidHom.add_apply,
      (hE2 K N a hN ha v).1 U, (hE2 K N a hN ha w).1 U]
  exact ⟨AddMonoidHom.mk' (fun v => vp a v U) hadd, fun v => rfl⟩

theorem supersingular_coords_zsmul_pow_eq_frobenius_iterate {l : ℕ} {ε : ℤˣ} {K N : Type} [Field K] [Field N] [Algebra K N] {a : K} (hS : IsSupersingularParameter l ε a)
    (k : ℕ) : ∀ (P : PtL a N) (x y : N), HasAffineCoordinates₂ P x y →
      HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ k) • P) (x ^ (l ^ 2) ^ k) (y ^ (l ^ 2) ^ k) := by
  induction k with
  | zero => intro P x y h; simpa using h
  | succ k ih =>
    intro P x y h
    have := hS.2.2 N ((((ε : ℤ) * l) ^ k) • P) _ _ (ih P x y h)
    rw [pow_succ' ((ε : ℤ) * l) k, mul_smul, pow_succ (l ^ 2) k, pow_mul x, pow_mul y]
    exact this

end PadicSections.G.LtL_TR_A

import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.HassePolynomial.Root
import Gln.AnabelianGeometry.Foundations.EllipticCurves.HassePolynomial.PrimePowerCoefficient
import Gln.AnabelianGeometry.Foundations.EllipticCurves.HassePolynomial.PointCount

namespace PadicSections.G.LtHsD
open Polynomial WeierstrassCurve.Affine

theorem legendre_map₂ {K L : Type} [Field K] [Field L] (φ : K →+* L) (b : K) :
    WeierstrassCurve.map (PadicSections.G.LocalCurveModels.LegendreAffineCurve b) φ = PadicSections.G.LocalCurveModels.LegendreAffineCurve (φ b) := by
  simp only [PadicSections.G.LocalCurveModels.LegendreAffineCurve, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem step {κ : Type} [Field κ] (l : ℕ) [hl : Fact l.Prime] (hl2 : l ≠ 2)
    (Fk : Type) [Field Fk] [Fintype Fk] [DecidableEq Fk] [DecidableEq κ] [Algebra Fk κ] [CharP Fk l]
    (a' : Fk) (ha0 : a' ≠ 0) (ha1 : a' ≠ 1)
    (hH : ((X * (X - 1) * (X - C a')) ^ ((l - 1) / 2)).coeff (l - 1) = 0)
    (P0 : ((PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄Fk).Point) (hP0 : P0 ≠ 0)
    (hP : l • Point.map (Algebra.ofId Fk κ) P0 = 0) : False := by
  classical
  have hr : ringChar Fk = l := ringChar.eq Fk l
  have hF2 : ringChar Fk ≠ 2 := by rw [hr]; exact hl2
  obtain ⟨n, -, hn⟩ := FiniteField.card Fk l
  have hq : Fintype.card Fk - 1 = l ^ (n : ℕ) - 1 := by rw [hn]
  have hc := PadicSections.G.LtHsC.count hF2 a' ha0 ha1
  rw [hn, PadicSections.G.LtHsB.coeff_q l hl2 a' hH n n.pos, sub_zero] at hc
  have e2 : ((PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄Fk) = PadicSections.G.LocalCurveModels.LegendreAffineCurve a' := by
    rw [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, legendre_map₂]; rfl
  have hP1 : l • P0 = 0 := by
    apply Point.map_injective (Algebra.ofId Fk κ)
    rw [map_nsmul, hP, map_zero]
  have : Finite ((PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄Fk).Point := by
    rw [e2]; exact Finite.of_equiv _ (PadicSections.G.LtHsC.ptE _).symm
  have hord : addOrderOf P0 = l := by
    rcases (Nat.dvd_prime hl.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hP1) with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) hP0
    · exact h
  have hdvd : l ∣ Nat.card ((PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄Fk).Point := hord ▸ addOrderOf_dvd_natCard P0
  rw [e2] at hdvd
  have h0 : (Nat.card (PadicSections.G.LocalCurveModels.LegendreAffineCurve a').Point : Fk) = 0 := (CharP.cast_eq_zero_iff Fk l _).mpr hdvd
  rw [h0] at hc
  exact zero_ne_one hc

end PadicSections.G.LtHsD

namespace PadicSections.G.LocalCurveModels
open Polynomial WeierstrassCurve.Affine

theorem Hs_holds : PadicSections.G.LocalCurveModels.H.HasseRootNoTorsionStatement := by
  intro l κ _ _ hl hl2 hchar hFbar
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨a, hok, hH⟩ := PadicSections.G.LtHsA.root (κ := κ) l hl2
  refine ⟨a, hok, ?_⟩
  intro P hP
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  exfalso
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  set Fk := IntermediateField.adjoin (ZMod l) ({a, x, y} : Set κ) with hFk
  have hint : ∀ z ∈ ({a, x, y} : Set κ), IsIntegral (ZMod l) z := fun z _ => (hFbar z).tower_top
  haveI : FiniteDimensional (ZMod l) Fk := IntermediateField.finiteDimensional_adjoin hint
  haveI : Finite Fk := Module.finite_of_finite (ZMod l)
  letI : Fintype Fk := Fintype.ofFinite Fk
  haveI : CharP Fk l := charP_of_injective_algebraMap (algebraMap (ZMod l) Fk).injective l
  let a' : Fk := ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x' : Fk := ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let y' : Fk := ⟨y, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hinj : Function.Injective (algebraMap Fk κ) := (algebraMap Fk κ).injective
  have ha0 : a' ≠ 0 := fun h => hok.2.1 (congrArg Subtype.val h)
  have ha1 : a' ≠ 1 := fun h => hok.2.2 (congrArg Subtype.val h)
  have hH' : ((X * (X - 1) * (X - C a')) ^ ((l - 1) / 2)).coeff (l - 1) = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.coeff_map]
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, map_C]
    exact hH
  have e1 : (PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄κ = PadicSections.G.LocalCurveModels.LegendreAffineCurve a := by
    rw [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, PadicSections.G.LtHsD.legendre_map₂]; rfl
  have key : ∀ (W : WeierstrassCurve.Affine κ) (_ : (PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄κ = W) (h : W.Nonsingular x y),
      l • (Point.some x y h : W.Point) = 0 → False := by
    intro W hW h hl'
    subst hW
    have h' : ((PadicSections.G.LocalCurveModels.LegendreAffineCurve a')⁄Fk).Nonsingular x' y' :=
      (baseChange_nonsingular (W := PadicSections.G.LocalCurveModels.LegendreAffineCurve a') (f := (Algebra.ofId Fk κ : Fk →ₐ[Fk] κ))
        (Algebra.ofId Fk κ : Fk →ₐ[Fk] κ).injective x' y').mp h
    refine PadicSections.G.LtHsD.step (κ := κ) l hl2 Fk a' ha0 ha1 hH' (Point.some x' y' h') (by intro h0; cases h0) ?_
    rw [Point.map_some]; exact hl'
  exact key _ e1 hxy hP

end PadicSections.G.LocalCurveModels

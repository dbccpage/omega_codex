import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.LocalFactorValuation
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PolarCoeffVanishing
theorem coeff_neg_eq_zero_of_mem {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (z : K) (hz : z ∈ C.B) (j : Fin (r + 1)) (n : ℤ) (hn : n < 0) : C.co z j n = 0 := by
  have h := congrFun ((C.ft z).2.1.1 hz) (j, (-n - 1).toNat)
  simp only [po, Pi.zero_apply] at h
  have e : -(((-n - 1).toNat : ℤ) + 1) = n := by omega
  rwa [e] at h
end PolarCoeffVanishing
theorem divisorOfProductFunction_isAwayFromConstantTerms : N1 → M2 → DivisorOfProductFunction := by
  intro hN hM2 l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X Q hQ D fn hD K _ C hC ex hex m a y ha0 hxA hyB hx1 hy1 heq => ?_⟩
  let Fa : Kˣ := Units.map ex.toMonoidHom (Units.mk0 a ha0)
  have hFa : (Fa : K) = ex a := rfl
  let Yu : Kˣ := (OneUnitPointFactor.u1unit C.toCe y hy1).unit
  have hYu : (Yu : K) = y := IsUnit.unit_spec _
  let U : DiscPoint b r → Kˣ := LinearFactorValuation.PointOneUnit C
  have hc : ∀ g : DiscPoint b r → ℤ → ℕ, ((m.prod fun p n => U p ^ g p n : Kˣ) : K) =
      m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ g p n := by
    intro g
    simp only [U, Finsupp.prod, Units.coe_prod, Units.val_pow_eq_pow_val, LinearFactorValuation.coe_pointOneUnit]
  have hW : (m.prod fun p n => U p ^ n.toNat) = Fa * Yu * (m.prod fun p n => U p ^ (-n).toNat) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hc (fun _ n => n.toNat), hc (fun _ n => (-n).toNat), hFa, hYu]
    exact heq
  have hZ : (m.prod fun p n => U p ^ n) = Fa * Yu := by
    rw [← LinearFactorCoefficients.prod_toNat_mul_inv_eq_prod_zpow m U, hW, mul_inv_cancel_right]
  obtain ⟨v, -, hyv, -, hvB⟩ := (hN K C.toCe).1 y hy1
  have hvY : ((Yu⁻¹ : Kˣ) : K) = v := Units.inv_eq_of_mul_eq_one_right (by rw [hYu]; exact hyv)
  have hYB : (Yu : K) ∈ C.B := hYu ▸ hyB
  have hYiB : ((Yu⁻¹ : Kˣ) : K) ∈ C.B := hvY ▸ hvB hyB
  refine ⟨ha0, fun P t ht => ?_⟩
  by_cases hP : ∃ j, M.PlaceReducesTo₂ P (X.w j)
  · obtain ⟨j0, hj0⟩ := hP
    obtain ⟨c, hc', rfl⟩ := DiscParameterValuation.ovr X Q hQ j0 P hj0
    have hπ := (hQ j0 c hc').2.1
    have htπ : (Q j0 c).1.valuation t = (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) :=
      le_antisymm (hπ.2 t ht.1) (ht.2 _ hπ.1)
    rw [htπ, ← LinearFactorValuation.valuation_globalFactorProduct hM2 X Q hQ m j0 c hc']
    have hco := LinearFactorValuation.coG X Q hQ C ex hex m j0
    have hco' : C.co ((Fa * Yu : Kˣ) : K) j0 = C.co ((Units.map ex.toMonoidHom (LinearFactorValuation.GlobalFactorProduct X Q hQ m j0) : Kˣ) : K) j0 := by
      rw [← hZ]; exact hco
    have hy' : C.co (Yu : K) j0 = X.e ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) * a⁻¹) j0 := by
      have e : Yu = (Fa * Yu) * Fa⁻¹ := by rw [mul_comm Fa, mul_inv_cancel_right]
      have hFi : ((Fa⁻¹ : Kˣ) : K) = ex a⁻¹ := by simp [Fa, Units.coe_map_inv]
      have hGm : ((Units.map ex.toMonoidHom (LinearFactorValuation.GlobalFactorProduct X Q hQ m j0) : Kˣ) : K) = ex (LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) := rfl
      rw [e, Units.val_mul, ← hex, map_mul ex, ← hFi, ← hGm]
      exact OneUnitCoefficients.coeff_mul_congr₂ C.toLr j0 hco' rfl
    have hyi : C.co ((Yu⁻¹ : Kˣ) : K) j0 = X.e (((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F))⁻¹ * a) j0 := by
      have e : Yu⁻¹ = (Fa * Yu)⁻¹ * Fa := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      have e2 : (((Units.map ex.toMonoidHom (LinearFactorValuation.GlobalFactorProduct X Q hQ m j0))⁻¹ : Kˣ) : K) =
          ex ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F))⁻¹ := by
        rw [← map_inv, Units.coe_map, ← Units.val_inv_eq_inv_val]; rfl
      rw [e, Units.val_mul, ← hex, map_mul ex, ← e2, ← hFa]
      exact OneUnitCoefficients.coeff_mul_congr₂ C.toLr j0 (OneUnitCoefficients.coeff_inv_congr C.toLr j0 _ _ hco') rfl
    have h1 := (((X.xp.2 ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) * a⁻¹)).2.2 j0).2.1).2
      (fun n hn => by rw [← hy']; exact PolarCoeffVanishing.coeff_neg_eq_zero_of_mem C _ hYB j0 n hn) _ hj0
    have h2 := (((X.xp.2 (((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F))⁻¹ * a)).2.2 j0).2.1).2
      (fun n hn => by rw [← hyi]; exact PolarCoeffVanishing.coeff_neg_eq_zero_of_mem C _ hYiB j0 n hn) _ hj0
    have hx' : ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) * a⁻¹)⁻¹ ∈ (Q j0 c).1 := by rw [mul_inv, inv_inv]; exact h2
    have hva : (Q j0 c).1.valuation a ≠ 0 := by simpa using ha0
    have hne : (Q j0 c).1.valuation ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) * a⁻¹) ≠ 0 := by
      rw [map_mul, map_inv₀]; simp [ha0]
    have hv : (Q j0 c).1.valuation ((LinearFactorValuation.GlobalFactorProduct X Q hQ m j0 : F) * a⁻¹) = 1 :=
      le_antisymm (((Q j0 c).1.valuation_le_one_iff _).2 h1)
        ((inv_le_one₀ (zero_lt_iff.2 hne)).1 (by rw [← map_inv₀]; exact ((Q j0 c).1.valuation_le_one_iff _).2 hx'))
    rw [map_mul, map_inv₀, mul_inv_eq_one₀ hva] at hv
    exact hv.symm
  · have hDP : DiscPointDivisor Q m P = 0 := by
      rw [LinearFactorCoefficients.dvP]
      apply Finset.sum_eq_zero
      intro p _
      have n1 : Q p.1.1 p.1.2 ≠ P := fun h => hP ⟨p.1.1, h ▸ (((hQ p.1.1 p.1.2 p.2).1 _).1 rfl).1⟩
      have n2 : Q p.1.1 0 ≠ P := fun h => hP ⟨p.1.1, h ▸ (((hQ p.1.1 0 (by simp)).1 _).1 rfl).1⟩
      simp [n1, n2]
    rw [hDP, zpow_zero]
    have hreg : ∀ g : F, ex g ∈ C.A → g ∈ P.1 := by
      intro g hg
      by_contra hgP
      have hs := (C.ft (ex g)).1.1 hg
      simp only [hex, hC] at hs
      exact hP ((hD.2 g).1 hs P hgP)
    obtain ⟨v', -, hxv, hvA, -⟩ := (hN K C.toCe).1 (ex a) hx1
    have hinv : ex a⁻¹ = v' := by
      have h1 : ex a * ex a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
      calc ex a⁻¹ = ex a⁻¹ * (ex a * v') := by rw [hxv, mul_one]
      _ = (ex a * ex a⁻¹) * v' := by ring
      _ = v' := by rw [h1, one_mul]
    have r1 := hreg a hxA
    have r2 := hreg a⁻¹ (hinv ▸ hvA hxA)
    have v1 := (P.1.valuation_le_one_iff _).2 r1
    have v2 := (P.1.valuation_le_one_iff _).2 r2
    rw [map_inv₀] at v2
    have hva : P.1.valuation a ≠ 0 := by simpa using ha0
    exact le_antisymm v1 ((inv_le_one₀ (zero_lt_iff.2 hva)).1 v2)
end PadicSections.G.LocalCurveModels

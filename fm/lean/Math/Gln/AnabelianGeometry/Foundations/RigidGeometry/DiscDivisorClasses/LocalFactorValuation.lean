import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.AlgebraicityReduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitProducts
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LinearFactorValuation
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def phi (X : DiscExpansionDatum M k τ r) (j0 : Fin (r + 1)) (p : DiscPoint b r) : F :=
  if p.1.1 = j0 then (X.ta p.1.1 - algebraMap Ω F p.1.2) / X.ta p.1.1 else 1
theorem discParameter_ne_zero (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j : Fin (r + 1)) : X.ta j ≠ 0 := by
  have := DiscParameterValuation.discParameter_sub_ne_zero X Q hQ j 0 (by simp)
  rwa [map_zero, sub_zero] at this
theorem phine (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (j0 : Fin (r + 1)) (p : DiscPoint b r) :
    phi X j0 p ≠ 0 := by
  unfold phi
  split_ifs
  · exact div_ne_zero (DiscParameterValuation.discParameter_sub_ne_zero X Q hQ _ _ p.2) (discParameter_ne_zero X Q hQ _)
  · exact one_ne_zero
def GlobalFactorProduct (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (m : DiscPoint b r →₀ ℤ) (j0 : Fin (r + 1)) : Fˣ :=
  m.prod fun p n => Units.mk0 (phi X j0 p) (phine X Q hQ j0 p) ^ n
def PointOneUnit {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (p : DiscPoint b r) : Kˣ :=
  (OneUnitPointFactor.u1unit C.toCe _ (OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2)).unit
theorem coe_pointOneUnit {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (p : DiscPoint b r) :
    (PointOneUnit C p : K) = C.pt p.1.1 (b.j p.1.2) := IsUnit.unit_spec _
theorem coG (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
    (C : PolarGapLaurentChart D ℂ_[l] K) (ex : F →+* K) (hex : ∀ a, C.co (ex a) = X.e a) (m : DiscPoint b r →₀ ℤ) (j0 : Fin (r + 1)) :
    C.co ((m.prod fun p n => PointOneUnit C p ^ n : Kˣ) : K) j0 = C.co (ex (GlobalFactorProduct X Q hQ m j0 : F)) j0 := by
  have c1 : ∀ p, C.co ((Units.map ex.toMonoidHom (Units.mk0 (phi X j0 p) (phine X Q hQ j0 p)) : Kˣ) : K) j0 =
      C.co (PointOneUnit C p : K) j0 := by
    intro p
    by_cases h : p.1.1 = j0
    · simp only [phi, if_pos h, Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coe_pointOneUnit]
      rw [← h]
      exact LinearFactorCoefficients.coeff_linearFactor X C ex hex p.1.1 p.1.2 (discParameter_ne_zero X Q hQ _)
    · simp only [phi, if_neg h, Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_one, coe_pointOneUnit]
      exact (LinearFactorCoefficients.coeff_pt_of_ne C j0 p.1.1 _ (Ne.symm h)).symm
  have e2 : ex (GlobalFactorProduct X Q hQ m j0 : F) = ((Units.map ex.toMonoidHom (GlobalFactorProduct X Q hQ m j0) : Kˣ) : K) := rfl
  rw [e2]
  have e3 : Units.map ex.toMonoidHom (GlobalFactorProduct X Q hQ m j0) =
      m.prod fun p n => (Units.map ex.toMonoidHom (Units.mk0 (phi X j0 p) (phine X Q hQ j0 p))) ^ n := by
    simp only [GlobalFactorProduct, Finsupp.prod, map_prod, map_zpow]
  rw [e3]
  simp only [Finsupp.prod]
  exact OneUnitCoefficients.prodc C.toLr j0 _ _ _ fun p _ => OneUnitCoefficients.coeff_zpow_congr C.toLr j0 _ _ (c1 p).symm _
theorem valuation_globalFactorProduct (hM2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q) (m : DiscPoint b r →₀ ℤ)
    (j0 : Fin (r + 1)) (c : Ω) (hc : ‖b.j c‖ < 1) :
    (Q j0 c).1.valuation (GlobalFactorProduct X Q hQ m j0 : F) =
      (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ^ (DiscPointDivisor Q m (Q j0 c)) := by
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  have hπ := (hQ j0 c hc).2.1
  have hπ0 : (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ≠ 0 := Voc_unif_ne_zero _ hπ
  let e : DiscPoint b r → ℤ := fun p =>
    if p.1.1 = j0 then ((if p.1.2 = c then 1 else 0) - (if (0 : Ω) = c then 1 else 0)) else 0
  have hv1 : ∀ z : Ω, (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F z) =
      if z = c then (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) else 1 := by
    intro z
    by_cases hz : z = c
    · subst hz; simp
    · rw [if_neg hz]; exact DiscParameterValuation.vta X Q hQ j0 c z hc hz
  have hv0 : (Q j0 c).1.valuation (X.ta j0) =
      if (0 : Ω) = c then (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) else 1 := by
    have := hv1 0
    rwa [map_zero, sub_zero] at this
  have hphi : ∀ p, (Q j0 c).1.valuation (phi X j0 p) = (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ^ e p := by
    intro p
    by_cases h : p.1.1 = j0
    · simp only [phi, e, if_pos h]
      rw [h, map_div₀, hv1, hv0]
      split_ifs <;> simp [hπ0]
    · simp [phi, e, h]
  have hexp : DiscPointDivisor Q m (Q j0 c) = ∑ p ∈ m.support, e p * m p := by
    rw [LinearFactorCoefficients.dvP]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm]
    congr 1
    by_cases h : p.1.1 = j0
    · have i1 : Q p.1.1 p.1.2 = Q j0 c ↔ p.1.2 = c :=
        ⟨fun h' => (DiscParameterValuation.discPlace_injective₂ hM2 X Q hQ _ _ _ _ p.2 hc h').2, fun h' => by rw [h, h']⟩
      have i2 : Q p.1.1 0 = Q j0 c ↔ (0 : Ω) = c :=
        ⟨fun h' => (DiscParameterValuation.discPlace_injective₂ hM2 X Q hQ _ _ _ _ h00 hc h').2, fun h' => by rw [h, h']⟩
      simp only [e, if_pos h, i1, i2]
    · have i1 : Q p.1.1 p.1.2 ≠ Q j0 c := fun h' => h (DiscParameterValuation.discPlace_injective₂ hM2 X Q hQ _ _ _ _ p.2 hc h').1
      have i2 : Q p.1.1 0 ≠ Q j0 c := fun h' => h (DiscParameterValuation.discPlace_injective₂ hM2 X Q hQ _ _ _ _ h00 hc h').1
      simp [e, h, i1, i2]
  rw [hexp]
  simp only [GlobalFactorProduct, Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_prod, map_zpow₀, hphi, ← zpow_mul]
  exact LinearFactorCoefficients.prod_zpow_eq_zpow_sum₂ _ hπ0 _ _
end LinearFactorValuation
end PadicSections.G.LocalCurveModels

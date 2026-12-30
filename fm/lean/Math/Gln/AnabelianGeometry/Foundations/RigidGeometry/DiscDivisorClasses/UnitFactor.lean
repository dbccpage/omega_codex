import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitProducts
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem discFunctionQuotientOneUnit_isAwayFromConstantTerms : M2 → DiscFunctionQuotientOneUnit := by
  intro hM2 l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X Q hQ D fn hD K _ C hC ex hex m f hDv hfU => ?_⟩
  have hval := hDv.2
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  have hta0 : ∀ j, X.ta j ≠ 0 := fun j => by
    have := DiscParameterValuation.discParameter_sub_ne_zero X Q hQ j 0 h00
    rwa [map_zero, sub_zero] at this
  have hAm : ex f ∈ C.A := by
    have pole : ∀ P : HPlace Ω F, f ∉ P.1 → ∃ j, M.PlaceReducesTo₂ P (X.w j) := by
      intro P hP
      by_contra hno
      simp only [not_exists] at hno
      obtain ⟨t, ht⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 P
      have h0 : DiscPointDivisor Q m P = 0 := by
        rw [LinearFactorCoefficients.dvP]
        apply Finset.sum_eq_zero
        intro p _
        have n1 : Q p.1.1 p.1.2 ≠ P := fun h => hno p.1.1 (h ▸ (((hQ p.1.1 p.1.2 p.2).1 _).1 rfl).1)
        have n2 : Q p.1.1 0 ≠ P := fun h => hno p.1.1 (h ▸ (((hQ p.1.1 0 h00).1 _).1 rfl).1)
        simp [n1, n2]
      have := hval P t ht
      rw [h0, zpow_zero] at this
      exact hP ((P.1.valuation_le_one_iff f).1 this.le)
    exact (C.ft (ex f)).1.2 (by simp only [hex, hC]; exact (hD.2 f).2 pole)
  let U : DiscPoint b r → Kˣ := fun p => (OneUnitPointFactor.u1unit C.toCe _ (OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2)).unit
  have hU : ∀ p, (U p : K) = C.pt p.1.1 (b.j p.1.2) := fun p => IsUnit.unit_spec _
  have hU1 : ∀ p, U1 (U p : K) := fun p => by rw [hU]; exact OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2
  let Lu : Kˣ := m.prod fun p n => U p ^ n.toNat
  let Ru : Kˣ := m.prod fun p n => U p ^ (-n).toNat
  have hc : ∀ g : DiscPoint b r → ℤ → ℕ, ((m.prod fun p n => U p ^ g p n : Kˣ) : K) =
      m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ g p n := by
    intro g
    simp only [Finsupp.prod, Units.coe_prod, Units.val_pow_eq_pow_val, hU]
  let fu : Fˣ := Units.mk0 f hDv.1
  let Fu : Kˣ := Units.map ex.toMonoidHom fu
  have hFu : (Fu : K) = ex f := rfl
  let yu : Kˣ := Lu * Ru⁻¹ * Fu⁻¹
  have hW : Fu * yu * Ru = Lu := by
    calc Fu * yu * Ru = Lu * (Fu * Fu⁻¹) * (Ru⁻¹ * Ru) := by simp only [yu]; ac_rfl
    _ = Lu := by simp
  have hy1 : U1 (yu : K) := by
    have hL : U1 (Lu : K) := LinearFactorCoefficients.u1prod C.toCe m.support U (fun p => (m p).toNat) hU1
    have hR : U1 (Ru : K) := LinearFactorCoefficients.u1prod C.toCe m.support U (fun p => (-m p).toNat) hU1
    have hF : U1 (Fu : K) := hFu ▸ hfU
    exact OneUnitCoefficients.isOneUnit_mul C.toCe (OneUnitCoefficients.isOneUnit_mul C.toCe hL (OneUnitCoefficients.isOneUnit_inv C.toCe _ hR)) (OneUnitCoefficients.isOneUnit_inv C.toCe _ hF)
  have hneg : ∀ j0 n, n < 0 → C.co (yu : K) j0 n = 0 := by
    intro j0 n hn
    let φu : DiscPoint b r → Fˣ := fun p => if p.1.1 = j0 then Units.mk0 ((X.ta p.1.1 - algebraMap Ω F p.1.2) / X.ta p.1.1)
        (div_ne_zero (DiscParameterValuation.discParameter_sub_ne_zero X Q hQ _ _ p.2) (hta0 _)) else 1
    let G : Fˣ := m.prod fun p n => φu p ^ n
    have c1 : ∀ p, C.co ((Units.map ex.toMonoidHom (φu p) : Kˣ) : K) j0 = C.co (U p : K) j0 := by
      intro p
      by_cases h : p.1.1 = j0
      · simp only [φu, if_pos h, Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hU]
        rw [← h]
        exact LinearFactorCoefficients.coeff_linearFactor X C ex hex p.1.1 p.1.2 (hta0 _)
      · simp only [φu, if_neg h, map_one, Units.val_one, hU]
        exact (LinearFactorCoefficients.coeff_pt_of_ne C j0 p.1.1 _ (Ne.symm h)).symm
    have c2 : C.co ((Lu * Ru⁻¹ : Kˣ) : K) j0 = C.co ((Units.map ex.toMonoidHom G : Kˣ) : K) j0 := by
      have e1 : Lu * Ru⁻¹ = m.prod fun p n => U p ^ n := LinearFactorCoefficients.prod_toNat_mul_inv_eq_prod_zpow m U
      have e2 : Units.map ex.toMonoidHom G = m.prod fun p n => (Units.map ex.toMonoidHom (φu p)) ^ n := by
        simp only [G, Finsupp.prod, map_prod, map_zpow]
      rw [e1, e2]
      simp only [Finsupp.prod]
      exact OneUnitCoefficients.prodc C.toLr j0 _ _ _ fun p _ => OneUnitCoefficients.coeff_zpow_congr C.toLr j0 _ _ (c1 p).symm _
    have c3 : C.co (yu : K) j0 = X.e ((G : F) * f⁻¹) j0 := by
      rw [← hex, map_mul]
      show C.co (((Lu * Ru⁻¹) * Fu⁻¹ : Kˣ) : K) j0 = _
      rw [Units.val_mul]
      exact OneUnitCoefficients.coeff_mul_congr₂ C.toLr j0 c2 rfl
    have c4 : ∀ P : HPlace Ω F, M.PlaceReducesTo₂ P (X.w j0) → (G : F) * f⁻¹ ∈ P.1 := by
      intro P hP
      obtain ⟨c, hc, rfl⟩ := DiscParameterValuation.ovr X Q hQ j0 P hP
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
      have hphi : ∀ p, (Q j0 c).1.valuation ((φu p : Fˣ) : F) = (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ^ e p := by
        intro p
        by_cases h : p.1.1 = j0
        · simp only [φu, e, if_pos h, Units.val_mk0]
          rw [h, map_div₀, hv1, hv0]
          split_ifs <;> simp [hπ0]
        · simp [φu, e, h]
      have hvG : (Q j0 c).1.valuation (G : F) =
          (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ^ (∑ p ∈ m.support, e p * m p) := by
        simp only [G, Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, hphi, ← zpow_mul]
        exact LinearFactorCoefficients.prod_zpow_eq_zpow_sum₂ _ hπ0 _ _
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
      have hvf : (Q j0 c).1.valuation f =
          (Q j0 c).1.valuation (X.ta j0 - algebraMap Ω F c) ^ (∑ p ∈ m.support, e p * m p) := by
        rw [hval _ _ hπ, hexp]
      apply ((Q j0 c).1.valuation_le_one_iff _).1
      rw [map_mul, map_inv₀, hvG, hvf, mul_inv_cancel₀ (zpow_ne_zero _ hπ0)]
    rw [c3]
    exact (((X.xp.2 ((G : F) * f⁻¹)).2.2 j0).2.1).1 c4 n hn
  have hB : (yu : K) ∈ C.B := by
    refine (C.ft (yu : K)).2.1.2 ?_
    funext q
    simp only [po, Pi.zero_apply]
    exact hneg q.1 _ (by omega)
  refine ⟨hAm, (yu : K), hB, hy1, ?_⟩
  rw [← hc (fun _ n => n.toNat), ← hc (fun _ n => (-n).toNat)]
  show (Lu : K) = ex f * yu * (Ru : K)
  rw [← hW]
  simp only [Units.val_mul, hFu]
end PadicSections.G.LocalCurveModels

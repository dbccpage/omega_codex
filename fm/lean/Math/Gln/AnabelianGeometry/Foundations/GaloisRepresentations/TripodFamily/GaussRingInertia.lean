import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.GaussRingUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.GaussValuationStable

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

def RestrictAutToValuationRing (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hgu : ∀ a, g a ∈ u ↔ a ∈ u) : u →+* u where
  toFun a := ⟨g a, (hgu a).2 a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem residue_comp_restrictAut_of_inertia (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hgu : ∀ a, g a ∈ u ↔ a ∈ u)
    (hg : ∀ a ∈ u, u.valuation (g a - a) < 1) :
    (IsLocalRing.residue u).comp (RestrictAutToValuationRing u g hgu) = IsLocalRing.residue u := by
  ext a
  simp only [RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact hg a a.2

theorem valuation_coeff_sub_map_lt_one (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hgu : ∀ a, g a ∈ u ↔ a ∈ u)
    (hg : ∀ a ∈ u, u.valuation (g a - a) < 1) (c : HE.Cl K) (hc : c ∈ u) (f h : Polynomial (HE.Cl K))
    (hf : ∀ i, f.coeff i ∈ u) (hh : ∀ i, h.coeff i ∈ u) (n : ℕ) :
    u.valuation ((Polynomial.C (g c) * f.map (g : HE.Cl K →+* HE.Cl K) * h -
      Polynomial.C c * f * h.map (g : HE.Cl K →+* HE.Cl K)).coeff n) < 1 := by
  obtain ⟨f', hf'⟩ := (Polynomial.mem_lifts f).1
    ((Polynomial.lifts_iff_coeff_lifts (f := (u.subtype : u →+* HE.Cl K)) f).2 (fun i => ⟨⟨_, hf i⟩, rfl⟩))
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts h).1
    ((Polynomial.lifts_iff_coeff_lifts (f := (u.subtype : u →+* HE.Cl K)) h).2 (fun i => ⟨⟨_, hh i⟩, rfl⟩))
  set gu := RestrictAutToValuationRing u g hgu
  have hsub : (u.subtype : u →+* HE.Cl K).comp gu = (g : HE.Cl K →+* HE.Cl K).comp u.subtype := by
    ext a; rfl
  let c' : u := ⟨c, hc⟩
  let R' : Polynomial u := Polynomial.C (gu c') * f'.map gu * h' - Polynomial.C c' * f' * h'.map gu
  have hR : R'.map u.subtype = Polynomial.C (g c) * f.map (g : HE.Cl K →+* HE.Cl K) * h -
      Polynomial.C c * f * h.map (g : HE.Cl K →+* HE.Cl K) := by
    simp only [R', Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hsub,
      ← hf', ← hh']
    rfl
  have hz : R'.map (IsLocalRing.residue u) = 0 := by
    have e : (IsLocalRing.residue u).comp gu = IsLocalRing.residue u := residue_comp_restrictAut_of_inertia u g hgu hg
    simp only [R', Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      ← RingHom.comp_apply (IsLocalRing.residue u) gu]
    rw [e, sub_self]
  have hn : IsLocalRing.residue u (R'.coeff n) = 0 := by
    rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hn
  rw [← hR, Polynomial.coeff_map]
  exact hn

theorem inertia_acts_trivially_gaussRing_residue (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (Lr K))
    (hV : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V) (g : HE.GK K) (hgu : ∀ a, g a ∈ u ↔ a ∈ u)
    (hg : ∀ a ∈ u, u.valuation (g a - a) < 1) (x : Lr K) (hx : x ∈ V) :
    V.valuation (coefficientGaloisAction g x - x) < 1 := by
  by_cases x0 : x = 0
  · subst x0; simp
  have hnum : x.num ≠ 0 := fun h => x0 (by rw [← RatFunc.num_div_denom x, h]; simp)
  have hden : x.denom ≠ 0 := x.denom_ne_zero
  obtain ⟨i0, hc0, hm0⟩ := exists_coeff_max_valuation₂ u _ hnum
  obtain ⟨j0, hd0, hn0⟩ := exists_coeff_max_valuation₂ u _ hden
  obtain ⟨hf0, hf1⟩ := primitive_normalize_coeff u _ i0 hc0 hm0
  obtain ⟨hh0, hh1⟩ := primitive_normalize_coeff u _ j0 hd0 hn0
  set a := x.num.coeff i0
  set b := x.denom.coeff j0
  set f0 := Polynomial.C a⁻¹ * x.num
  set h0 := Polynomial.C b⁻¹ * x.denom
  have hx' : x = algebraMap (HE.Cl K) (Lr K) a * PolynomialToRatFunc f0 /
      (algebraMap (HE.Cl K) (Lr K) b * PolynomialToRatFunc h0) := by
    conv_lhs => rw [eq_num_div_denom_polynomialToRatFunc x, polynomialToRatFunc_eq_coeff_mul_normalize _ i0 hc0, polynomialToRatFunc_eq_coeff_mul_normalize _ j0 hd0]
  have hcu : a / b ∈ u := by
    have h1 : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 hx
    conv_lhs at h1 => rw [eq_num_div_denom_polynomialToRatFunc x]
    rw [map_div₀, gaussRing_valuation u V hV _ i0 hc0 hm0, gaussRing_valuation u V hV _ j0 hd0 hn0,
      ← map_div₀, ← map_div₀, gaussRing_valuation_constant u V hV] at h1
    exact (u.valuation_le_one_iff _).1 h1
  set c := a / b
  have he0 : V.valuation (PolynomialToRatFunc h0) = 1 := hV.2 _ hh0 ⟨j0, hh1⟩
  have hg0 : ∀ i, (h0.map (g : HE.Cl K →+* HE.Cl K)).coeff i ∈ u := by
    intro i; rw [Polynomial.coeff_map]; exact (hgu _).2 (hh0 i)
  have he1 : V.valuation (PolynomialToRatFunc (h0.map (g : HE.Cl K →+* HE.Cl K))) = 1 :=
    hV.2 _ hg0 ⟨j0, by rw [Polynomial.coeff_map]; exact (GaussRingComap.val_g u g hgu _).2 hh1⟩
  have hB : PolynomialToRatFunc (h0.map (g : HE.Cl K →+* HE.Cl K)) ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hD : PolynomialToRatFunc h0 ≠ 0 := by
    intro h; rw [h, map_zero] at he0; exact zero_ne_one he0
  have hb0 : algebraMap (HE.Cl K) (Lr K) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (HE.Cl K) (Lr K)).injective]; exact hd0
  have hx2 : x = algebraMap (HE.Cl K) (Lr K) c * PolynomialToRatFunc f0 / PolynomialToRatFunc h0 := by
    rw [hx', map_div₀]; field_simp
  have hmx : coefficientGaloisAction g x = algebraMap (HE.Cl K) (Lr K) (g c) * PolynomialToRatFunc (f0.map (g : HE.Cl K →+* HE.Cl K)) /
      PolynomialToRatFunc (h0.map (g : HE.Cl K →+* HE.Cl K)) := by
    conv_lhs => rw [hx2]
    rw [map_div₀, map_mul, coeffAction_polynomialToRatFunc, coeffAction_polynomialToRatFunc, show coefficientGaloisAction g (algebraMap (HE.Cl K) (Lr K) c) =
      algebraMap (HE.Cl K) (Lr K) (g c) from tT_C _ c]
  set R := Polynomial.C (g c) * f0.map (g : HE.Cl K →+* HE.Cl K) * h0 -
      Polynomial.C c * f0 * h0.map (g : HE.Cl K →+* HE.Cl K) with hRdef
  have hdiff : coefficientGaloisAction g x - x = PolynomialToRatFunc R /
      (PolynomialToRatFunc (h0.map (g : HE.Cl K →+* HE.Cl K)) * PolynomialToRatFunc h0) := by
    rw [hmx]
    conv_lhs => rw [hx2]
    rw [div_sub_div _ _ hB hD, hRdef]
    congr 1
    simp only [PolynomialToRatFunc, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    ring
  rw [hdiff, map_div₀, map_mul, he0, he1, mul_one, div_one]
  by_cases hR0 : R = 0
  · rw [hR0]; simp
  obtain ⟨k0, hk0, hkm⟩ := exists_coeff_max_valuation₂ u R hR0
  rw [gaussRing_valuation u V hV R k0 hk0 hkm]
  exact gaussRing_valuation_lt u V hV _ (valuation_coeff_sub_map_lt_one u g hgu hg c hcu f0 h0 hf0 hh0 k0)

end AffineCurveCorrespondences
end G
end PadicSections

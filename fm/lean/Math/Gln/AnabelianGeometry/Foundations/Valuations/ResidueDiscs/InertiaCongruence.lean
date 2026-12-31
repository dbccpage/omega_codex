import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.InertiaKeepsGaussRing
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.UnitOnDisc
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuesAtPlaces

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

theorem inert_holds : InertiaValueCongruence := by
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE T v hTadd hv O V hOV t ht inst R W1 W2 hset hRD hW1 hW2 u1 u2 D1 D2 hout z1 z2 hz1 hz2
    hv1 hv2 τ hτ hT0
  obtain ⟨hFF, -, hfixc, hfixe, -, hecP, -⟩ := hC k K hK Q s hs Om F act eta xP cP hSet
  obtain ⟨hP01, hev, -, -, -, hg0, hgdiv, hEeta, hEP0, -, hTl0, -⟩ := hE
  haveI : IsAlgClosed Om := hset.1
  have hB := functionFieldDivisorFacts_of (K := Om) (F := F) hFF
  have hU := hB.unif
  have hn : 0 < l ^ c := pow_pos hl.pos c
  have hσK : ∀ a : K, (act τ).σ (algebraMap K F a) = algebraMap K F a := hSet.2.1 τ
  have hσOm : ∀ x : Om, (act τ).σ (algebraMap Om F x) = algebraMap Om F (τ x) := hSet.2.2.1 τ
  have hσeta : HPlace.push (act τ) eta = eta := (hfixe τ).1
  have hσP0 : HPlace.push (act τ) (cP P0) = cP P0 := hfixc τ P0
  have hσH : HDiv.push (act τ) (Finsupp.single xP 1 - Finsupp.single (cP P1) 1) =
      Finsupp.single xP 1 - Finsupp.single (cP P1) 1 := by
    rw [map_sub, hDiv_push_single_of_push_eq _ _ (hfixe τ).2, hDiv_push_single_of_push_eq _ _ (hfixc τ P1)]
  obtain ⟨hD3A, hD3m, hyp126⟩ := inertiaPreservesReduction_holds k Om O K F hset hSet.1.2.2.2.2.1
    hSet.1.2.2.2.2.2.2 R.Gr hRD.2.1 hRD.2.2.1 (act τ) τ.toRingEquiv hσK (fun x => hσOm x)
    hτ.1 hτ.2
  have hvdiv : IsDivOf Om F (v τ) (HDiv.push (act τ) E - E) := by
    have h := (hv τ).2
    rw [hT0, hTl0] at h
    simpa using h
  have hv0 : v τ ≠ 0 := (hv τ).1
  have hσg := isDivOf_aut_push (act τ) hgdiv
  have hφ := isDivOf_mul_add₈ (isDivOf_mul_add₈ (isDivOf_pow_smul hvdiv (l ^ c)) hσg)
    (isDivOf_inv_neg₅ hgdiv)
  rw [map_sub, hσH, map_nsmul] at hφ
  have e0 : ((l ^ c : ℕ) : ℤ) • (HDiv.push (act τ) E - E) +
      (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • HDiv.push (act τ) E) +
      -(Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • E) = 0 := by
    ext P; simp; ring
  rw [e0] at hφ
  obtain ⟨cc, hcc⟩ := hB.cst _ hφ
  have hσg0 : (act τ).σ g ≠ 0 := by simpa using hg0
  have hcc0 : cc ≠ 0 := by
    intro h; rw [h, map_zero] at hcc
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv0) hσg0) (inv_ne_zero hg0)) hcc
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq cc hn
  have hd0 : d ≠ 0 := by rintro rfl; exact hcc0 (by rw [← hd, zero_pow hn.ne'])
  have hdF : algebraMap Om F d ≠ 0 := (map_ne_zero _).2 hd0
  have hw : (v τ * (algebraMap Om F d)⁻¹) ^ (l ^ c) * (act τ).σ g = g := by
    have h1 : v τ ^ (l ^ c) * (act τ).σ g = algebraMap Om F cc * g := by
      rw [← hcc]; field_simp
    rw [mul_pow, inv_pow, ← map_pow, hd, mul_right_comm, h1]
    field_simp [(map_ne_zero (algebraMap Om F)).2 hcc0]
  have hlRes : ((l : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h0
    have h1 : ((l : ℕ) : K) = 0 := by
      rw [← map_natCast (algebraMap (IsLocalRing.ResidueField O) K), h0, map_zero]
    exact ((map_ne_zero (algebraMap k K)).2 hlk) (by rw [map_natCast]; exact h1)
  have perj : ∀ (u : F) (D : HDiv Om F) (W : HPlace (IsLocalRing.ResidueField O) K)
      (P : HPlace Om F), u ≠ 0 → R.Gr.A.valuation (g * u ^ (l ^ c)) = 1 →
      IsDivOf Om F (g * u ^ (l ^ c)) (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 +
        ((l ^ c : ℕ) : ℤ) • D) → (∀ P' : HPlace Om F, R.Gr.RedAt P' W → D P' = 0) →
      R.Gr.RedAt P W →
      v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹ ∈ R.Gr.A ∧
      R.Gr.A.valuation (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) = 1 ∧
      R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) ^ (l ^ c) = 1 ∧
      ∃ (a : Om) (ha : a ∈ O),
        P.1.valuation (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹ - algebraMap Om F a) < 1 ∧
        W.1.valuation (R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) -
          algebraMap _ K (IsLocalRing.residue O ⟨a, ha⟩)) < 1 := by
    intro u D W P hu hGv hGd hD hP
    have hσu : (act τ).σ u ≠ 0 := by simpa using hu
    have hG0 : g * u ^ (l ^ c) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ hu)
    have hkey : (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) ^ (l ^ c) *
        (act τ).σ (g * u ^ (l ^ c)) = g * u ^ (l ^ c) := by
      rw [map_mul, map_pow]
      have e1 : (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) ^ (l ^ c) *
          ((act τ).σ g * (act τ).σ u ^ (l ^ c)) =
          ((v τ * (algebraMap Om F d)⁻¹) ^ (l ^ c) * (act τ).σ g) * u ^ (l ^ c) := by
        have hσn : (act τ).σ u ^ (l ^ c) ≠ 0 := pow_ne_zero _ hσu
        rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow]
        field_simp
      rw [e1, hw]
    have hGA : g * u ^ (l ^ c) ∈ R.Gr.A := (R.Gr.A.valuation_le_one_iff _).1 hGv.le
    have hσGA : (act τ).σ (g * u ^ (l ^ c)) ∈ R.Gr.A := (hD3A _).1 hGA
    have hσGm := hD3m _ hGA
    have hσGv : R.Gr.A.valuation ((act τ).σ (g * u ^ (l ^ c))) = 1 := by
      rw [← hGv]; exact Valuation.map_eq_of_sub_lt _ (by rw [hGv]; exact hσGm)
    have hn0 : l ^ c ≠ 0 := hn.ne'
    have hfv : R.Gr.A.valuation (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) = 1 := by
      have h := congrArg R.Gr.A.valuation hkey
      rw [map_mul, map_pow, hσGv, hGv, mul_one] at h
      exact (pow_eq_one_iff.1 h).resolve_right hn0
    have hfA := (R.Gr.A.valuation_le_one_iff _).1 hfv.le
    have hred : R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) ^ (l ^ c) = 1 := by
      have h := congrArg R.Gr.red hkey
      rw [goodRed_red_mul₅ _ (pow_mem hfA _) hσGA, goodRed_red_pow _ hfA,
        goodRed_red_eq_of_valuation_sub_lt_one _ hσGA hGA hσGm] at h
      have hr0 : R.Gr.red (g * u ^ (l ^ c)) ≠ 0 := by
        rw [PadicSections.V.Defs_red_mem _ hGA]; intro h0
        have := (R.Gr.res_eq_zero ⟨_, hGA⟩).1 h0
        rw [hGv] at this; exact lt_irrefl _ this
      exact mul_eq_right₀ hr0 |>.1 h
    have hdisc : ∀ P' : HPlace Om F, R.Gr.RedAt P' W →
        P'.1.valuation (v τ * (algebraMap Om F d)⁻¹ * u * ((act τ).σ u)⁻¹) = 1 := by
      intro P' hP'
      have hσd := isDivOf_aut_push (act τ) hGd
      rw [map_add, hσH, map_zsmul] at hσd
      have heq := valuation_eq_of_isDivOf_apply_eq hGd hσd P' (hU P') (by
        have h1 : D P' = 0 := hD P' hP'
        have h2 : HDiv.push (act τ) D P' = 0 := by
          rw [hDiv_push_apply_eq_inv]
          apply hD
          have := hyp126 (HPlace.push (act τ).inv P') W
          rw [HPlace.push_inv] at this
          exact this.1 hP'
        simp [h1, h2])
      have h := congrArg P'.1.valuation hkey
      rw [map_mul, map_pow, ← heq] at h
      have hne : P'.1.valuation (g * u ^ (l ^ c)) ≠ 0 := (Valuation.ne_zero_iff _).2 hG0
      exact (pow_eq_one_iff.1 (mul_eq_right₀ hne |>.1 h)).resolve_right hn0
    obtain ⟨-, a, ha, h1, h2⟩ := discUnitReduction_holds Om O F K ∅ hset R _ hfA hfv W hdisc P hP
    exact ⟨hfA, hfv, hred, a, ha, h1, h2⟩
  obtain ⟨hu1, hG1v, hG1d, hD1, hu2, hG2v, hG2d, hD2⟩ := hout
  have heta : R.Gr.RedAt eta W1 := hRD.2.2.2.1 (IsScalarTower.toAlgHom k K Om) eta
    (fun a => hSet.2.2.2.2.1 a) W1 (by rw [hW1, ← hOV]; rfl)
  have hP0d : R.Gr.RedAt (cP P0) W2 := hRD.2.2.2.2 (cP P0) W2 (by rw [hSet.2.2.2.2.2.2 P0, hW2])
  obtain ⟨hf1A, hf1v, hf1r, a1, ha1, hva1, hwa1⟩ := perj u1 D1 W1 eta hu1 hG1v hG1d hD1 heta
  obtain ⟨hf2A, hf2v, hf2r, a2, ha2, hva2, hwa2⟩ := perj u2 D2 W2 (cP P0) hu2 hG2v hG2d hD2 hP0d
  have hσu1 : (act τ).σ u1 ≠ 0 := by simpa using hu1
  have hσu2 : (act τ).σ u2 ≠ 0 := by simpa using hu2
  have hq : R.Gr.A.valuation (u1 * u2⁻¹) = 1 := by
    have h : (u1 * u2⁻¹) ^ (l ^ c) = (g * u1 ^ (l ^ c)) * (g * u2 ^ (l ^ c))⁻¹ := by
      rw [mul_pow, inv_pow]; field_simp
    have h' : R.Gr.A.valuation (u1 * u2⁻¹) ^ (l ^ c) = 1 := by
      rw [← map_pow, h, map_mul, map_inv₀, hG1v, hG2v, inv_one, mul_one]
    exact (pow_eq_one_iff.1 h').resolve_right hn.ne'
  have hqA := (R.Gr.A.valuation_le_one_iff _).1 hq.le
  have hσq := hD3m _ hqA
  have hσqv : R.Gr.A.valuation ((act τ).σ (u1 * u2⁻¹)) = 1 := by
    rw [← hq]; exact Valuation.map_eq_of_sub_lt _ (by rw [hq]; exact hσq)
  have hrr : R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u1 * ((act τ).σ u1)⁻¹) =
      R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u2 * ((act τ).σ u2)⁻¹) := by
    apply goodRed_red_eq_of_valuation_sub_lt_one _ hf1A hf2A
    have e : v τ * (algebraMap Om F d)⁻¹ * u1 * ((act τ).σ u1)⁻¹ -
        v τ * (algebraMap Om F d)⁻¹ * u2 * ((act τ).σ u2)⁻¹ =
        v τ * (algebraMap Om F d)⁻¹ * u2 * ((act τ).σ u2)⁻¹ *
          -((act τ).σ (u1 * u2⁻¹) - u1 * u2⁻¹) * ((act τ).σ (u1 * u2⁻¹))⁻¹ := by
      rw [map_mul, map_inv₀]; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, hf2v, hσqv, one_mul, inv_one, mul_one]
    exact hσq
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  haveI : NeZero (((l ^ c : ℕ)) : IsLocalRing.ResidueField O) :=
    ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hlRes⟩
  haveI : NeZero (l ^ c) := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField O) (l ^ c)
  have hζK := hζ.map_of_injective (algebraMap (IsLocalRing.ResidueField O) K).injective
  obtain ⟨i, -, hi⟩ := hζK.eq_pow_of_pow_eq_one hf1r
  have he0 : ζ ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn.ne')
  have hres : ∀ (W : HPlace (IsLocalRing.ResidueField O) K) (a : Om) (ha : a ∈ O),
      W.1.valuation (R.Gr.red (v τ * (algebraMap Om F d)⁻¹ * u1 * ((act τ).σ u1)⁻¹) -
        algebraMap _ K (IsLocalRing.residue O ⟨a, ha⟩)) < 1 →
      IsLocalRing.residue O ⟨a, ha⟩ = ζ ^ i := by
    intro W a ha h
    rw [← hi, ← map_pow, ← map_sub] at h
    by_contra hne
    have h1 := place_valuation_algebraMap_eq_one₁₁ W (sub_ne_zero.2 (Ne.symm hne))
    rw [h1] at h; exact lt_irrefl _ h
  have hr1 := hres W1 a1 ha1 hwa1
  have hr2 := hres W2 a2 ha2 (by rw [hrr]; exact hwa2)
  have hsub : O.valuation (a1 - a2) < 1 := by
    have h : IsLocalRing.residue O ⟨a1 - a2, sub_mem ha1 ha2⟩ = 0 := by
      have e : (⟨a1 - a2, sub_mem ha1 ha2⟩ : O) = ⟨a1, ha1⟩ - ⟨a2, ha2⟩ := rfl
      rw [e, map_sub, hr1, hr2, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff] at h
    exact (ValuationSubring.valuation_lt_one_iff O _).1 h
  have ha2v : O.valuation a2 = 1 := by
    have h : IsUnit (⟨a2, ha2⟩ : O) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hr2]
      exact he0
    exact (ValuationSubring.valuation_eq_one_iff O _).1 h
  have hUv : UnitAt2 eta (cP P0) (v τ) := by
    have hpe : HDiv.push (act τ) E eta = E eta := by
      have := HDiv.push_apply (act τ) E eta; rwa [hσeta] at this
    have hp0 : HDiv.push (act τ) E (cP P0) = E (cP P0) := by
      have := HDiv.push_apply (act τ) E (cP P0); rwa [hσP0] at this
    exact ⟨valuation_eq_one_of_isDivOf_of_exists_isUnif hvdiv eta (hU eta) (by simp [hpe]),
      valuation_eq_one_of_isDivOf_of_exists_isUnif hvdiv (cP P0) (hU _) (by simp [hp0])⟩
  obtain ⟨-, cv, hcv, hevv⟩ := hev (v τ) hUv
  have hne : eta ≠ cP P0 := (hecP P0).1
  have hcve := hcv eta (by simp [Finsupp.mem_support_iff, hne])
  have hcv0 := hcv (cP P0) (by simp [Finsupp.mem_support_iff, hne, Ne.symm hne])
  have hevv' : ev (v τ) = cv eta * (cv (cP P0))⁻¹ := by
    classical
    rw [hevv, Finsupp.prod_of_support_subset _ (s := {eta, cP P0}) ?_ (fun V m => cv V ^ m)
      (fun _ _ => zpow_zero _), Finset.prod_pair hne]
    · simp [hne, Ne.symm hne]
    · intro x hx
      by_contra hx'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
      rw [Finsupp.mem_support_iff] at hx
      apply hx
      simp [Finsupp.single_apply, Ne.symm hx'.1, Ne.symm hx'.2]
  have hd' : ∀ P : HPlace Om F,
      P.1.valuation ((algebraMap Om F d)⁻¹ - algebraMap Om F d⁻¹) < 1 := by
    intro P; rw [map_inv₀, sub_self, map_zero]; exact zero_lt_one
  have hτz1 : τ z1 ≠ 0 := by simpa using hz1
  have hτz2 : τ z2 ≠ 0 := by simpa using hz2
  have hc0 : cv (cP P0) ≠ 0 := hcv0.2
  have hval1 := valuation_mul_sub_mul_lt_one₆ eta (valuation_mul_sub_mul_lt_one₆ eta (valuation_mul_sub_mul_lt_one₆ eta hcve.1 (hd' eta))
    hv1) (valuation_inv_sub_inv_lt_one₃ eta hτz1 (valuation_aut_sub_lt_one_of_push_eq (act τ) τ hσOm eta hσeta hv1))
  have hval2 := valuation_mul_sub_mul_lt_one₆ (cP P0) (valuation_mul_sub_mul_lt_one₆ (cP P0)
    (valuation_mul_sub_mul_lt_one₆ (cP P0) hcv0.1 (hd' (cP P0))) hv2)
    (valuation_inv_sub_inv_lt_one₃ (cP P0) hτz2 (valuation_aut_sub_lt_one_of_push_eq (act τ) τ hσOm (cP P0) hσP0 hv2))
  have ea1 := value_unique_of_valuation_sub_lt_one eta hva1 hval1
  have ea2 := value_unique_of_valuation_sub_lt_one (cP P0) hva2 hval2
  rw [hevv', map_div₀ τ]
  have hγ : O.valuation (z2 / z1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero hz2 hz1)
  have e : τ z2 / τ z1 * (cv eta * (cv (cP P0))⁻¹) - z2 / z1 = z2 / z1 * (a1 - a2) * a2⁻¹ := by
    rw [ea1, ea2]; field_simp
  rw [e, map_mul, map_mul, map_inv₀, ha2v, inv_one, mul_one]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 hγ) hsub
end FrobeniusTraceConstantExtension
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.DegreeHom
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem systemDivisors_of_seriesPoles (hLm : RiemannRochSpaceSeriesPoles) (hQ : GdQ) : Gd := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' d Y t u Δ hDl hdeg
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F' := M'.ff.1
  obtain ⟨g, hsec, hbpf⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F' hF
  have hQi := hQ l f r' k ρ R Ω κ P b S' F' M' τ' X'
  have hLm' := fun m x E hE => hLm l f r' k ρ R Ω κ P b S' F' M' τ' X' m x E hE
  have hD0deg := deg_centreDivisor X' hdeg1
  let c : Fin (r + 1) → ℤ := fun j => if h : (Y j).Nonempty then HDiv.deg (Δ j h.some) else 0
  have hc : ∀ j, ∀ z ∈ Y j, HDiv.deg (Δ j z) = c j := fun j z hz => by
    have h : (Y j).Nonempty := ⟨z, hz⟩
    simp only [c, dif_pos h]; exact hdeg j z hz _ h.some_mem
  let C : ℤ := ∑ j, |c j|
  have hcC : ∀ j, |c j| ≤ C := fun j =>
    Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hr : (1 : ℤ) ≤ r' + 1 := by omega
  refine ⟨(g + C).toNat, (g + C).toNat + g, (2 * g + C + (g + C).toNat * (r' + 1)).toNat, ?_, ?_⟩
  · intro j z hz
    have hdD : (g : ℤ) ≤ HDiv.deg (Δ j z + (g + C).toNat • D0 X') := by
      rw [divisor_deg_add₄, divisor_deg_nsmul₂, hD0deg, hc j z hz]
      have h1 : (g : ℤ) + C ≤ ((g + C).toNat : ℕ) := Int.self_le_toNat _
      have h2 := neg_abs_le (c j)
      have h3 := hcC j
      nlinarith
    obtain ⟨s, E, hE, hE0⟩ := hsec _ hdD
    rw [← add_assoc] at hE0
    exact ⟨s, hE.1, ((hDl j z hz s E hE).1 _).2 hE0⟩
  intro j z hz p s o h hs0 hsg hor hh0 hspan
  set n : ℕ := (g + C).toNat with hn
  set m : ℕ := (2 * g + C + (g + C).toNat * (r' + 1)).toNat with hm
  obtain ⟨Es, hEs⟩ := hdiv s hs0
  have hEs' : IsPrincipalDivisorOf s Es := ⟨hs0, hEs⟩
  have hDls := hDl j z hz s Es hEs'
  have hW : 0 ≤ Es + Δ j z + n • D0 X' := (hDls.1 n).1 hsg
  have hWo : ∀ j', (Es + Δ j z) (X'.Q j' 0) = o j' := fun j' => hDls.2 j' (o j') (hor j')
  set Zz : HDiv Ω F' := Es + Δ j z - ∑ j', o j' • Finsupp.single (X'.Q j' 0) (1 : ℤ) with hZz
  have hZQ : ∀ j', Zz (X'.Q j' 0) = 0 := fun j' => by
    rw [hZz, Finsupp.sub_apply, hWo j', sum_smul_single_centre_apply_centre X' hQi]; ring
  have hZoff : ∀ V, (∀ j', X'.Q j' 0 ≠ V) → Zz V = Es V + Δ j z V := fun V hV => by
    rw [hZz, Finsupp.sub_apply, sum_smul_single_centre_apply_of_ne X' _ hV, Finsupp.add_apply]; ring
  have hon : ∀ j', -(n : ℤ) ≤ o j' := fun j' => by
    have := Finsupp.le_def.1 hW (X'.Q j' 0)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_centre X' hQi, nsmul_eq_mul,
      mul_one] at this
    have e := hWo j'; rw [Finsupp.add_apply] at e; omega
  have hZnn : 0 ≤ Zz := by
    rw [Finsupp.le_def]; intro V
    by_cases hV : ∃ j', X'.Q j' 0 = V
    · obtain ⟨j', rfl⟩ := hV; rw [hZQ]; simp
    · push Not at hV
      have := Finsupp.le_def.1 hW V
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_of_ne_centre X' hV, smul_zero,
        add_zero] at this
      rw [hZoff V hV]; simpa using this
  have hdegZ : HDiv.deg Zz ≤ C + n * (r' + 1) := by
    have hp : HDiv.deg Es = 0 := PadicSections.K.deg_principal_eq_zero Ω F' hF Es ⟨s, hs0, hEs⟩
    rw [hZz, divisor_deg_sub₄, divisor_deg_add₄, hp, hc j z hz, divisor_deg_finset_sum₃]
    simp only [divisor_deg_zsmul₃, divisor_deg_single₃, hdeg1, Nat.cast_one, mul_one]
    have hs : -((n : ℤ) * (r' + 1)) ≤ ∑ j', o j' := by
      have := Finset.sum_le_sum (s := Finset.univ) fun j' _ => hon j'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, nsmul_eq_mul] at this; push_cast at this; linarith
    have := le_abs_self (c j); have := hcC j; linarith
  have hEv : ∀ (A : HDiv Ω F') (V : HPlace Ω F'), (∀ j', X'.Q j' 0 ≠ V) → (A + m • D0 X' - Zz) V = A V - Es V - Δ j z V := by
    intro A V hV
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_of_ne_centre X' hV, smul_zero, hZoff V hV]; ring
  have hEq : ∀ (A : HDiv Ω F') (j' : Fin (r' + 1)), (A + m • D0 X' - Zz) (X'.Q j' 0) = A (X'.Q j' 0) + m := by
    intro A j'
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_centre X' hQi, hZQ, nsmul_eq_mul, mul_one, sub_zero]
  have hA : ∀ x Ex, IsPrincipalDivisorOf x Ex → x ∈ Submodule.span Ω (Set.range h) → 0 ≤ Ex + m • D0 X' - Zz := by
    intro x Ex hEx hx
    obtain ⟨hLmx, hall⟩ := (hspan x).1 hx
    have h1 := (hLm' m x Ex hEx).1 hLmx
    rw [Finsupp.le_def]; intro V
    by_cases hV : ∃ j', X'.Q j' 0 = V
    · obtain ⟨j', rfl⟩ := hV
      have := Finsupp.le_def.1 h1 (X'.Q j' 0)
      rw [hEq]
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_centre X' hQi, nsmul_eq_mul,
        mul_one] at this ⊢
      exact this
    · push Not at hV
      have hdD' : 2 * (g : ℤ) ≤ HDiv.deg (Δ j z + (n + g) • D0 X') := by
        rw [divisor_deg_add₄, divisor_deg_nsmul₂, hD0deg, hc j z hz]
        have h1 : (g : ℤ) + C ≤ (n : ℕ) := Int.self_le_toNat _
        have h2 := neg_abs_le (c j)
        have h3 := hcC j
        push_cast; nlinarith
      obtain ⟨s', E', hE', hE'0, hE'V⟩ := hbpf _ hdD' V
      rw [← add_assoc] at hE'0
      obtain ⟨q, hq⟩ := hall s' (((hDl j z hz s' E' hE').1 _).2 hE'0)
      have hdq : IsDivOf Ω F' (x * s' / s) (Ex + E' + -Es) := by
        rw [div_eq_mul_inv]; exact isDivOf_mul_add₁₀ (isDivOf_mul_add₁₀ hEx.2 hE'.2) (isDivOf_inv_neg₇ hEs)
      have hne : x * s' / s ≠ 0 := div_ne_zero (mul_ne_zero hEx.1 hE'.1) hs0
      have a2 := Finsupp.le_def.1 ((hLm' q _ _ ⟨hne, hdq⟩).1 hq) V
      have a3 := hE'V
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        centreDivisor_apply_of_ne_centre X' hV, smul_zero, add_zero] at a2 a3
      rw [hEv Ex V hV]; simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith
  have hLD : 2 * (g : ℤ) ≤ HDiv.deg (m • D0 X' - Zz) := by
    rw [divisor_deg_sub₄, divisor_deg_nsmul₂, hD0deg]
    have h1 : (2 * g + C + n * (r' + 1) : ℤ) ≤ (m : ℕ) := Int.self_le_toNat _
    have h2 : (m : ℤ) ≤ m * (r' + 1) := by nlinarith
    linarith
  have hB : ∀ V : HPlace Ω F', ∃ (x : F') (Ex : HDiv Ω F'), IsPrincipalDivisorOf x Ex ∧ x ∈ Submodule.span Ω (Set.range h) ∧ (Ex + m • D0 X' - Zz) V = 0 := by
    intro V
    obtain ⟨x, Ex, hEx, hEx0, hExV⟩ := hbpf _ hLD V
    have hL : 0 ≤ Ex + m • D0 X' := by
      have := add_nonneg hEx0 hZnn
      rwa [show Ex + (m • D0 X' - Zz) + Zz = Ex + m • D0 X' by abel] at this
    refine ⟨x, Ex, hEx, (hspan x).2 ⟨(hLm' m x Ex hEx).2 hL, fun s' hs' => ?_⟩, by rw [← add_sub_assoc] at hExV; exact hExV⟩
    by_cases hs'0 : s' = 0
    · subst hs'0; exact ⟨0, by simpa using zero_mem_poleBoundedSpace X' 0⟩
    · obtain ⟨E', hE'⟩ := hdiv s' hs'0
      have hsgE := ((hDl j z hz s' E' ⟨hs'0, hE'⟩).1 _).1 hs'
      refine ⟨(∑ j', |(Ex + E' + -Es) (X'.Q j' 0)|).toNat, (hLm' _ _ (Ex + E' + -Es)
        ⟨div_ne_zero (mul_ne_zero hEx.1 hs'0) hs0, by rw [div_eq_mul_inv]; exact isDivOf_mul_add₁₀ (isDivOf_mul_add₁₀ hEx.2 hE') (isDivOf_inv_neg₇ hEs)⟩).2 ?_⟩
      rw [Finsupp.le_def]; intro V'
      by_cases hV' : ∃ j', X'.Q j' 0 = V'
      · obtain ⟨j', rfl⟩ := hV'
        have e1 : |(Ex + E' + -Es) (X'.Q j' 0)| ≤ ∑ j'', |(Ex + E' + -Es) (X'.Q j'' 0)| :=
          Finset.single_le_sum (f := fun j'' => |(Ex + E' + -Es) (X'.Q j'' 0)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j')
        have e2 := Int.self_le_toNat (∑ j'', |(Ex + E' + -Es) (X'.Q j'' 0)|)
        have e3 := neg_abs_le ((Ex + E' + -Es) (X'.Q j' 0))
        rw [Finsupp.add_apply, Finsupp.smul_apply, centreDivisor_apply_centre X' hQi, nsmul_eq_mul, mul_one]
        simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith
      · push Not at hV'
        have a1 := Finsupp.le_def.1 hEx0 V'
        have a2 := Finsupp.le_def.1 hsgE V'
        rw [← add_sub_assoc, hEv Ex V' hV'] at a1
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
          centreDivisor_apply_of_ne_centre X' hV', smul_zero, add_zero] at a1 a2 ⊢
        linarith
  choose E hE using fun i => hdiv (h i) (hh0 i)
  have hlow : ∀ i V, (Zz - m • D0 X') V ≤ E i V := by
    intro i V
    have := Finsupp.le_def.1 (hA (h i) (E i) ⟨hh0 i, hE i⟩ (Submodule.subset_span ⟨i, rfl⟩)) V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.add_apply] at this ⊢; linarith
  refine ⟨E, Es, Zz - m • D0 X', fun i => ⟨hh0 i, hE i⟩, fun V => ⟨?_, ?_⟩, hEs', ?_⟩
  · by_contra hne
    have hgt : ∀ i, (Zz - m • D0 X') V + 1 ≤ E i V := fun i => by
      have := hlow i V
      have h2 : E i V ≠ (Zz - m • D0 X') V := fun e => hne ⟨i, e⟩
      omega
    obtain ⟨x, Ex, hEx, hxs, hxV⟩ := hB V
    obtain ⟨t0, ht0⟩ := hu V
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hxs
    have hExV : Ex V = (Zz - m • D0 X') V := by
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at hxV ⊢; linarith
    have hle : V.1.valuation x ≤ V.1.valuation t0 ^ ((Zz - m • D0 X') V + 1) := by
      rw [← hcf]
      apply Valuation.map_sum_le; intro i _
      rw [Algebra.smul_def, map_mul]
      have hc1 : V.1.valuation (algebraMap Ω F' (cf i)) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
      have h3 : V.1.valuation (h i) ≤ V.1.valuation t0 ^ ((Zz - m • D0 X') V + 1) := by
        rw [(hE i) V t0 ht0, valuation_zpow_le_zpow_iff_of_isUnif₂ ht0]; exact hgt i
      exact (mul_le_of_le_one_left' hc1).trans h3
    rw [hEx.2 V t0 ht0, hExV, valuation_zpow_le_zpow_iff_of_isUnif₂ ht0] at hle
    omega
  · rintro _ ⟨i, rfl⟩; exact hlow i V
  · rw [hZz]
    simp only [D0, add_smul, Finset.sum_add_distrib, Finset.smul_sum, natCast_zsmul]
    abel
end PadicSections.G.LocalCurveModels.Q

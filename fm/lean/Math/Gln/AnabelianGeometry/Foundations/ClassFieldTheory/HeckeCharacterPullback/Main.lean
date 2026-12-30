import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.DivisorNormIdeles
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.NormCongruence
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Approximation
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusDifferenceZeros.Divisors

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeCharacterPullback_of (hB : BId) : HeckeCharacterPullback := by
  have hN := divisorOfNormFormula_holds
  have hC := cong_holds
  have hA := placesResidueApproximation_holds
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi K1 hfd hsep ka1 _ _ _ _ hK1 pi1 hpi1 M M1 hM1 ch hch
  obtain ⟨bel, r, hbel, hr, hnm⟩ := hN ka K hK K1 hfd hsep ka1 hK1
  have hdiv1 : ∀ f : K1, f ≠ 0 → ∃ D, B.IsDivOf ka1 K1 f D := fun f hf =>
    OpenSubgroupUniqueness.exists_principal_divisor hK1 hf
  set ND := divisorNormHom bel r with hND
  have hnm' : ∀ b : K1, b ≠ 0 → ∀ D1, B.IsDivOf ka1 K1 b D1 →
      B.IsDivOf ka K (Algebra.norm K b) (ND D1) := by
    intro b hb D1 hD1; rw [hND, divisorNormHom_apply]; exact hnm b hb D1 hD1
  have hbelEq : ∀ (w : B.HPlace ka1 K1) (v : B.HPlace ka K), PlaceLiesOver₄ w v → bel w = v := fun w v h => Subtype.ext ((hbel w).symm.trans h)
  have hoverEq : ∀ (w : B.HPlace ka1 K1) (v v' : B.HPlace ka K), PlaceLiesOver₄ w v → PlaceLiesOver₄ w v' → v = v' :=
    fun w v v' h h' => Subtype.ext (h.symm.trans h')
  let h : B.HDiv ka1 K1 → (PadicAlgCl l)ˣ := fun D => ch (piE pi (ND D))
  have hmul : ∀ D D', h (D + D') = h D * h D' := by
    intro D D'; simp only [h, map_add, uniformizerIdele_add, map_mul]
  have hfin : ∃ n : ℕ, 0 < n ∧ ∀ D, h D ^ n = 1 := by
    obtain ⟨n, hn, hn'⟩ := hch.1; exact ⟨n, hn, fun D => hn' _⟩
  have hnorm0 : ∀ b : K1, b ≠ 0 → Algebra.norm K b ≠ 0 := fun b hb =>
    (Algebra.norm_ne_zero_iff).2 hb
  have htriv : ∀ (a : K1) (D : B.HDiv ka1 K1), a ≠ 0 → B.IsDivOf ka1 K1 a D →
      (∀ v ∈ M1, v.1.valuation (a - 1) < 1) → h D = 1 := by
    intro a D ha hD haM
    have e := char_mul_char_uniformizer_eq_one M ch hch pi hpi 1 (fun v => by simp) (Algebra.norm K a)
      (hnorm0 a ha) (ND D) (hnm' a ha D hD) ?_
    · simpa [h] using e
    · intro v hv
      have := hC ka K hK K1 hfd hsep ka1 hK1 a v
        (fun w hw => haM w ((hM1 w).2 ⟨v, hv, hw⟩))
      simpa [one_div] using valuation_inv_sub_one_lt_one₂ this
  obtain ⟨ch1, hH1, hval1, huniq⟩ := hB ka1 K1 hK1 l pi1 hpi1 M1 h hmul hfin htriv
  refine ⟨ch1, hH1, ?_, ?_, ?_⟩
  ·
    intro w hw v hv
    have hb := hbelEq w v hv
    refine ⟨r w, by rw [← hb]; exact hr w, ?_⟩
    have h1 : ∀ u ∈ M1, (Finsupp.single w (1 : ℤ)) u = 0 := by
      intro u hu
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; exact hw hu
    simp only
    rw [hval1 _ h1]
    simp only [h, hND, divisorNormHom_single, hb, uniformizerIdele_single_natCast, map_pow]
  ·
    intro n hn
    have hone : ∀ (c : Ide ka1 K1 →* (PadicAlgCl l)ˣ), IsHecke M1 c →
        (∀ D : B.HDiv ka1 K1, (∀ v ∈ M1, D v = 0) → c (piE pi1 D) = 1) → c = 1 := by
      intro c hc hcv
      obtain ⟨c0, -, -, hu0⟩ := hB ka1 K1 hK1 l pi1 hpi1 M1 (fun _ => 1) (fun _ _ => by simp)
        ⟨1, one_pos, fun _ => one_pow _⟩ (fun _ _ _ _ _ => rfl)
      have e1 := hu0 c hc hcv
      have e2 := hu0 1 ⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => by simp, fun _ _ _ => by simp⟩
        (fun _ _ => by simp)
      rw [e1, e2]
    have hpow : ch1 ^ n = 1 := by
      apply hone
      · refine ⟨?_, ?_, ?_⟩
        · obtain ⟨m, hm, hm'⟩ := hH1.1
          exact ⟨m, hm, fun x => by rw [MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, hm', one_pow]⟩
        · intro x hx; rw [MonoidHom.pow_apply, hH1.2.1 x hx, one_pow]
        · intro x hx hx'; rw [MonoidHom.pow_apply, hH1.2.2 x hx hx', one_pow]
      · intro D hD
        rw [MonoidHom.pow_apply, hval1 D hD]
        exact hn _
    intro x
    have := congrArg (fun c : Ide ka1 K1 →* (PadicAlgCl l)ˣ => c x) hpow
    simpa [MonoidHom.pow_apply] using this
  ·
    intro w hw v hv a ha1 jumpPattern_of_ne x hx hxa y hy hya
    obtain ⟨v', hv'M, hv'⟩ := (hM1 w).1 hw
    have hvM : v ∈ M := by rw [hoverEq w v v' hv hv']; exact hv'M
    have ha0 : a ≠ 0 := by intro h0; rw [h0, map_zero] at ha1; exact zero_ne_one ha1
    obtain ⟨b, hbA⟩ := hA ka1 K1 hK1 M1 (fun u => if u = w then a else 1)
    have hbw : w.1.valuation (b - a) < 1 := by simpa using hbA w hw
    have hbo : ∀ u ∈ M1, u ≠ w → u.1.valuation (b - 1) < 1 := by
      intro u hu huw; simpa [huw] using hbA u hu
    have hba : w.1.valuation (b / a - 1) < 1 := by
      have e : b / a - 1 = (b - a) / a := by field_simp
      rw [e, map_div₀, ha1, div_one]; exact hbw
    have hb0 : b ≠ 0 := by
      intro h0; have := ne_zero_of_valuation_sub_one_lt_one hba; rw [h0, zero_div] at this; exact this rfl
    have hab : w.1.valuation (a / b - 1) < 1 := by
      have := valuation_inv_sub_one_lt_one₂ hba; rwa [inv_div] at this
    obtain ⟨D1, hD1⟩ := hdiv1 b hb0
    have hxw : ∀ u, u ≠ w → ((x : B.HPlace ka1 K1 → K1ˣ) u : K1) = 1 := by
      intro u hu; rw [hx.1 u hu, Units.val_one]
    have hyv : ∀ u, u ≠ v → ((y : B.HPlace ka K → Kˣ) u : K) = 1 := by
      intro u hu; rw [hy.1 u hu, Units.val_one]
    have eA := char_mul_char_uniformizer_eq_one M1 ch1 hH1 pi1 hpi1 x
      (fun u => by
        by_cases hu : u = w
        · subst hu; exact hx.2
        · rw [hxw u hu, map_one])
      b hb0 D1 hD1 (fun u hu => by
        by_cases huw : u = w
        · subst huw; rw [hxa]; exact hab
        · rw [hxw u huw, one_div]; exact valuation_inv_sub_one_lt_one₂ (hbo u hu huw))
    have hD1M : ∀ u ∈ M1, D1 u = 0 := by
      intro u hu
      apply divisor_apply_eq_zero_of_valuation_eq_one₂ pi1 hpi1 hD1
      by_cases huw : u = w
      · subst huw
        have := valuation_eq_one_of_sub_one_lt hba
        rw [map_div₀, ha1, div_one] at this; exact this
      · exact valuation_eq_one_of_sub_one_lt (hbo u hu huw)
    rw [hval1 D1 hD1M] at eA
    have hNab : Algebra.norm K a / Algebra.norm K b = Algebra.norm K (a / b) := by
      rw [div_eq_iff (hnorm0 b hb0), ← map_mul, div_mul_cancel₀ a hb0]
    have eB := char_mul_char_uniformizer_eq_one M ch hch pi hpi y
      (fun u => by
        by_cases hu : u = v
        · subst hu; exact hy.2
        · rw [hyv u hu, map_one])
      (Algebra.norm K b) (hnorm0 b hb0) (ND D1) (hnm' b hb0 D1 hD1) (fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [hya, hNab]
          apply hC ka K hK K1 hfd hsep ka1 hK1 (a / b) u
          intro w' hw'
          by_cases hww : w' = w
          · subst hww; exact hab
          · have hw'M : w' ∈ M1 := (hM1 w').2 ⟨u, hvM, hw'⟩
            exact valuation_div_sub_one_lt_one₃ (jumpPattern_of_ne w' hw' hww) (hbo w' hw'M hww)
        · rw [hyv u huv, one_div]
          apply valuation_inv_sub_one_lt_one₂
          apply hC ka K hK K1 hfd hsep ka1 hK1 b u
          intro w' hw'
          have hw'M : w' ∈ M1 := (hM1 w').2 ⟨u, hu, hw'⟩
          have hww : w' ≠ w := by
            rintro rfl; exact huv (hoverEq w' u v hw' hv)
          exact hbo w' hw'M hww)
    have : ch1 x * h D1 = ch y * h D1 := by rw [eA]; exact eB.symm
    exact mul_right_cancel this

end FunctionFieldLFunctionRoots
end G
end PadicSections

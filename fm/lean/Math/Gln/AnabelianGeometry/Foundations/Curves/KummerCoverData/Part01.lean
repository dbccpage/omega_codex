import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.GenusBoundBelow
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem kummerCoverData_lemma1 {K E : Type} [Field K] [Field E] [Algebra K E] (D : HDiv K E)
    (h01 : ∀ W, D W = 0 ∨ D W = 1) (hd : ∀ W : HPlace K E, W.deg = 1) :
    D.deg = (D.support.card : ℤ) := by
  unfold HDiv.deg Finsupp.sum
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  have : D W ≠ 0 := Finsupp.mem_support_iff.1 hW
  rcases h01 W with h | h
  · exact absurd h this
  · simp [h, hd W]

theorem PeCovY_holds : KummerRootDivisor₂ := by
  intro k F _ _ _ _ hF l j m h A B hP hh hnk
  obtain ⟨hA01, hB01, hAB, -, hBd, hmP, -⟩ := hP
  generalize l ^ j = n at hnk ⊢
  intro C
  have hn0 : n ≠ 0 := by intro h0; apply hnk; rw [h0, Nat.cast_zero]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  obtain ⟨-, huF, -, -, hInfF, hdegF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, huE, hdivE, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k C.E C.ff
  have hres : ∀ W : HPlace k C.E, ∃ V : HPlace k F, FunctionFieldPlaceLiesOver W V := by
    intro W
    obtain ⟨V, hV⟩ := exists_place_under₂ (k := k) hn0 h C.y C.pow C.gen W
    refine ⟨V, ?_⟩
    ext a
    rw [ValuationSubring.mem_comap]
    exact hV a
  have hcop : ∀ V, (A V = 1 ∨ B V = 1) → IsCoprime ((A - B) V) (n : ℤ) := by
    intro V hr
    rw [Finsupp.sub_apply]
    rcases hr with h1 | h1
    · have hb : B V = 0 := by rcases hAB V with h' | h' <;> [omega; exact h']
      rw [h1, hb, sub_zero]; exact isCoprime_one_left
    · have ha : A V = 0 := by rcases hAB V with h' | h' <;> [exact h'; omega]
      rw [h1, ha, zero_sub]; exact isCoprime_one_left.neg_left
  have hy0 : C.y ≠ 0 := by
    intro hy
    have : Nonempty (HPlace k F) := @Infinite.nonempty _ hInfF
    obtain ⟨V⟩ := this
    obtain ⟨t, ht⟩ := huF V
    have h1 := hh V t ht
    have hp := C.pow
    rw [hy, zero_pow hn0] at hp
    have hh0 : h = 0 := (algebraMap F C.E).injective (by rw [← hp, map_zero])
    rw [hh0, map_zero] at h1
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h1.symm
  obtain ⟨Dy, hDy⟩ := hdivE C.y hy0
  have hval : ∀ (W : HPlace k C.E) (V : HPlace k F), FunctionFieldPlaceLiesOver W V → Dy W = A V - B V := by
    intro W V hO
    obtain ⟨s, hs⟩ := huE W
    obtain ⟨t, ht⟩ := huF V
    have hσ0 : W.1.valuation s ≠ 0 := Voc_unif_ne_zero W hs
    have hyD := hDy W s hs
    have hhV := hh V t ht
    rw [Finsupp.sub_apply] at hhV
    have key : W.1.valuation C.y = W.1.valuation s ^ (A V - B V) := by
      by_cases hr : A V = 1 ∨ B V = 1
      · obtain ⟨W0, -, hu, hi⟩ :=
          kummerTotallyRamifiedExists_of kummerCoverDegree_holds k F hF n h (A - B) V hnk hn1 hh (hcop V hr) C
        have hW : W = W0 := hu W hO
        subst hW
        have hrt := hi t s ht hs
        have hvh : W.1.valuation (algebraMap F C.E h) =
            W.1.valuation s ^ ((n : ℤ) * (A V - B V)) := by
          rw [valuation_algebraMap_eq_zpow_of_liesOver₂ hO ht hhV, hrt, zpow_mul, zpow_natCast]
        have h1 : (W.1.valuation C.y * (W.1.valuation s ^ (A V - B V))⁻¹) ^ n = 1 := by
          rw [mul_pow, inv_pow, ← map_pow, C.pow, hvh, ← zpow_natCast (_ ^ (A V - B V)),
            ← zpow_mul, mul_comm ((A V - B V)) (n : ℤ),
            mul_inv_cancel₀ (zpow_ne_zero _ hσ0)]
        exact (mul_inv_eq_one₀ (zpow_ne_zero _ hσ0)).1 (eq_one_of_pow_eq_one_valueGroup₃ hn0 h1)
      · replace hr := not_or.1 hr
        have ha : A V = 0 := by rcases hA01 V with h' | h' <;> [exact h'; exact absurd h' hr.1]
        have hb : B V = 0 := by rcases hB01 V with h' | h' <;> [exact h'; exact absurd h' hr.2]
        rw [ha, hb, sub_zero, zpow_zero] at hhV ⊢
        have hvh := valuation_algebraMap_eq_one_of_liesOver (placeLiesOver_of_placeLiesOver hO) hhV
        apply eq_one_of_pow_eq_one_valueGroup₃ hn0
        rw [← map_pow, C.pow, hvh]
    rw [hyD] at key
    have e1 := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ W hs (Dy W) (A V - B V)).1 key.le
    have e2 := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ W hs (A V - B V) (Dy W)).1 key.ge
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z : HDiv k C.E, ∀ W, Z W = max (Dy W) 0 :=
    ⟨Finsupp.mapRange (fun x : ℤ => max x 0) (by simp) Dy, fun W => Finsupp.mapRange_apply ..⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : HDiv k C.E, ∀ W, B₀ W = max (-Dy W) 0 :=
    ⟨Finsupp.mapRange (fun x : ℤ => max (-x) 0) (by simp) Dy, fun W => Finsupp.mapRange_apply ..⟩
  have hBW : ∀ (W : HPlace k C.E) (V : HPlace k F), FunctionFieldPlaceLiesOver W V →
      (B₀ W = 0 ∨ B₀ W = 1) ∧ (B₀ W = 1 ↔ B V = 1) := by
    intro W V hO
    rw [hB₀, hval W V hO]
    rcases hA01 V with ha | ha <;> rcases hB01 V with hb | hb <;> rcases hAB V with hc | hc <;>
      exact ⟨by omega, ⟨fun _ => by omega, fun _ => by omega⟩⟩
  have hram : ∀ V, B V = 1 → ∃ W0 : HPlace k C.E, FunctionFieldPlaceLiesOver W0 V ∧
      ∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = W0 := by
    intro V hb
    obtain ⟨W0, hO, hu, -⟩ :=
      kummerTotallyRamifiedExists_of kummerCoverDegree_holds k F hF n h (A - B) V hnk hn1 hh (hcop V (Or.inr hb)) C
    exact ⟨W0, hO, hu⟩
  have h01 : ∀ W, B₀ W = 0 ∨ B₀ W = 1 := fun W =>
    (hBW W _ (Classical.choose_spec (hres W))).1
  have hcard : B₀.support.card = B.support.card := by
    refine Finset.card_bij (fun W _ => Classical.choose (hres W)) ?_ ?_ ?_
    · intro W hW
      have hne := Finsupp.mem_support_iff.1 hW
      have hp := hBW W _ (Classical.choose_spec (hres W))
      rw [Finsupp.mem_support_iff, hp.2.1 (by rcases hp.1 with h' | h' <;> [exact absurd h' hne; exact h'])]
      exact one_ne_zero
    · intro W1 hW1 W2 hW2 he
      have hne := Finsupp.mem_support_iff.1 hW1
      have hp := hBW W1 _ (Classical.choose_spec (hres W1))
      have hb : B (Classical.choose (hres W1)) = 1 :=
        hp.2.1 (by rcases hp.1 with h' | h' <;> [exact absurd h' hne; exact h'])
      obtain ⟨W0, -, hu⟩ := hram _ hb
      have h2 : FunctionFieldPlaceLiesOver W2 (Classical.choose (hres W1)) := he ▸ Classical.choose_spec (hres W2)
      rw [hu W1 (Classical.choose_spec (hres W1)), hu W2 h2]
    · intro V hV
      have hb : B V = 1 := by
        have := Finsupp.mem_support_iff.1 hV
        rcases hB01 V with h' | h' <;> [exact absurd h' this; exact h']
      obtain ⟨W0, hO, -⟩ := hram V hb
      have hV' : Classical.choose (hres W0) = V := place_eq_of_liesOver₂ (Classical.choose_spec (hres W0)) hO
      refine ⟨W0, ?_, hV'⟩
      rw [Finsupp.mem_support_iff, (hBW W0 V hO).2.2 hb]
      exact one_ne_zero
  have hdeg : B₀.deg = m := by
    rw [kummerCoverData_lemma1 B₀ h01 hdegE, hcard, ← kummerCoverData_lemma1 B hB01 hdegF, hBd]
  refine ⟨Z, B₀, ?_, ?_, ?_, h01, ?_, hdeg⟩
  · have e : Z - B₀ = Dy := Finsupp.ext fun W => by
      rw [Finsupp.sub_apply, hZ, hB₀]; omega
    rw [e]; exact hDy
  · exact Finsupp.le_def.2 fun W => by rw [hZ]; simp
  · intro W; rw [hZ, hB₀]; omega
  · rintro rfl
    have : (0 : HDiv k C.E).deg = 0 := by simp [HDiv.deg]
    rw [this] at hdeg
    exact hmP.ne_zero (by exact_mod_cast hdeg.symm)

end G
end PadicSections

end

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorSumModulo

noncomputable section

namespace PadicSections
namespace G

open B

theorem divisorCongruenceUnit_holds : DivisorCongruenceUnit := by
  intro l a k F k' F' _ _ _ _ _ _ hl β R hne htot hmul hinv hE hE' hU hU' hS hS' hX hsupp
  classical
  have hnd1 : ¬ (l : ℤ) ∣ ((1 : ℕ) : ℤ) := by
    intro h
    exact hl.not_dvd_one (Int.natCast_dvd_natCast.1 h)
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    refine ⟨1, hnd1, ?_⟩
    intro f f' D D' _ _ _ P
    simp
  set n : ℤ := ((l ^ a : ℕ) : ℤ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast pow_pos hl.pos a
  have hA : ∀ f f' (D : HDiv k F) (D' : HDiv k' F') P, R f f' → IsDivOf k F f D →
      IsDivOf k' F' f' D' → (n ∣ D P ↔ n ∣ D' (β P)) :=
    fun f f' D D' P hR hD hD' => hsupp a le_rfl f f' D D' P hR hD hD'
  by_cases hP : IsEmpty (HPlace k F)
  · exact ⟨1, hnd1, fun _ _ _ _ _ _ _ P => (hP.false P).elim⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.1 hP
  have hx0 : ∀ (v : ℕ) f f' (D : HDiv k F) (D' : HDiv k' F'), R f f' → IsDivOf k F f D →
      IsDivOf k' F' f' D' → (∀ P, P ≠ x0 → n ∣ D' (β P) - v * D P) →
        n ∣ D' (β x0) - v * D x0 := by
    intro v f f' D D' hR hD hD' hgen
    have h := dvd_sum_sub_of_dvd_ne (D' - divisorEquivOfPlaceEquiv β (v • D)) (β x0) n (by
      intro Q hQ
      obtain ⟨P', rfl⟩ := β.surjective Q
      have hP' : P' ≠ x0 := fun e => hQ (by rw [e])
      simp only [divisorEquivOfPlaceEquiv, Finsupp.sub_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        Equiv.symm_apply_apply, Finsupp.smul_apply, nsmul_eq_mul]
      exact hgen P' hP')
    have hsum : (D' - divisorEquivOfPlaceEquiv β (v • D)).sum (fun _ m => m) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
      simp only [divisorEquivOfPlaceEquiv]
      rw [sum_domCongr_values, hS' f' D' (hne _ _ hR).2 hD',
        hS (f ^ v) (v • D) (pow_ne_zero _ (hne _ _ hR).1) (CutNOPushA_pow hD v), sub_zero]
    rw [hsum] at h
    simp only [divisorEquivOfPlaceEquiv, Finsupp.sub_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply, Finsupp.smul_apply, nsmul_eq_mul, zero_sub] at h
    exact (dvd_neg).1 h
  choose g Dg Eg hg0 hgD hgE using (fun x => hX x x0)
  choose g' hg' using (fun x => htot (g x) (hg0 x))
  choose Dg' hgD' using (fun x => hE' (g' x) (hne _ _ (hg' x)).2)
  have hF1 : ∀ x P, P ≠ x → P ≠ x0 → n ∣ Dg' x (β P) := by
    intro x P h1 h2
    apply (hA _ _ _ _ P (hg' x) (hgD x) (hgD' x)).1
    rw [hgE x]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm h1),
      if_neg (Ne.symm h2), Finsupp.smul_apply, smul_eq_mul, sub_zero, zero_add]
    exact dvd_mul_right _ _
  have hF2 : ∀ x, x ≠ x0 → n ∣ Dg' x (β x0) + Dg' x (β x) := by
    intro x hx
    have h := dvd_sum_sub_of_dvd_ne (Dg' x - Finsupp.single (β x) (Dg' x (β x))) (β x0) n (by
      intro Q hQ
      obtain ⟨P, rfl⟩ := β.surjective Q
      by_cases hPx : P = x
      · subst hPx; simp
      · have hne' : β x ≠ β P := fun e => hPx (β.injective e).symm
        have hne0 : P ≠ x0 := fun e => hQ (by rw [e])
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hne', sub_zero]
        exact hF1 x P hPx hne0)
    have hsum : (Dg' x - Finsupp.single (β x) (Dg' x (β x))).sum (fun _ m => m) =
        - Dg' x (β x) := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        hS' _ _ (hne _ _ (hg' x)).2 (hgD' x), zero_sub]
    have hne1 : β x ≠ β x0 := fun e => hx (β.injective e)
    rw [hsum] at h
    simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hne1, sub_zero] at h
    have e : Dg' x (β x0) + Dg' x (β x) = -(-Dg' x (β x) - Dg' x (β x0)) := by ring
    rw [e]
    exact (dvd_neg).2 h
  have hF3 : ∀ x y, x ≠ x0 → y ≠ x0 → n ∣ Dg' x (β x) - Dg' y (β y) := by
    intro x y hx hy
    have hR := hmul _ _ _ _ (hg' x) (hinv _ _ (hg' y))
    have hD := CutNOPushA_mul (hgD x) (CutNOPushA_inv (hgD y))
    have hD' := CutNOPushA_mul (hgD' x) (CutNOPushA_inv (hgD' y))
    have h := (hA _ _ _ _ x0 hR hD hD').1 (by
      rw [Finsupp.add_apply, Finsupp.neg_apply, hgE x, hgE y]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg hx,
        if_neg hy, if_pos rfl, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨Eg x x0 - Eg y x0, by ring⟩)
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at h
    have e : Dg' x (β x) - Dg' y (β y) = (Dg' x (β x0) + Dg' x (β x)) -
        (Dg' y (β x0) + Dg' y (β y)) - (Dg' x (β x0) + -Dg' y (β x0)) := by ring
    rw [e]
    exact dvd_sub (dvd_sub (hF2 x hx) (hF2 y hy)) h
  have hM : ∀ f f' (D : HDiv k F) (D' : HDiv k' F') P, R f f' → IsDivOf k F f D →
      IsDivOf k' F' f' D' → P ≠ x0 → n ∣ D' (β P) - Dg' P (β P) * D P := by
    intro f f' D D' P hR hD hD' hP
    have hRz := hmul _ _ _ _ hR (relation_zpow_of_mul_inv R hne hmul hinv _ _ (hg' P) (-D P))
    have hDz := CutNOPushA_mul hD (isDivOf_zpow₂ (hgD P) (-D P))
    have hDz' := CutNOPushA_mul hD' (isDivOf_zpow₂ (hgD' P) (-D P))
    have h := (hA _ _ _ _ P hRz hDz hDz').1 (by
      rw [Finsupp.add_apply, Finsupp.smul_apply, hgE P]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl,
        if_neg (Ne.symm hP), Finsupp.smul_apply, smul_eq_mul]
      refine ⟨-D P * Eg P P, ?_⟩
      simp only [if_true]
      ring)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have e : D' (β P) - Dg' P (β P) * D P = D' (β P) + -D P * Dg' P (β P) := by ring
    rw [e]
    exact h
  by_cases h1 : ∃ x1, x1 ≠ x0
  · obtain ⟨x1, hx1⟩ := h1
    have hln : (l : ℤ) ∣ n := by rw [hn]; exact_mod_cast dvd_pow_self l ha.ne'
    have hl1 : ¬ (l : ℤ) ∣ Dg' x1 (β x1) := by
      intro hd
      have h2 := (hsupp 1 ha (g x1) (g' x1) (Dg x1) (Dg' x1) x1 (hg' x1) (hgD x1) (hgD' x1)).2
        (by simpa using hd)
      rw [hgE x1] at h2
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl,
        if_neg (Ne.symm hx1), Finsupp.smul_apply, smul_eq_mul, sub_zero, pow_one] at h2
      have h3 : (l : ℤ) ∣ n * Eg x1 x1 := Dvd.dvd.mul_right hln _
      have h4 := (Int.dvd_add_left h3).1 h2
      exact hnd1 (by simpa using h4)
    set u : ℕ := (Dg' x1 (β x1) % n).toNat with hu
    have hu' : (u : ℤ) = Dg' x1 (β x1) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')
    have hcu : n ∣ Dg' x1 (β x1) - u := by
      rw [hu', Int.emod_def]
      exact ⟨Dg' x1 (β x1) / n, by ring⟩
    have hgen : ∀ f f' (D : HDiv k F) (D' : HDiv k' F'), R f f' → IsDivOf k F f D →
        IsDivOf k' F' f' D' → ∀ P, P ≠ x0 → n ∣ D' (β P) - u * D P := by
      intro f f' D D' hR hD hD' P hP
      have e : D' (β P) - u * D P = (D' (β P) - Dg' P (β P) * D P) +
          (Dg' P (β P) - Dg' x1 (β x1)) * D P + (Dg' x1 (β x1) - u) * D P := by ring
      rw [e]
      exact dvd_add (dvd_add (hM f f' D D' P hR hD hD' hP)
        (dvd_mul_of_dvd_left (hF3 P x1 hP hx1) _)) (dvd_mul_of_dvd_left hcu _)
    refine ⟨u, ?_, ?_⟩
    · intro hd
      apply hl1
      have := dvd_add (hln.trans hcu) hd
      simpa using this
    · intro f f' D D' hR hD hD' P
      by_cases hP : P = x0
      · rw [hP]; exact hx0 u f f' D D' hR hD hD' (hgen f f' D D' hR hD hD')
      · exact hgen f f' D D' hR hD hD' P hP
  · push Not at h1
    refine ⟨1, hnd1, ?_⟩
    intro f f' D D' hR hD hD' P
    rw [h1 P]
    exact hx0 1 f f' D D' hR hD hD' (fun P hP => absurd (h1 P) hP)

end G
end PadicSections

end

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.LocalHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part01

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type*} [NontriviallyNormedField CC]

theorem derivation_eq_zero_on_subfield_closure (L : Subfield CC) (E : CC → CC)
    (hadd : ∀ a ∈ L, ∀ b ∈ L, E (a + b) = E a + E b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, E (a * b) = a * E b + b * E a)
    (T : Set CC) (hTL : T ⊆ L) (hT : ∀ t ∈ T, E t = 0) : ∀ a ∈ Subfield.closure T, E a = 0 := by
  have hcl : Subfield.closure T ≤ L := Subfield.closure_le.2 hTL
  have h0 : E 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    linear_combination -this
  have h1 : E 1 = 0 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one, one_mul] at this
    linear_combination -this
  intro a ha
  induction ha using Subfield.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact h1
  | add x y hx hy ihx ihy => rw [hadd x (hcl hx) y (hcl hy), ihx, ihy, add_zero]
  | neg x hx ihx =>
    have e := hadd x (hcl hx) (-x) (hcl (neg_mem hx))
    rw [add_neg_cancel, h0, ihx, zero_add] at e
    exact e.symm
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, h0]
    · have e := hmul x (hcl hx) x⁻¹ (hcl (inv_mem hx))
      rw [mul_inv_cancel₀ hx0, h1, ihx, mul_zero, add_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hx0
  | mul x y hx hy ihx ihy =>
    rw [hmul x (hcl hx) y (hcl hy), ihx, ihy, mul_zero, mul_zero, add_zero]

theorem logDerivationsBoundedCommuting_thm : logDerivationsBoundedCommuting := by
  intro p _ CC _ _ _ _ _ S D hD
  have hde := gaussFieldSetting_de_ne_zero S
  refine ⟨?_, ?_, hde, isClosed_FF S⟩
  · intro j a ha
    have h := logDerivationNormBoundAt_holds S D hD a ha j
    rw [norm_mul, norm_pow]
    have hpos : 0 < ‖S.de‖ ^ 3 := pow_pos (norm_pos_iff.2 hde) 3
    calc ‖S.de‖ ^ 3 * ‖D j a‖ ≤ ‖S.de‖ ^ 3 * (‖S.de‖⁻¹ ^ 3 * ‖a‖) := by gcongr
      _ = ‖a‖ := by rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · intro j l
    set E : CC → CC := fun a => D j (D l a) - D l (D j a) with hE
    have hFFD : ∀ i, ∀ a ∈ S.FF, D i a ∈ S.FF := fun i => (hD i).1
    have hDominant_add : ∀ i, ∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a + b) = D i a + D i b :=
      fun i => (hD i).2.1
    have hDmul : ∀ i, ∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a * b) = a * D i b + b * D i a :=
      fun i => (hD i).2.2.1
    have hDC : ∀ i, ∀ a ∈ S.C', D i a = 0 := fun i => (hD i).2.2.2.1
    have hDy : ∀ i m, D i (S.y m) = if i = m then S.y m else 0 := fun i => (hD i).2.2.2.2.1
    have hEadd : ∀ a ∈ S.FF, ∀ b ∈ S.FF, E (a + b) = E a + E b := by
      intro a ha b hb
      simp only [hE]
      rw [hDominant_add l a ha b hb, hDominant_add j _ (hFFD l a ha) _ (hFFD l b hb), hDominant_add j a ha b hb,
        hDominant_add l _ (hFFD j a ha) _ (hFFD j b hb)]
      ring
    have hEmul : ∀ a ∈ S.FF, ∀ b ∈ S.FF, E (a * b) = a * E b + b * E a := by
      intro a ha b hb
      simp only [hE]
      rw [hDmul l a ha b hb, hDmul j a ha b hb,
        hDominant_add j _ (mul_mem ha (hFFD l b hb)) _ (mul_mem hb (hFFD l a ha)),
        hDominant_add l _ (mul_mem ha (hFFD j b hb)) _ (mul_mem hb (hFFD j a ha)),
        hDmul j a ha _ (hFFD l b hb), hDmul j b hb _ (hFFD l a ha),
        hDmul l a ha _ (hFFD j b hb), hDmul l b hb _ (hFFD j a ha)]
      ring
    have hE0 : E 0 = 0 := by
      simp only [hE]
      rw [logDerivation_zero S hD l, logDerivation_zero S hD j, logDerivation_zero S hD l, sub_self]
    have hEsub : ∀ a ∈ S.FF, ∀ b ∈ S.FF, E a - E b = E (a - b) := by
      intro a ha b hb
      have := hEadd (a - b) (sub_mem ha hb) b hb
      rw [sub_add_cancel] at this
      rw [this]
      ring
    have hT : ((S.C' : Set CC) ∪ Set.range S.y) ⊆ S.FF := by
      rintro t (ht | ⟨m, rfl⟩)
      · exact constants_mem_FF S t ht
      · exact gaussVariable_mem_FF S m
    have hEC : ∀ t ∈ (S.C' : Set CC) ∪ Set.range S.y, E t = 0 := by
      rintro t (ht | ⟨m, rfl⟩)
      · simp only [hE]
        rw [hDC l t ht, hDC j t ht, logDerivation_zero S hD j, logDerivation_zero S hD l, sub_self]
      · simp only [hE]
        rw [hDy l m, hDy j m]
        by_cases h1 : l = m <;> by_cases h2 : j = m
        · rw [if_pos h1, if_pos h2, hDy j m, hDy l m, if_pos h1, if_pos h2, sub_self]
        · rw [if_pos h1, if_neg h2, hDy j m, if_neg h2, logDerivation_zero S hD l, sub_self]
        · rw [if_neg h1, if_pos h2, logDerivation_zero S hD j, hDy l m, if_neg h1, sub_self]
        · rw [if_neg h1, if_neg h2, logDerivation_zero S hD j, logDerivation_zero S hD l, sub_self]
    have hECy : ∀ a ∈ gaussRationalFunctionField S, E a = 0 := derivation_eq_zero_on_subfield_closure S.FF E hEadd hEmul _ hT hEC
    have hF0F : ∀ a ∈ S.FF0, a ∈ S.FF := fun a ha => coe_FF0_subset_FF S ha
    have hElip : ∀ a ∈ S.FF0, ∀ b ∈ S.FF0, ‖E a - E b‖ ≤ ‖a - b‖ := by
      intro a ha b hb
      have hab : a - b ∈ S.FF0 := sub_mem ha hb
      rw [hEsub a (hF0F a ha) b (hF0F b hb)]
      simp only [hE]
      obtain ⟨h1, h1m⟩ := norm_logDerivation_le_and_mem_FF0 S hD l hab
      obtain ⟨h2, -⟩ := norm_logDerivation_le_and_mem_FF0 S hD j h1m
      obtain ⟨h3, h3m⟩ := norm_logDerivation_le_and_mem_FF0 S hD j hab
      obtain ⟨h4, -⟩ := norm_logDerivation_le_and_mem_FF0 S hD l h3m
      exact (ultrametric_norm_sub_le_max₃ _ _).trans (max_le (h2.trans h1) (h4.trans h3))
    have hEvanishBase : ∀ a ∈ S.FF0, E a = 0 := by
      intro a ha
      have ha' : a ∈ closure (gaussRationalFunctionField S : Set CC) := by
        rw [← SetLike.mem_coe, S.FF0_eq] at ha
        exact ha
      by_contra hne
      have hpos : 0 < ‖E a‖ := norm_pos_iff.2 hne
      obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha' _ hpos
      have hb0 := gaussRationalFunctionField_subset_FF0 S hb
      have h1 := hElip a ha b hb0
      rw [hECy b hb, sub_zero] at h1
      rw [dist_eq_norm] at hab
      exact absurd (h1.trans_lt hab) (lt_irrefl _)
    have hx := generator_x_mem_FF S
    have hE1 : E 1 = 0 := hEC 1 (Or.inl (one_mem _))
    have hpow : ∀ n : ℕ, E (S.x ^ n) = (n : CC) * S.x ^ (n - 1) * E S.x := by
      intro n
      induction n with
      | zero => simp [hE1]
      | succ n ih =>
        rw [pow_succ, hEmul _ (pow_mem hx n) _ hx, ih]
        rcases n with _ | k
        · simp
        · rw [show k + 1 - 1 = k from rfl, show k + 1 + 1 - 1 = k + 1 from rfl]
          push_cast
          ring
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → CC), (∀ n ∈ s, f n ∈ S.FF) →
        E (∑ n ∈ s, f n) = ∑ n ∈ s, E (f n) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [hE0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          hEadd _ (hf a (Finset.mem_insert_self a s)) _
            (sum_mem fun n hn => hf n (Finset.mem_insert_of_mem hn)),
          ih (fun n hn => hf n (Finset.mem_insert_of_mem hn))]
    have hEx : E S.x = 0 := by
      have h0 := S.F_root
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at h0
      have e1 := congrArg E h0
      rw [hE0, hsum _ _ (fun n _ => mul_mem (hF0F _ (S.F_coeff n).1) (pow_mem hx n))] at e1
      have e2 : ∀ n, E (S.F.coeff n * S.x ^ n) = S.F.coeff n * ((n : CC) * S.x ^ (n - 1)) * E S.x := by
        intro n
        rw [hEmul _ (hF0F _ (S.F_coeff n).1) _ (pow_mem hx n), hpow n,
          hEvanishBase _ (S.F_coeff n).1, mul_zero, add_zero]
        ring
      simp only [e2] at e1
      rw [← Finset.sum_mul] at e1
      have hd : S.de = ∑ n ∈ S.F.support, S.F.coeff n * (n : CC) * S.x ^ (n - 1) := by
        unfold gaussFieldSetting.de
        rw [Polynomial.derivative_eval, Polynomial.sum_def]
      have e3 : S.de * E S.x = 0 := by
        rw [hd, e1.symm.trans ?_]
        · simp only [mul_assoc]
      exact (mul_eq_zero.1 e3).resolve_left hde
    intro a ha
    have hT2 : ((S.FF0 : Set CC) ∪ {S.x}) ⊆ S.FF := by
      rintro t (ht | ht)
      · exact hF0F t ht
      · rw [Set.mem_singleton_iff.1 ht]; exact hx
    have hkill := derivation_eq_zero_on_subfield_closure S.FF E hEadd hEmul _ hT2 (by
      rintro t (ht | ht)
      · exact hEvanishBase t ht
      · rw [Set.mem_singleton_iff.1 ht]; exact hEx)
    have ha' : a ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) := by rw [← S.FF_eq]; exact ha
    exact sub_eq_zero.1 (hkill a ha')

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end

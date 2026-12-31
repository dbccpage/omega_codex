import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.LocalHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFieldAbelConverse

theorem et_der_sub_tw {CC CC' : Type} [Field CC] [Field CC'] (φ : CC →+* CC') (L : Subfield CC)
    (E : CC → CC')
    (hadd : ∀ a ∈ L, ∀ b ∈ L, E (a + b) = E a + E b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, E (a * b) = φ a * E b + φ b * E a)
    (T : Set CC) (hTL : T ⊆ L) (hT : ∀ t ∈ T, E t = 0) : ∀ a ∈ Subfield.closure T, E a = 0 := by
  have hcl : Subfield.closure T ≤ L := Subfield.closure_le.2 hTL
  have h0 : E 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    linear_combination -this
  have h1 : E 1 = 0 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one, map_one, one_mul] at this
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
      exact (mul_eq_zero.1 e.symm).resolve_left ((map_ne_zero φ).2 hx0)
  | mul x y hx hy ihx ihy =>
    rw [hmul x (hcl hx) y (hcl hy), ihx, ihy, mul_zero, mul_zero, add_zero]

variable {p : ℕ} [Fact p.Prime]
  {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]
  {CC' : Type} [NontriviallyNormedField CC'] [IsUltrametricDist CC'] [CompleteSpace CC']
  [CharZero CC'] [IsAlgClosed CC']

theorem et_chain (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hφn : ∀ a, ‖φ a‖ = ‖a‖) (hC : ∀ c ∈ S.C', φ c ∈ S'.C') (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF)
    {D : Fin S.g → CC → CC} {D' : Fin S'.g → CC' → CC'} (hD : isLogDerivations S D)
    (hD' : isLogDerivations S' D') (l : Fin S'.g) :
    ∀ a ∈ S.FF, D' l (φ a) = ∑ j, φ (D j a) * (D' l (φ (S.y j)) / φ (S.y j)) := by
  set c : Fin S.g → CC' := fun j => D' l (φ (S.y j)) / φ (S.y j) with hc
  set E : CC → CC' := fun a => D' l (φ a) - ∑ j, φ (D j a) * c j with hE
  suffices h : ∀ a ∈ S.FF, E a = 0 by
    intro a ha
    exact sub_eq_zero.1 (h a ha)
  have hFFD : ∀ i, ∀ a ∈ S.FF, D i a ∈ S.FF := fun i => (hD i).1
  have hDominant_add : ∀ i, ∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a + b) = D i a + D i b := fun i => (hD i).2.1
  have hDmul : ∀ i, ∀ a ∈ S.FF, ∀ b ∈ S.FF, D i (a * b) = a * D i b + b * D i a :=
    fun i => (hD i).2.2.1
  have hEadd : ∀ a ∈ S.FF, ∀ b ∈ S.FF, E (a + b) = E a + E b := by
    intro a ha b hb
    simp only [hE]
    rw [map_add, (hD' l).2.1 _ (hF a ha) _ (hF b hb)]
    have : ∀ j, φ (D j (a + b)) * c j = φ (D j a) * c j + φ (D j b) * c j := by
      intro j; rw [hDominant_add j a ha b hb, map_add, add_mul]
    simp only [this, Finset.sum_add_distrib]
    ring
  have hEmul : ∀ a ∈ S.FF, ∀ b ∈ S.FF, E (a * b) = φ a * E b + φ b * E a := by
    intro a ha b hb
    simp only [hE]
    rw [map_mul, (hD' l).2.2.1 _ (hF a ha) _ (hF b hb)]
    have : ∀ j, φ (D j (a * b)) * c j = φ a * (φ (D j b) * c j) + φ b * (φ (D j a) * c j) := by
      intro j; rw [hDmul j a ha b hb, map_add, map_mul, map_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hDy : ∀ i m, D i (S.y m) = if i = m then S.y m else 0 := fun i => (hD i).2.2.2.2.1
  have hT : ((S.C' : Set CC) ∪ Set.range S.y) ⊆ S.FF := by
    rintro t (ht | ⟨m, rfl⟩)
    · exact constants_mem_FF S t ht
    · exact gaussVariable_mem_FF S m
  have hEC : ∀ t ∈ (S.C' : Set CC) ∪ Set.range S.y, E t = 0 := by
    rintro t (ht | ⟨m, rfl⟩)
    · have hDC : ∀ i, D i t = 0 := fun i => (hD i).2.2.2.1 t ht
      simp only [hE]
      rw [(hD' l).2.2.2.1 _ (hC t ht)]
      simp only [hDC, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    · have hy0 : φ (S.y m) ≠ 0 := (map_ne_zero φ).2 (gaussVariable_ne_zero S m)
      simp only [hE, hDy]
      rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg hj, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ m) h), if_pos rfl, hc]
      have hcm : φ (S.y m) * (D' l (φ (S.y m)) / φ (S.y m)) = D' l (φ (S.y m)) := by
        field_simp
      rw [hcm, sub_self]
  have hECy : ∀ a ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y), E a = 0 :=
    et_der_sub_tw φ S.FF E hEadd hEmul _ hT hEC
  obtain ⟨hb1, -, hde1, -⟩ := logDerivationsBoundedCommuting_thm p CC S D hD
  obtain ⟨hb2, -, hde2, -⟩ := logDerivationsBoundedCommuting_thm p CC' S' D' hD'
  set M : ℝ := ‖S'.de‖⁻¹ ^ 3 + ∑ j, ‖S.de‖⁻¹ ^ 3 * ‖c j‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hEb : ∀ a ∈ S.FF, ‖E a‖ ≤ M * ‖a‖ := by
    intro a ha
    simp only [hE]
    have h1 : ‖D' l (φ a)‖ ≤ ‖S'.de‖⁻¹ ^ 3 * ‖a‖ := by
      rw [← hφn a]; exact norm_derivation_le_inv_pow_three_mul hde2 hb2 l (hF a ha)
    have h2 : ‖∑ j, φ (D j a) * c j‖ ≤ ∑ j, ‖S.de‖⁻¹ ^ 3 * ‖c j‖ * ‖a‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, hφn]
      have := norm_derivation_le_inv_pow_three_mul hde1 hb1 j ha
      calc ‖D j a‖ * ‖c j‖ ≤ ‖S.de‖⁻¹ ^ 3 * ‖a‖ * ‖c j‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = ‖S.de‖⁻¹ ^ 3 * ‖c j‖ * ‖a‖ := by ring
    calc ‖D' l (φ a) - ∑ j, φ (D j a) * c j‖ ≤ ‖D' l (φ a)‖ + ‖∑ j, φ (D j a) * c j‖ :=
          norm_sub_le _ _
      _ ≤ ‖S'.de‖⁻¹ ^ 3 * ‖a‖ + ∑ j, ‖S.de‖⁻¹ ^ 3 * ‖c j‖ * ‖a‖ := add_le_add h1 h2
      _ = M * ‖a‖ := by rw [hM, add_mul, Finset.sum_mul]
  have hF0F : ∀ a ∈ S.FF0, a ∈ S.FF := fun a ha => coe_FF0_subset_FF S ha
  have hEvanishBase : ∀ a ∈ S.FF0, E a = 0 := by
    intro a ha
    have ha' : a ∈ closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) : Set CC) := by
      rw [← S.FF0_eq]; exact ha
    by_contra hne
    have hpos : 0 < ‖E a‖ / (M + 1) := div_pos (norm_pos_iff.2 hne) (by positivity)
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha' _ hpos
    have hbF : b ∈ S.FF := (Subfield.closure_le.2 hT) hb
    have haF : a ∈ S.FF := hF0F a ha
    have e1 : E a = E (a - b) := by
      have := hEadd (a - b) (sub_mem haF hbF) b hbF
      rw [sub_add_cancel, hECy b hb, add_zero] at this
      exact this
    have hab' : ‖a - b‖ < ‖E a‖ / (M + 1) := by rwa [dist_eq_norm] at hab
    have h1 := hEb (a - b) (sub_mem haF hbF)
    rw [← e1] at h1
    have hd0 : 0 ≤ ‖a - b‖ := norm_nonneg _
    have h2 : (M + 1) * ‖a - b‖ < (M + 1) * (‖E a‖ / (M + 1)) :=
      mul_lt_mul_of_pos_left hab' (by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (M + 1) ≠ 0)] at h2
    nlinarith
  have hx : S.x ∈ S.FF := generator_x_mem_FF S
  have hE0 : E 0 = 0 := by
    have := hEadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    linear_combination -this
  have hE1 : E 1 = 0 := hEC 1 (Or.inl (one_mem _))
  have hpow : ∀ n : ℕ, E (S.x ^ n) = (n : CC') * φ S.x ^ (n - 1) * E S.x := by
    intro n
    induction n with
    | zero => simp [hE1]
    | succ n ih =>
      rw [pow_succ, hEmul _ (pow_mem hx n) _ hx, ih, map_pow]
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
    have e2 : ∀ n, E (S.F.coeff n * S.x ^ n) =
        φ (S.F.coeff n) * ((n : CC') * φ S.x ^ (n - 1)) * E S.x := by
      intro n
      rw [hEmul _ (hF0F _ (S.F_coeff n).1) _ (pow_mem hx n), hpow n,
        hEvanishBase _ (S.F_coeff n).1, mul_zero, add_zero]
      ring
    simp only [e2] at e1
    rw [← Finset.sum_mul] at e1
    have hd : φ S.de = ∑ n ∈ S.F.support, φ (S.F.coeff n) * (n : CC') * φ S.x ^ (n - 1) := by
      unfold gaussFieldSetting.de
      rw [Polynomial.derivative_eval, Polynomial.sum_def, map_sum]
      simp only [map_mul, map_natCast, map_pow]
    have e3 : φ S.de * E S.x = 0 := by
      rw [hd]
      simpa only [mul_assoc] using e1
    exact (mul_eq_zero.1 e3).resolve_left ((map_ne_zero φ).2 (gaussFieldSetting_de_ne_zero S))
  intro a ha
  have hT2 : ((S.FF0 : Set CC) ∪ {S.x}) ⊆ S.FF := by
    rintro t (ht | ht)
    · exact hF0F t ht
    · rw [Set.mem_singleton_iff.1 ht]; exact hx
  have hkill := et_der_sub_tw φ S.FF E hEadd hEmul _ hT2 (by
    rintro t (ht | ht)
    · exact hEvanishBase t ht
    · rw [Set.mem_singleton_iff.1 ht]; exact hEx)
  have ha' : a ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) := by rw [← S.FF_eq]; exact ha
  exact hkill a ha'

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.ClosedForm

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.L0 Polynomial
noncomputable section

section Poly
variable {CC : Type} [Field CC]

theorem aeval_mem_subfield_of_le₂ (K F0 : Subfield CC) (hF : F0 ≤ K) {a : CC} (ha : a ∈ K) (q : Polynomial F0) :
    aeval a q ∈ K := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add]; exact K.add_mem hq hr
  | monomial n c =>
    rw [aeval_monomial]; exact K.mul_mem (hF c.2) (K.pow_mem ha n)

theorem leibniz_pow_succ_of_mem_subfield (K : Subfield CC) (E : CC → CC)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, E (a * b) = a * E b + b * E a)
    {a : CC} (ha : a ∈ K) (n : ℕ) : E (a ^ (n + 1)) = (n + 1) * a ^ n * E a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hmul _ (K.pow_mem ha _) _ ha, ih]; push_cast; ring

theorem leibniz_aeval_eq_derivative_mul (K F0 : Subfield CC) (hF : F0 ≤ K) (E : CC → CC)
    (hadd : ∀ a ∈ K, ∀ b ∈ K, E (a + b) = E a + E b)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, E (a * b) = a * E b + b * E a) (h0 : ∀ c ∈ F0, E c = 0)
    {a : CC} (ha : a ∈ K) (q : Polynomial F0) :
    E (aeval a q) = aeval a (derivative q) * E a := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, hadd _ (aeval_mem_subfield_of_le₂ K F0 hF ha q) _ (aeval_mem_subfield_of_le₂ K F0 hF ha r), hq, hr,
      derivative_add, map_add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial]
    have hc : E (algebraMap F0 CC c) = 0 := h0 _ c.2
    rw [hmul (algebraMap F0 CC c) (hF c.2) _ (K.pow_mem ha n), hc, mul_zero, add_zero]
    cases n with
    | zero =>
      have h1 : E 1 = 0 := h0 1 F0.one_mem
      simp [h1]
    | succ n =>
      rw [leibniz_pow_succ_of_mem_subfield K E hmul ha n]
      simp only [map_mul, map_natCast, Nat.add_sub_cancel]; push_cast; ring

end Poly

section Main
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem logDerivations_agree_on_rationalFunctionField {L L' : Subfield G.CC} {x0 x0' : G.CC} {F F' : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x0' F') {D D' : Fin g → G.CC → G.CC}
    (hD : isLogDerivations (G.ext hL) D) (hD' : isLogDerivations (G.ext hL') D') (k : Fin g) :
    ∀ a ∈ gaussRationalFunctionField (G.ext hL), D k a = D' k a := by
  have hC : ∀ b ∈ gaussRationalFunctionField (G.ext hL), b ∈ L ∧ b ∈ L' := fun b hb =>
    ⟨mem_FF_of_mem_gaussRationalFunctionField (G.ext hL) hD b hb, mem_FF_of_mem_gaussRationalFunctionField (G.ext hL') hD' b hb⟩
  intro a ha
  unfold gaussRationalFunctionField at ha
  induction ha using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ((hD k).2.2.2.1 x hx).trans ((hD' k).2.2.2.1 x hx).symm
    · exact ((hD k).2.2.2.2.1 j).trans ((hD' k).2.2.2.2.1 j).symm
  | one => rw [logDerivation_apply_one hD k, logDerivation_apply_one hD' k]
  | add x y hx hy ihx ihy =>
    rw [(hD k).2.1 x (hC x hx).1 y (hC y hy).1, (hD' k).2.1 x (hC x hx).2 y (hC y hy).2, ihx, ihy]
  | neg x hx ih =>
    have e1 := isLogDerivations_sub hD k (G.ext hL).FF.zero_mem (hC x hx).1
    have e2 := isLogDerivations_sub hD' k (G.ext hL').FF.zero_mem (hC x hx).2
    rw [zero_sub] at e1 e2
    rw [e1, e2, isLogDerivations_zero hD k, isLogDerivations_zero hD' k, ih]
  | inv x hx ih =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, isLogDerivations_zero hD k, isLogDerivations_zero hD' k]
    · rw [isLogDerivations_inv hD k (hC x hx).1 h0, isLogDerivations_inv hD' k (hC x hx).2 h0, ih]
  | mul x y hx hy ihx ihy =>
    rw [(hD k).2.2.1 x (hC x hx).1 y (hC y hy).1, (hD' k).2.2.1 x (hC x hx).2 y (hC y hy).2, ihx, ihy]

theorem agree_FF0 {L L' : Subfield G.CC} {x0 x0' : G.CC} {F F' : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x0' F') {D D' : Fin g → G.CC → G.CC}
    (hD : isLogDerivations (G.ext hL) D) (hD' : isLogDerivations (G.ext hL') D') (k : Fin g) :
    ∀ a ∈ G.FF, D k a = D' k a := by
  intro a ha
  have hcl : a ∈ closure (gaussRationalFunctionField (G.ext hL) : Set G.CC) := by
    have h : a ∈ (G.FF : Set G.CC) := ha
    rw [G.FF_eq] at h; exact h
  refine eq_of_forall_dist_le fun e he => ?_
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 hcl (e / 2) (half_pos he)
  have hb0 : b ∈ G.FF := mem_FF0_of_mem_gaussRationalFunctionField (G.ext hL) b hb
  have hab0 : a - b ∈ G.FF := G.FF.sub_mem ha hb0
  have h1 := (norm_logDerivation_le_and_mem_FF0 (G.ext hL) hD k hab0).1
  have h2 := (norm_logDerivation_le_and_mem_FF0 (G.ext hL') hD' k hab0).1
  have hL0 := coe_FF0_subset_FF (G.ext hL)
  have hL0' := coe_FF0_subset_FF (G.ext hL')
  rw [isLogDerivations_sub hD k (hL0 ha) (hL0 hb0), logDerivations_agree_on_rationalFunctionField G hL hL' hD hD' k b hb] at h1
  rw [isLogDerivations_sub hD' k (hL0' ha) (hL0' hb0)] at h2
  rw [dist_eq_norm] at hab ⊢
  have e3 : D k a - D' k a = (D k a - D' k b) - (D' k a - D' k b) := by ring
  rw [e3]
  calc ‖(D k a - D' k b) - (D' k a - D' k b)‖ ≤ ‖D k a - D' k b‖ + ‖D' k a - D' k b‖ :=
        norm_sub_le _ _
    _ ≤ e := by linarith

theorem derivationUniqueness_holds : DerivationAgreementNormBound p := by
  intro g G L L' x0 x0' F F' hL hL' D D' hD hD'
  refine ⟨fun k a ha ha' => ?_, fun k a ha =>
    ⟨(norm_logDerivation_le_and_mem_FF0 (G.ext hL) hD k ha).2, (norm_logDerivation_le_and_mem_FF0 (G.ext hL) hD k ha).1⟩⟩
  have hint : IsIntegral (G.ext hL).FF0 a := by
    have hv' : a ∈ (IntermediateField.adjoin (G.ext hL).FF0 {(G.ext hL).x} : Set G.CC) := by
      rw [← coe_FF_eq_adjoin_x]; exact ha
    have := IntermediateField.adjoin.finiteDimensional (gaussFieldSetting_isIntegral_generator (G.ext hL))
    exact (IntermediateField.coe_isIntegral_iff
      (x := (⟨a, hv'⟩ : IntermediateField.adjoin (G.ext hL).FF0 {(G.ext hL).x}))).2
        (IsIntegral.of_finite _ _)
  set E : G.CC → G.CC := fun b => D k b - D' k b with hE
  have hLL : (G.ext hL).FF0 ≤ L ⊓ L' := fun c hc =>
    Subfield.mem_inf.2 ⟨coe_FF0_subset_FF (G.ext hL) hc, coe_FF0_subset_FF (G.ext hL') hc⟩
  have hadd : ∀ b ∈ L ⊓ L', ∀ c ∈ L ⊓ L', E (b + c) = E b + E c := fun b hb c hc => by
    have hb' := Subfield.mem_inf.1 hb
    have hc' := Subfield.mem_inf.1 hc
    simp only [hE]; rw [(hD k).2.1 b hb'.1 c hc'.1, (hD' k).2.1 b hb'.2 c hc'.2]; ring
  have hmul : ∀ b ∈ L ⊓ L', ∀ c ∈ L ⊓ L', E (b * c) = b * E c + c * E b := fun b hb c hc => by
    have hb' := Subfield.mem_inf.1 hb
    have hc' := Subfield.mem_inf.1 hc
    simp only [hE]; rw [(hD k).2.2.1 b hb'.1 c hc'.1, (hD' k).2.2.1 b hb'.2 c hc'.2]; ring
  have h0 : ∀ c ∈ (G.ext hL).FF0, E c = 0 := fun c hc =>
    sub_eq_zero.2 (agree_FF0 G hL hL' hD hD' k c hc)
  have he := leibniz_aeval_eq_derivative_mul (L ⊓ L') (G.ext hL).FF0 hLL E hadd hmul h0 (Subfield.mem_inf.2 ⟨ha, ha'⟩)
    (minpoly (G.ext hL).FF0 a)
  rw [minpoly.aeval] at he
  have hz : E 0 = 0 := by simp only [hE]; rw [isLogDerivations_zero hD k, isLogDerivations_zero hD' k, sub_zero]
  rw [hz] at he
  have hs := (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval (G.ext hL).FF0 a)
  have := (mul_eq_zero.1 he.symm).resolve_left hs
  exact sub_eq_zero.1 this

end Main
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant

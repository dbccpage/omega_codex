import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g n : ℕ}
  {s : X.Ω}

private theorem smul_D_eq_zero_of_regular (hZ : ZerosStep) {κ R A : Type} [Field κ] [IsAlgClosed κ]
    [CharP κ p] [Field R] [Algebra κ R] [CommRing A] (hR : IsCurve κ R) (hg : genus κ R = g)
    {P : ValuationSubring R} (hP : IsPlace κ P) (r : A →+* R) {a b t : A} (ht : r t ∈ P.nonunits)
    (hb : r b ∈ P) (e : r a = r (t ^ (2 * g - 1) * b))
    (h : r a • KaehlerDifferential.D κ R (r t) ∈ regular κ R) :
    r a • KaehlerDifferential.D κ R (r t) = 0 := by
  rw [e, map_mul, map_pow] at h ⊢
  rw [mul_smul, hZ p κ R g P hR hg hP _ ht _ hb h, smul_zero]

namespace ResidueDisc
variable (D : ResidueDisc Y v z)

private theorem mul_logDerivative_mem_ring (hn : n ≠ 0) (hring : s ^ n ∈ D.ring) (h₁ : s - 1 ∈ z.nonunits)
    {ε : X.Ω} (hε : IsAlgebraic X.k ε) (h : ε * logDerivative D.coord s ∈ v) :
    ε * logDerivative D.coord s ∈ D.ring := by
  have hsz : s ∈ z := by simpa using add_mem (show s - 1 ∈ z from z.nonunits_subset h₁) (one_mem z)
  have hu : s ^ n - 1 ∈ z.nonunits := by
    rw [← mul_geom_sum]
    exact mul_mem_nonunits h₁ (sum_mem fun i _ => pow_mem hsz i)
  have e : ε * logDerivative D.coord s = ε * (n : X.Ω)⁻¹ * logDerivative D.coord (s ^ n) := by
    rw [logDerivative_pow, mul_assoc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  rw [e] at h ⊢
  refine D.constant_mul_mem (hε.mul (mem_algebraicClosure_iff.1 (natCast_mem X.constants n)).inv) ?_ h
  rw [logDerivative, div_eq_mul_inv]
  exact mul_mem (D.derivation_mem hring) (D.inv_mem hring hu)

private theorem exists_sub_pow_mul_mem_nonunits (N : ℕ) {f : X.Ω} (hf : f ∈ D.ring)
    (h : ∀ i < N, ‖coeff i (expansion z D.coord f)‖ < 1) :
    ∃ r ∈ D.ring, f - D.coord ^ N * r ∈ v.nonunits := by
  induction N generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ N ih =>
    have ht := D.isParameter
    have hc := constant_mem_germs ht.isPlace (value z f)
    have hq := ht.div_mem_germs (sub_mem (D.mem_germs hf) hc).1 (sub_value_mem ht.isPlace (D.mem_germs hf).2)
    have hqY : (f - value z f) / D.coord ∈ Y ⊔ X.geometric :=
      div_mem (sub_mem (D.mem_cover hf) ((le_sup_right : X.geometric ≤ Y ⊔ X.geometric)
        (mem_geometric_of_isAlgebraic (mem_algebraicClosure_iff.1 (value z f).2))))
        (D.mem_cover D.coord_mem)
    have e := mul_div_cancel₀ (f - value z f) (ht.hasOrder.ne_zero ht.isPlace)
    generalize (f - value z f) / D.coord = q at hq hqY e
    have shift (i : ℕ) : coeff i (expansion z D.coord q) = coeff (i + 1) (expansion z D.coord f) := by
      have := congrArg (fun x => coeff (i + 1) (expansion z D.coord x)) e
      simpa [ht.expansion_mul ht.mem_germs hq, ht.expansion_sub (D.mem_germs hf) hc, ht.expansion_self,
        ht.expansion_constant] using this
    obtain ⟨r, hr, hqr⟩ := ih (f := q) (D.mem_iff.2 ⟨hqY, hq.2, fun i => shift i ▸ D.norm_coeff_le hf _⟩)
      fun i hi => shift i ▸ h _ (Nat.succ_lt_succ hi)
    refine ⟨r, hr, ?_⟩
    rw [show f - D.coord ^ (N + 1) * r = value z f + (q - D.coord ^ N * r) * D.coord by
      linear_combination -e]
    refine add_mem ((mem_nonunits_iff_norm_lt D.isPadic _).2 ?_)
      (mul_mem_nonunits hqr (D.mem_valuationSubring D.coord_mem))
    simpa [constantCoeff_expansion] using h 0 N.succ_pos

private theorem reducedForm_eq_reducedForm (hY : IsGoodAt X Y v g) {z' : ValuationSubring X.Ω}
    (D' : ResidueDisc Y v z') (a : integers X Y v) :
    D.reducedForm a = D'.reducedForm (a * D'.integralDerivation D.integralCoord) := by
  rw [reducedForm, ← D'.reducedForm_derivation hY (a := D'.integralDerivation D.integralCoord) rfl]
  exact (mul_smul _ _ _).symm

private theorem mem_nonunits_of_regular (hZ : ZerosStep) (hY : IsGoodAt X Y v g) {a : integers X Y v}
    (hreg : D.reducedForm a ∈ regular _ (SpecialFibre X Y v)) {r : X.Ω} (hr : r ∈ D.ring)
    (h : (a.1 : X.Ω) - D.coord ^ (2 * g - 1) * r ∈ v.nonunits) : (a.1 : X.Ω) ∈ v.nonunits := by
  have := charP_primeClosure Y D.isPadic
  have := isAlgClosed_primeClosure Y D.isPadic
  obtain ⟨b, rfl⟩ : ∃ b : integers X Y v, (b.1 : X.Ω) = r :=
    ⟨⟨⟨_, D.mem_cover hr⟩, D.mem_valuationSubring hr⟩, rfl⟩
  have e := residue_integers_eq (a := a) (b := D.integralCoord ^ (2 * g - 1) * b) h
  have hg : genus (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v) = g := hY.genusAt_eq
  rw [← D.reducedForm_eq_zero]
  unfold reducedForm at hreg ⊢
  exact smul_D_eq_zero_of_regular (p := p) hZ hY.isCurve hg D.isPlace _
    (D.residue_coord D.integralCoord rfl) (D.residue_mem b hr) e hreg

end ResidueDisc

variable (hY : IsGoodAt X Y v g) (hD : HasResidueDiscs Y v) (D : ResidueDisc Y v z)
  (hs : s ∈ X.universalCover) (hn : n ≠ 0) (hsn : s ^ n ∈ Y ⊔ X.geometric)
include hY hD hs hn hsn

theorem reducedForm_mem_regular {ε : X.Ω} (hε : IsAlgebraic X.k ε) (hεv : ε ∈ v.nonunits)
    {a : integers X Y v} (ha : (a.1 : X.Ω) = ε * logDerivative D.coord s) :
    D.reducedForm a ∈ regular _ (SpecialFibre X Y v) := by
  by_cases hs₀ : s = 0
  · rw [D.reducedForm_eq_zero.2 (by simp [ha, hs₀, logDerivative])]
    exact Submodule.zero_mem _
  refine mem_regular_of_forall_eq fun P hP => ?_
  obtain ⟨z', D', rfl⟩ := hD.surjective P hP
  refine ⟨_, ?_, _, D'.residue_mem D'.integralCoord D'.coord_mem, D.reducedForm_eq_reducedForm hY D' a⟩
  have hb : ((a * D'.integralDerivation D.integralCoord).1 : X.Ω) = ε * logDerivative D'.coord s := by
    change (a.1 : X.Ω) * derivation D'.coord D.coord = _
    rw [ha, logDerivative, logDerivative, derivation_chain D.isParameter.transcendental D'.coord s]
    ring
  generalize a * D'.integralDerivation D.integralCoord = b at hb
  obtain ⟨f, hf, hring, h₁⟩ := D'.normalize s hs hs₀ n hn hsn
  have hf₀ : f ≠ 0 := by
    rintro rfl
    simp [ValuationSubring.mem_nonunits_iff] at h₁
  have hsub : ε * logDerivative D'.coord (s * f) - b.1 ∈ v.nonunits := by
    rw [hb, logDerivative_mul _ hs₀ hf₀, mul_add, add_sub_cancel_left]
    exact mul_mem_nonunits hεv (D'.logDerivative_mem hf)
  have hv : ε * logDerivative D'.coord (s * f) ∈ v := by
    simpa using v.add_mem _ (b.1 : X.Ω) (v.nonunits_subset hsub) b.2
  have hmem := D'.mul_logDerivative_mem_ring hn hring h₁ hε hv
  rw [← residue_integers_eq (a := ⟨⟨_, D'.mem_cover hmem⟩, hv⟩) hsub]
  exact D'.residue_mem _ hmem

theorem logDerivative_mem_of_coeff (hZ : ZerosStep) (hring : s ^ n ∈ D.ring) (h₁ : s - 1 ∈ z.nonunits)
    (h : ∀ i < 2 * g - 1, ‖coeff i (expansion z D.coord (logDerivative D.coord s))‖ ≤ 1) :
    logDerivative D.coord s ∈ v := by
  have ht := D.isParameter
  by_contra hL
  obtain ⟨ε, hε⟩ := D.exists_valuation_eq (inv_mem (logDerivative_mem (D.mem_cover D.coord_mem) hn hsn))
  have hεa : IsAlgebraic X.k (ε : X.Ω) := mem_algebraicClosure_iff.1 ε.2
  have hεv : (ε : X.Ω) ∈ v.nonunits := by
    rw [v.mem_nonunits_iff, ← hε, ← v.mem_nonunits_iff]
    exact v.inv_mem_nonunits_iff.2 (.inr hL)
  have hunit : v.valuation (ε * logDerivative D.coord s) = 1 := by
    rw [Valuation.map_mul, ← hε, ← Valuation.map_mul,
      inv_mul_cancel₀ fun e => hL (by rw [e]; exact v.zero_mem), Valuation.map_one]
  have hv := v.mem_of_valuation_le_one _ hunit.le
  have hmem := D.mul_logDerivative_mem_ring hn hring h₁ hεa hv
  have hgerm : logDerivative D.coord s ∈ germs z := by
    have h₀ : (ε : X.Ω) ≠ 0 := fun e => by simp [e] at hunit
    rw [← inv_mul_cancel_left₀ h₀ (logDerivative D.coord s)]
    exact mul_mem (constant_mem_germs ht.isPlace ε⁻¹) (D.mem_germs hmem)
  obtain ⟨r, hr, hsub⟩ := D.exists_sub_pow_mul_mem_nonunits (2 * g - 1) hmem fun i hi => by
    rw [ht.expansion_mul (constant_mem_germs ht.isPlace ε) hgerm, ht.expansion_constant,
      PowerSeries.coeff_C_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h i hi)).trans_lt
      ((mem_nonunits_iff_norm_lt D.isPadic ε).1 hεv)
  obtain ⟨a, ha⟩ : ∃ a : integers X Y v, (a.1 : X.Ω) = ε * logDerivative D.coord s :=
    ⟨⟨⟨_, D.mem_cover hmem⟩, hv⟩, rfl⟩
  rw [← ha] at hsub hunit
  exact (v.mem_nonunits_iff.1 (D.mem_nonunits_of_regular hZ hY
    (reducedForm_mem_regular hY hD D hs hn hsn hεa hεv ha) hr hsub)).ne hunit

end MainClauses.AnabelianReciprocity.PadicSection.Forms

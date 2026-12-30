module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.LogDerivativeTame

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Polynomial

def valuationTraceSet {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (F : IntermediateField L' K) (O : ValuationSubring K) : Set K :=
  Set.range fun a : O.comap (algebraMap F K) => ((a : F) : K)

def TameIntegralPresentation : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∃ (h : F[X]) (ω ϖ w : K) (π : F) (e : ℕ), h.Monic ∧ (∀ i, ((h.coeff i : F) : K) ∈ O) ∧
      ω ∈ O ∧ aeval ω h = 0 ∧ aeval ω (derivative h) ≠ 0 ∧ (aeval ω (derivative h))⁻¹ ∈ O ∧
      (π : K) ∈ O ∧ π ≠ 0 ∧ ϖ ∈ O ∧ ¬ l ∣ e ∧ ϖ ^ e = π * w ∧ w⁻¹ ∈ O ∧
      w ∈ Subring.closure (valuationTraceSet F O ∪ {ω}) ∧
      ∀ u ∈ M, u ∈ O → u ∈ Subring.closure (valuationTraceSet F O ∪ {ω, ϖ})

def TameIntegralPresentationOf : Prop :=
  HenselianValuationSubringUnique → FiniteExtensionTraceDVR → FiniteExtensionTraceHenselian →
    TameIntegralPresentation

def TameUnitDerivationBoundOf : Prop := TameIntegralPresentation → TameUnitDerivationBound

section Helpers

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem inv_mul_derivation_mul' (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem inv_mul_derivation_pow' (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, inv_mul_derivation_mul' D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inv_notMem' (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem natCast_inv_mem_of_not_dvd' (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (hlO' : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have hl0 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at hlO'
    exact hlO' O.zero_mem
  by_contra hkO
  have hk0 : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at hkO
    exact hkO O.zero_mem
  have hvl := valuation_lt_one_of_inv_notMem' O hl0 hlO'
  have hvk := valuation_lt_one_of_inv_notMem' O hk0 hkO
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3

private theorem derivation_eval (D : Derivation L' K K) (x : K) (p : K[X]) :
    D (p.eval x) = (p.sum fun n a => D a * x ^ n) + (derivative p).eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add,
      Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n a b => by rw [map_add, add_mul])]
    ring
  | monomial n a =>
    rw [eval_monomial, derivative_monomial, eval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring

private theorem derivation_mem_of_mem_closure (O : ValuationSubring K) (D : Derivation L' K K)
    (t : K) {G : Set K} (hG : ∀ g ∈ G, g ∈ O ∧ t * D g ∈ O) {x : K}
    (hx : x ∈ Subring.closure G) : x ∈ O ∧ t * D x ∈ O := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨O.zero_mem, by rw [map_zero, mul_zero]; exact O.zero_mem⟩
  | one => exact ⟨O.one_mem, by rw [Derivation.map_one_eq_zero, mul_zero]; exact O.zero_mem⟩
  | add x y _ _ hx hy =>
    refine ⟨O.add_mem _ _ hx.1 hy.1, ?_⟩
    rw [map_add, mul_add]
    exact O.add_mem _ _ hx.2 hy.2
  | neg x _ hx =>
    refine ⟨O.neg_mem _ hx.1, ?_⟩
    rw [map_neg, mul_neg]
    exact O.neg_mem _ hx.2
  | mul x y _ _ hx hy =>
    refine ⟨O.mul_mem _ _ hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show t * (x * D y + y * D x) = x * (t * D y) + y * (t * D x) by ring]
    exact O.add_mem _ _ (O.mul_mem _ _ hx.1 hy.2) (O.mul_mem _ _ hy.1 hx.2)

private theorem derivation_mem_of_mem_trace (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : LogDerivBoundedOn O D F t) {a : K}
    (ha : a ∈ valuationTraceSet F O) : a ∈ O ∧ t * D a ∈ O := by
  obtain ⟨b, rfl⟩ := ha
  dsimp only
  have hbO : ((b : F) : K) ∈ O := b.2
  refine ⟨hbO, ?_⟩
  by_cases hb0 : ((b : F) : K) = 0
  · rw [hb0, map_zero, mul_zero]
    exact O.zero_mem
  · have h := hF _ (b : F).2 hb0
    rw [show t * D ((b : F) : K) = ((b : F) : K) * (t * (((b : F) : K)⁻¹ * D ((b : F) : K))) by
      field_simp]
    exact O.mul_mem _ _ hbO h

private theorem derivation_mem_of_root (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : LogDerivBoundedOn O D F t) (h : F[X])
    (hh : ∀ i, ((h.coeff i : F) : K) ∈ O) {ω : K} (hω : ω ∈ O) (hroot : aeval ω h = 0)
    (hd0 : aeval ω (derivative h) ≠ 0) (hdO : (aeval ω (derivative h))⁻¹ ∈ O) :
    t * D ω ∈ O := by
  set p : K[X] := h.map (algebraMap F K) with hp
  have hev : ∀ q : F[X], aeval ω q = (q.map (algebraMap F K)).eval ω := fun q => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hcoeff : ∀ i, t * D (p.coeff i) ∈ O := fun i => by
    rw [hp, coeff_map]
    exact (derivation_mem_of_mem_trace F O D t hF ⟨⟨h.coeff i, hh i⟩, rfl⟩).2
  have hD := derivation_eval D ω p
  rw [← hev, hroot, map_zero, hp, derivative_map, ← hev] at hD
  have hsum : t * (p.sum fun n a => D a * ω ^ n) ∈ O := by
    rw [Polynomial.sum, Finset.mul_sum]
    exact O.sum_mem fun i _ => by
      rw [← mul_assoc]
      exact O.mul_mem _ _ (hcoeff i) (O.pow_mem hω i)
  rw [hp] at hsum
  set d := aeval ω (derivative h) with hd
  set S := (h.map (algebraMap F K)).sum fun n a => D a * ω ^ n with hS
  have hdω : d * D ω = -S := by linear_combination -hD
  have key : t * D ω = -(d⁻¹ * (t * S)) := by
    calc t * D ω = d⁻¹ * (t * (d * D ω)) := by
          rw [mul_left_comm t d, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
      _ = -(d⁻¹ * (t * S)) := by rw [hdω]; ring
  rw [key]
  exact O.neg_mem _ (O.mul_mem _ _ hdO hsum)

end Helpers

theorem tameUnitDerivationBoundOf_holds : TameUnitDerivationBoundOf := by
  intro hP L' K _ _ _ _ l c hl F M O hFM hdvr hhen hdeg hlO hlO' D hDF hDM hF u huM huO _
  obtain ⟨h, ω, ϖ, w, π, e, _, hh, hωO, hroot, hd0, hdO, hπO, hπ0, hϖO, he, hϖ, hwO, hw, hM⟩ :=
    hP L' K l hl F M O hFM hdvr hhen hdeg hlO hlO'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  set t : K := (l : K) ^ c
  have hA : ∀ a ∈ valuationTraceSet F O, a ∈ O ∧ t * D a ∈ O :=
    fun a ha => derivation_mem_of_mem_trace F O D t hF ha
  have hωD := derivation_mem_of_root F O D t hF h hh hωO hroot hd0 hdO
  have hG1 : ∀ g ∈ valuationTraceSet F O ∪ {ω}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg)
    · exact hA _ hg
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨hωO, hωD⟩
  have hwD := derivation_mem_of_mem_closure O D t hG1 hw
  have hϖD : t * D ϖ ∈ O := by
    by_cases hϖ0 : ϖ = 0
    · rw [hϖ0, map_zero, mul_zero]
      exact O.zero_mem
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he (dvd_zero l)
    have hπK : (π : K) ≠ 0 := fun h0 => hπ0 (Subtype.val_injective h0)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hϖ
      exact pow_ne_zero e hϖ0 hϖ
    have hsum : (e : K) * (ϖ⁻¹ * D ϖ) = (π : K)⁻¹ * D π + w⁻¹ * D w := by
      rw [← inv_mul_derivation_pow' D hϖ0, hϖ, inv_mul_derivation_mul' D hπK hw0]
    have heO : (e : K)⁻¹ ∈ O := natCast_inv_mem_of_not_dvd' O hl hlO' he
    have heK : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0
    have key : t * D ϖ = ϖ * ((e : K)⁻¹ * (t * ((π : K)⁻¹ * D π) + w⁻¹ * (t * D w))) := by
      rw [mul_left_comm w⁻¹, ← mul_add, ← hsum]
      field_simp
    rw [key]
    exact O.mul_mem _ _ hϖO (O.mul_mem _ _ heO (O.add_mem _ _ (hF _ π.2 hπK)
      (O.mul_mem _ _ hwO hwD.2)))
  have hG2 : ∀ g ∈ valuationTraceSet F O ∪ {ω, ϖ}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg | hg)
    · exact hA _ hg
    · rw [hg]
      exact ⟨hωO, hωD⟩
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨hϖO, hϖD⟩
  exact (derivation_mem_of_mem_closure O D t hG2 (hM u huM huO)).2

end AbcNumberFields.ThetaHeights

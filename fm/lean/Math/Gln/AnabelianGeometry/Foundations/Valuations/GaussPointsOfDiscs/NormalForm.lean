import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.Main
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace PrimePowerNormScaling
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem norm_embedding_prime_pow₂ (n : ℕ) : ‖b.j ((l : Ω) ^ n)‖ = ((l : ℝ)⁻¹) ^ n := by
  rw [map_pow, map_natCast, norm_pow, CyclotomicUniformizerNorm.norm_l l]

theorem tail (p : Polynomial Ω) {e : Ω} (he : e ≠ 0) : ∃ N : ℕ, ∀ n ≥ N, ∀ (t : F) (V : ValuationSubring F),
    (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → V.valuation (t / algebraMap Ω F ((l : Ω) ^ n)) ≤ 1 →
    V.valuation (p.eval₂ (algebraMap Ω F) t - algebraMap Ω F (p.coeff 0)) < V.valuation (algebraMap Ω F e) := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hq0 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hq1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  set A : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), ‖b.j (p.coeff i)‖ + 1 with hA
  have hA0 : 0 < A := by
    have : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖b.j (p.coeff i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hej : 0 < ‖b.j e‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 he)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hej hA0) hq1
  refine ⟨N, fun n hn t V h1 hT => ?_⟩
  have hl0 : (l : Ω) ≠ 0 := by
    have : CharZero Ω := ModelPlaceValues.charZero b
    exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hρ : (l : Ω) ^ n ≠ 0 := pow_ne_zero _ hl0
  have hρF : algebraMap Ω F ((l : Ω) ^ n) ≠ 0 := (_root_.map_ne_zero _).2 hρ
  rw [eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  have hev : algebraMap Ω F e ≠ 0 := (_root_.map_ne_zero _).2 he
  refine Valuation.map_sum_lt _ (by rw [_root_.Ne, map_eq_zero]; exact hev) fun i hi => ?_
  have heq : algebraMap Ω F (p.coeff (i + 1)) * t ^ (i + 1) =
      algebraMap Ω F (p.coeff (i + 1) * ((l : Ω) ^ n) ^ (i + 1)) * (t / algebraMap Ω F ((l : Ω) ^ n)) ^ (i + 1) := by
    rw [map_mul, map_pow, div_pow]; field_simp
  rw [heq, map_mul, map_pow]
  have hle : V.valuation (t / algebraMap Ω F ((l : Ω) ^ n)) ^ (i + 1) ≤ 1 := pow_le_one' hT _
  refine lt_of_le_of_lt (mul_le_of_le_one_right' hle) (GaussValuationMembership.vlt h1 he ?_)
  rw [map_mul, norm_mul, map_pow, norm_pow, norm_embedding_prime_pow₂]
  have hi1 : ‖b.j (p.coeff (i + 1))‖ < A := by
    have hmem : i + 1 ∈ Finset.range (p.natDegree + 1) := by
      rw [Finset.mem_range] at hi ⊢; omega
    have := Finset.single_le_sum (f := fun i => ‖b.j (p.coeff i)‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  have hpow : (((l : ℝ)⁻¹) ^ n) ^ (i + 1) ≤ ((l : ℝ)⁻¹) ^ N := by
    calc (((l : ℝ)⁻¹) ^ n) ^ (i + 1) ≤ ((l : ℝ)⁻¹) ^ n :=
          pow_le_of_le_one (by positivity) (pow_le_one₀ hq0.le hq1.le) (by omega)
      _ ≤ ((l : ℝ)⁻¹) ^ N := pow_le_pow_of_le_one hq0.le hq1.le hn
  calc ‖b.j (p.coeff (i + 1))‖ * (((l : ℝ)⁻¹) ^ n) ^ (i + 1) ≤ A * ((l : ℝ)⁻¹) ^ N :=
        mul_le_mul hi1.le hpow (by positivity) hA0.le
    _ < A * (‖b.j e‖ / A) := mul_lt_mul_of_pos_left hN hA0
    _ = ‖b.j e‖ := by field_simp

end PrimePowerNormScaling

namespace PrimePowerNormScaling
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem rep (k : FinitePadicSubfield l) {t x : F} (hx : x ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1}))) :
    ∃ p q : Polynomial Ω, (∀ i, b.j (p.coeff i) ∈ k.1) ∧ (∀ i, b.j (q.coeff i) ∈ k.1) ∧
      x = p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t := by
  let K : Subfield Ω := (k.1.toSubfield).comap b.j
  let _ : Algebra K F := ((algebraMap Ω F).comp K.subtype).toAlgebra
  have hle : Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})) ≤ (K⟮t⟯).toSubfield := by
    rw [Subfield.closure_le]
    rintro z (rfl | ⟨c, hc, rfl⟩)
    · exact mem_adjoin_simple_self K z
    · exact IntermediateField.algebraMap_mem K⟮t⟯ (⟨c, hc⟩ : K)
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K x).1 (hle hx)
  refine ⟨r.map K.subtype, s.map K.subtype, fun i => ?_, fun i => ?_, ?_⟩
  · rw [coeff_map]; exact (r.coeff i).2
  · rw [coeff_map]; exact (s.coeff i).2
  · rw [hrs, eval₂_map, eval₂_map]; rfl

theorem embedding_mul_mem_subfield (k : FinitePadicSubfield l) {a c : Ω} (ha : b.j a ∈ k.1) (hc : b.j c ∈ k.1) : b.j (a * c) ∈ k.1 := by
  rw [map_mul]; exact mul_mem ha hc

theorem embedding_inv_mem_subfield (k : FinitePadicSubfield l) {a : Ω} (ha : b.j a ∈ k.1) : b.j a⁻¹ ∈ k.1 := by
  rw [map_inv₀]; exact inv_mem ha

theorem strip (k : FinitePadicSubfield l) {t : F} (ht0 : t ≠ 0) : ∀ (d : ℕ) (p q : Polynomial Ω), q.natDegree ≤ d → q ≠ 0 → p ≠ 0 →
    (∀ i, b.j (p.coeff i) ∈ k.1) → (∀ i, b.j (q.coeff i) ∈ k.1) →
    ∃ p' q' : Polynomial Ω, (∀ i, b.j (p'.coeff i) ∈ k.1) ∧ (∀ i, b.j (q'.coeff i) ∈ k.1) ∧
      (q'.coeff 0 ≠ 0 ∨ p'.coeff 0 ≠ 0) ∧
      p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t = p'.eval₂ (algebraMap Ω F) t / q'.eval₂ (algebraMap Ω F) t := by
  intro d
  induction d with
  | zero =>
    intro p q hd hq _ hp hqk
    refine ⟨p, q, hp, hqk, Or.inl ?_, rfl⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hq ⊢
    rw [coeff_C_zero]; intro h; exact hq (by rw [h, map_zero])
  | succ d ih =>
    intro p q hd hq hp0 hp hqk
    by_cases h : q.coeff 0 ≠ 0 ∨ p.coeff 0 ≠ 0
    · exact ⟨p, q, hp, hqk, h, rfl⟩
    push Not at h
    obtain ⟨hq0, hpc0⟩ := h
    have eq := X_mul_divX_add q
    have ep := X_mul_divX_add p
    rw [hq0, map_zero, add_zero] at eq
    rw [hpc0, map_zero, add_zero] at ep
    have hq' : q.divX ≠ 0 := fun h => hq (by rw [← eq, h, mul_zero])
    have hp' : p.divX ≠ 0 := fun h => hp0 (by rw [← ep, h, mul_zero])
    have hdeg : q.divX.natDegree ≤ d := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    obtain ⟨p', q', h1, h2, h3, h4⟩ := ih p.divX q.divX hdeg hq' hp'
      (fun i => by rw [coeff_divX]; exact hp _) (fun i => by rw [coeff_divX]; exact hqk _)
    refine ⟨p', q', h1, h2, h3, ?_⟩
    rw [← h4]
    conv_lhs => rw [← ep, ← eq]
    rw [eval₂_mul, eval₂_mul, eval₂_X, mul_div_mul_left _ _ ht0]

end PrimePowerNormScaling

namespace PrimePowerNormScaling
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem scale (a : Ω) (ha : a ≠ 0) (p q : Polynomial Ω) (t : F) :
    (C a * p).eval₂ (algebraMap Ω F) t / (C a * q).eval₂ (algebraMap Ω F) t =
      p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t := by
  rw [eval₂_mul, eval₂_mul, eval₂_C, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 ha)]

theorem exists_rational_normal_form_self_or_inv (k : FinitePadicSubfield l) {t x : F} (ht : Transcendental Ω t) (hx0 : x ≠ 0)
    (hx : x ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1}))) :
    ∃ p q : Polynomial Ω, (∀ i, b.j (p.coeff i) ∈ k.1) ∧ (∀ i, b.j (q.coeff i) ∈ k.1) ∧
      q.coeff 0 = 1 ∧ p.coeff 0 ∈ b.O ∧
      (x = p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t ∨
        x⁻¹ = p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t) := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨p, q, hp, hq, hpq⟩ := rep k hx
  have hq0 : q ≠ 0 := fun h => hx0 (by rw [hpq, h, eval₂_zero, div_zero])
  have hp0 : p ≠ 0 := fun h => hx0 (by rw [hpq, h, eval₂_zero, zero_div])
  obtain ⟨p', q', hp', hq', hc, he⟩ := strip k ht0 q.natDegree p q le_rfl hq0 hp0 hp hq
  rw [he] at hpq
  have hmk : ∀ (a : Ω) (r : Polynomial Ω), b.j a ∈ k.1 → (∀ i, b.j (r.coeff i) ∈ k.1) →
      ∀ i, b.j ((C a * r).coeff i) ∈ k.1 := fun a r ha hr i => by
    rw [coeff_C_mul]; exact embedding_mul_mem_subfield k ha (hr i)
  have hinv : x⁻¹ = q'.eval₂ (algebraMap Ω F) t / p'.eval₂ (algebraMap Ω F) t := by
    rw [hpq, inv_div]
  by_cases hq'0 : q'.coeff 0 ≠ 0
  · set α := q'.coeff 0
    by_cases hO : p'.coeff 0 / α ∈ b.O
    · refine ⟨C α⁻¹ * p', C α⁻¹ * q', hmk _ _ (embedding_inv_mem_subfield k (hq' 0)) hp', hmk _ _ (embedding_inv_mem_subfield k (hq' 0)) hq', ?_, ?_,
        Or.inl ?_⟩
      · rw [coeff_C_mul, inv_mul_cancel₀ hq'0]
      · rw [coeff_C_mul, inv_mul_eq_div]; exact hO
      · rw [scale _ (inv_ne_zero hq'0), hpq]
    · have hp'0 : p'.coeff 0 ≠ 0 := fun h => hO (by rw [h, zero_div]; exact zero_mem _)
      set β := p'.coeff 0
      refine ⟨C β⁻¹ * q', C β⁻¹ * p', hmk _ _ (embedding_inv_mem_subfield k (hp' 0)) hq', hmk _ _ (embedding_inv_mem_subfield k (hp' 0)) hp', ?_, ?_,
        Or.inr ?_⟩
      · rw [coeff_C_mul, inv_mul_cancel₀ hp'0]
      · rw [coeff_C_mul, inv_mul_eq_div]
        have := (b.O.mem_or_inv_mem (β / α)).resolve_left hO
        rwa [inv_div] at this
      · rw [scale _ (inv_ne_zero hp'0), hinv]
  · push Not at hq'0
    have hp'0 : p'.coeff 0 ≠ 0 := hc.resolve_left (not_not.2 hq'0)
    set β := p'.coeff 0
    refine ⟨C β⁻¹ * q', C β⁻¹ * p', hmk _ _ (embedding_inv_mem_subfield k (hp' 0)) hq', hmk _ _ (embedding_inv_mem_subfield k (hp' 0)) hp', ?_, ?_,
      Or.inr ?_⟩
    · rw [coeff_C_mul, inv_mul_cancel₀ hp'0]
    · rw [coeff_C_mul, hq'0, mul_zero]; exact zero_mem _
    · rw [scale _ (inv_ne_zero hp'0), hinv]

end PrimePowerNormScaling
end PadicSections.G.LocalCurveModels

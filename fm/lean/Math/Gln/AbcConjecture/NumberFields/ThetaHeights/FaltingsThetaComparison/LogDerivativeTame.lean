module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.LogDerivative

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem inv_mul_derivation_mul (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem inv_mul_derivation_pow (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, inv_mul_derivation_mul D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inv_notMem (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem natCast_inv_mem_of_not_dvd (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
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
  have hvl := valuation_lt_one_of_inv_notMem O hl0 hlO'
  have hvk := valuation_lt_one_of_inv_notMem O hk0 hkO
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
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


def HenselianNormMemIff : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (hFM : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars hFM) →
    ∀ z : IntermediateField.extendScalars hFM, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def TameUnitDerivationBound : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    LogDerivBoundedOn O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def HenselianNormMemIffOf : Prop := HenselianValuationSubringUnique → HenselianNormMemIff

def LogDerivativeTameStepOf : Prop :=
  HenselianNormMemIff → TameUnitDerivationBound → LogDerivativeTameStep


private theorem exists_pow_relfinrank_eq_mul_unit (hN : HenselianNormMemIff) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (hFM : F ≤ M) (hdvr : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (hhen : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le hFM] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars hFM) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars hFM := ⟨y, (IntermediateField.mem_extendScalars hFM).2 hy⟩
  have hy'0 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars hFM) := Module.Free.of_divisionRing _ _
  have hN0 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy'0
  set n := Module.finrank F (IntermediateField.extendScalars hFM)
  set u' : IntermediateField.extendScalars hFM := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have hNu : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hN0)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => hN0 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O hFM hdvr hhen hfd, hNu]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars hFM) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have hu'0 : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ hy'0) ((map_ne_zero _).2 (inv_ne_zero hN0))
    have hInvariantUnderN : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [hNu, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hu'0, map_one]
    rw [← hinv, hN L' K F M O hFM hdvr hhen hfd, hInvariantUnderN]
    exact O.one_mem


theorem logDerivativeTameStepOf_holds : LogDerivativeTameStepOf := by
  intro hN hU L' K _ _ _ _ l c hl F M O hFM hdvr hhen hdeg hlO hlO' D hDF hDM hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => hdeg (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    exists_pow_relfinrank_eq_mul_unit hN F M O hFM hdvr hhen hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have huM : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (hFM haF))
  have hu2' : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have hyn : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← inv_mul_derivation_pow D hy0, hyn, inv_mul_derivation_mul D ha0 hu0]
  have hnO : (n : K)⁻¹ ∈ O := natCast_inv_mem_of_not_dvd O hl hlO' hdeg
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ hnO (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ hu2'
    (hU L' K l c hl F M O hFM hdvr hhen hdeg hlO hlO' D hDF hDM hF u huM hu1 hu2')))


end AbcNumberFields.ThetaHeights

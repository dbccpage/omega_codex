import Mathlib

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open Pointwise
noncomputable section
variable {L M : Type} [Field L] [Field M] [Algebra L M]

variable (L) in
def valuationRingsOverInter (O : ValuationSubring M) : Subring M where
  carrier := {r | ∀ V : ValuationSubring M, (∀ a ∈ (algebraMap L M).fieldRange, a ∈ O → a ∈ V) → r ∈ V}
  mul_mem' ha hb V h1 := mul_mem (ha V h1) (hb V h1)
  one_mem' V _ := V.one_mem
  add_mem' ha hb V h1 := add_mem (ha V h1) (hb V h1)
  zero_mem' V _ := V.zero_mem
  neg_mem' ha V h1 := neg_mem (ha V h1)

variable {O O1 : ValuationSubring M}

theorem algEquiv_mem_valuationRingsOverInter (g : M ≃ₐ[L] M) {r : M} (hr : r ∈ valuationRingsOverInter L O) : g r ∈ valuationRingsOverInter L O := by
  intro V h1
  exact hr (V.comap (g : M →+* M)) (fun a ha hO ↦ by
      rw [ValuationSubring.mem_comap]
      obtain ⟨x, rfl⟩ := ha
      show g (algebraMap L M x) ∈ V
      rw [g.commutes]; exact h1 _ ⟨x, rfl⟩ hO)

instance instMulSemiringActionValuationInter : MulSemiringAction (M ≃ₐ[L] M) (valuationRingsOverInter L O) where
  smul g r := ⟨g r, algEquiv_mem_valuationRingsOverInter g r.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g _ _ := Subtype.ext (map_add g _ _)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g _ _ := Subtype.ext (map_mul g _ _)

theorem coe_smul_valuationRingsOverInter (g : M ≃ₐ[L] M) (r : valuationRingsOverInter L O) : ((g • r : valuationRingsOverInter L O) : M) = g r := rfl

theorem pow_mul_pow_eq_of_mul_eq_one_key {f g : M} (hfg : f * g = 1) {i s : ℕ} (h : i ≤ s) : f ^ i * g ^ s = g ^ (s - i) := by
  rw [← pow_sub_mul_pow g h, mul_comm (g ^ (s - i)), ← mul_assoc, ← mul_pow, hfg, one_pow, one_mul]

theorem exists_fraction_of_coeff_valuations (hsub : ∀ a ∈ (algebraMap L M).fieldRange, a ∈ O1 → a ∈ O) {f : M} (hf : f ∈ O1) (b : ℕ → M) {n s : ℕ}
    (hs : s ≤ n) (hb : ∀ i, b i ∈ (algebraMap L M).fieldRange ∧ b i ∈ O1)
    (hsum : ∑ i ∈ Finset.range (n + 1), b i * f ^ i = 0) (hunit : O1.valuation (b s) = 1)
    (hlt : ∀ i, s < i → i ≤ n → O1.valuation (b i) < 1) :
    ∃ c ∈ valuationRingsOverInter L O, ∃ d ∈ valuationRingsOverInter L O, c ≠ 0 ∧ c⁻¹ ∈ O1 ∧ f * c = d := by
  set c := ∑ i ∈ Finset.Ico s (n + 1), b i * f ^ (i - s) with hc
  have hcf : c * f ^ s = -∑ i ∈ Finset.range s, b i * f ^ i := by
    have h1 : c * f ^ s = ∑ i ∈ Finset.Ico s (n + 1), b i * f ^ i := by
      rw [hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_assoc, pow_sub_mul_pow f (Finset.mem_Ico.1 hi).1]
    have h2 := Finset.sum_range_add_sum_Ico (fun i ↦ b i * f ^ i) (Nat.le_succ_of_le hs)
    rw [hsum] at h2
    rw [h1, eq_neg_iff_add_eq_zero, add_comm, h2]
  have hbV : ∀ V : ValuationSubring (M), (∀ a ∈ (algebraMap L M).fieldRange, a ∈ O → a ∈ V) → ∀ i, b i ∈ V :=
    fun V hV i ↦ hV _ (hb i).1 (hsub _ (hb i).1 (hb i).2)
  have hmem : ∀ V : ValuationSubring (M), (∀ a ∈ (algebraMap L M).fieldRange, a ∈ O → a ∈ V) → c ∈ V ∧ f * c ∈ V := by
    intro V hV
    by_cases hfV : f ∈ V
    · have : c ∈ V := sum_mem fun i _ ↦ mul_mem (hbV V hV i) (pow_mem hfV _)
      exact ⟨this, mul_mem hfV this⟩
    · have hf0 : f ≠ 0 := fun h ↦ hfV (h ▸ V.zero_mem)
      have hgV : f⁻¹ ∈ V := (V.mem_or_inv_mem f).resolve_left hfV
      have hfg : f * f⁻¹ = 1 := mul_inv_cancel₀ hf0
      have hc' : c = -∑ i ∈ Finset.range s, b i * (f ^ i * f⁻¹ ^ s) := by
        have : c = c * f ^ s * f⁻¹ ^ s := by
          rw [mul_assoc, ← mul_pow, hfg, one_pow, mul_one]
        rw [this, hcf, neg_mul, Finset.sum_mul]
        simp only [mul_assoc]
      have hd' : f * c = -∑ i ∈ Finset.range s, b i * (f ^ (i + 1) * f⁻¹ ^ s) := by
        rw [hc', mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      constructor
      · rw [hc']
        refine neg_mem (sum_mem fun i hi ↦ ?_)
        rw [pow_mul_pow_eq_of_mul_eq_one_key hfg (le_of_lt (Finset.mem_range.1 hi))]
        exact mul_mem (hbV V hV i) (pow_mem hgV _)
      · rw [hd']
        refine neg_mem (sum_mem fun i hi ↦ ?_)
        rw [pow_mul_pow_eq_of_mul_eq_one_key hfg (Finset.mem_range.1 hi)]
        exact mul_mem (hbV V hV i) (pow_mem hgV _)
  have hcv : O1.valuation c = 1 := by
    rw [hc, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hs), Nat.sub_self, pow_zero, mul_one]
    rw [Valuation.map_add_eq_of_lt_left, hunit]
    rw [hunit]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.1 hi
    rw [Valuation.map_mul, Valuation.map_pow]
    have hfv : O1.valuation f ≤ 1 := (O1.valuation_le_one_iff f).2 hf
    calc O1.valuation (b i) * O1.valuation f ^ (i - s) ≤ O1.valuation (b i) * 1 :=
          mul_le_mul_right (pow_le_one₀ zero_le hfv) _
      _ = O1.valuation (b i) := mul_one _
      _ < 1 := hlt i hi'.1 (Nat.lt_succ_iff.1 hi'.2)
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, Valuation.map_zero] at hcv; exact zero_ne_one hcv
  refine ⟨c, fun V hV ↦ (hmem V hV).1, f * c, fun V hV ↦ (hmem V hV).2, hc0, ?_, rfl⟩
  rw [← O1.valuation_le_one_iff, Valuation.map_inv, hcv, inv_one]

theorem exists_fraction_valuationRingsOverInter [Algebra.IsAlgebraic L M] (hsub : ∀ a ∈ (algebraMap L M).fieldRange, a ∈ O1 → a ∈ O) {f : M} (hf : f ∈ O1) :
    ∃ c ∈ valuationRingsOverInter L O, ∃ d ∈ valuationRingsOverInter L O, c ≠ 0 ∧ c⁻¹ ∈ O1 ∧ f * c = d := by
  have hI : IsIntegral L f := Algebra.IsIntegral.isIntegral f
  set p := minpoly L f with hp
  have hp0 : p ≠ 0 := minpoly.ne_zero hI
  set n := p.natDegree
  let a : ℕ → M := fun i ↦ algebraMap L M (p.coeff i)
  have haE : ∀ i, a i ∈ (algebraMap L M).fieldRange := fun i ↦ ⟨p.coeff i, rfl⟩
  have hsum : ∑ i ∈ Finset.range (n + 1), a i * f ^ i = 0 := by
    have h := minpoly.aeval L f
    rw [← hp, Polynomial.aeval_eq_sum_range] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]
  set v := O1.valuation
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _ (fun i ↦ v (a i)) hne
  set M := v (a j)
  set T := (Finset.range (n + 1)).filter (fun i ↦ v (a i) = M)
  have hT : T.Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
  set s := T.max' hT
  have hsT : s ∈ T := T.max'_mem hT
  have hsn : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hsT).1)
  have hsM : v (a s) = M := (Finset.mem_filter.1 hsT).2
  have hM0 : M ≠ 0 := by
    have han : a n ≠ 0 := by
      intro h
      have : p.coeff n = 0 := (map_eq_zero _).1 h
      exact hp0 (Polynomial.leadingCoeff_eq_zero.1 this)
    have h1 : v (a n) ≠ 0 := by simpa [v] using han
    intro h
    exact h1 (le_antisymm (h ▸ hjmax n (Finset.mem_range.2 (Nat.lt_succ_self n))) zero_le)
  have hMpos : 0 < M := lt_of_le_of_ne zero_le (Ne.symm hM0)
  have has0 : a s ≠ 0 := fun h ↦ hM0 (by rw [← hsM, h, Valuation.map_zero])
  have hvb : ∀ i, v (a i / a s) = v (a i) / M := fun i ↦ by rw [Valuation.map_div, hsM]
  refine exists_fraction_of_coeff_valuations hsub hf (fun i ↦ a i / a s) hsn (fun i ↦ ⟨div_mem (haE i) (haE s), ?_⟩) ?_ ?_ ?_
  · rw [← O1.valuation_le_one_iff]
    change v (a i / a s) ≤ 1
    rw [hvb, div_le_one₀ hMpos]
    by_cases hi : i ∈ Finset.range (n + 1)
    · exact hjmax i hi
    · rw [show a i = 0 by
        simp only [a]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi), map_zero], Valuation.map_zero]
      exact zero_le
  · simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hsum, zero_div]
  · change v (a s / a s) = 1
    rw [div_self has0, Valuation.map_one]
  · intro i hi1 hi2
    change v (a i / a s) < 1
    rw [hvb, div_lt_one₀ hMpos]
    have hle : v (a i) ≤ M := hjmax i (Finset.mem_range.2 (Nat.lt_succ_of_le hi2))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi2), heq⟩
    exact absurd (T.le_max' i this) (not_le.2 hi1)

def centreIdeal₂ (h : ∀ r ∈ valuationRingsOverInter L O, r ∈ O1) : Ideal (valuationRingsOverInter L O) :=
  (IsLocalRing.maximalIdeal O1).comap (Subring.inclusion (S := valuationRingsOverInter L O) (T := O1.toSubring) h)

theorem mem_centreIdeal_iff (h : ∀ r ∈ valuationRingsOverInter L O, r ∈ O1) (r : valuationRingsOverInter L O) : r ∈ centreIdeal₂ h ↔ O1.valuation (r : M) < 1 :=
  ValuationSubring.valuation_lt_one_iff O1 ⟨r, h r r.2⟩

theorem valuation_lt_one_iff_inv_not_mem₃ (V : ValuationSubring M) {x : M} (hx : x ≠ 0) : V.valuation x < 1 ↔ x⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.mpr (by simpa using hx))]

theorem valuationSubring_conj_of_isGalois [IsGalois L M] (O O' : ValuationSubring M)
    (h : ∀ x : L, algebraMap L M x ∈ O ↔ algebraMap L M x ∈ O') :
    ∃ δ : M ≃ₐ[L] M, ∀ z : M, z ∈ O ↔ δ z ∈ O' := by
  have hsub : ∀ a ∈ (algebraMap L M).fieldRange, a ∈ O → a ∈ O' := by
    rintro _ ⟨x, rfl⟩; exact (h x).1
  have hsub' : ∀ a ∈ (algebraMap L M).fieldRange, a ∈ O' → a ∈ O := by
    rintro _ ⟨x, rfl⟩; exact (h x).2
  have hR : ∀ r ∈ valuationRingsOverInter L O, r ∈ O := fun r hr ↦ hr O fun _ _ h ↦ h
  have hR' : ∀ r ∈ valuationRingsOverInter L O, r ∈ O' := fun r hr ↦ hr O' hsub
  let _ : TopologicalSpace (valuationRingsOverInter L O) := ⊥
  have _ : DiscreteTopology (valuationRingsOverInter L O) := ⟨rfl⟩
  have _ : ContinuousSMul (M ≃ₐ[L] M) (valuationRingsOverInter L O) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro r
    convert stabilizer_isOpen_of_isIntegral (K := L) (r : M) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_valuationRingsOverInter]
    rfl
  let A := FixedPoints.subring (valuationRingsOverInter L O) (M ≃ₐ[L] M)
  have _ : Algebra.IsInvariant A (valuationRingsOverInter L O) (M ≃ₐ[L] M) := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have _ : (centreIdeal₂ hR).IsPrime := Ideal.comap_isPrime _ _
  have _ : (centreIdeal₂ hR').IsPrime := Ideal.comap_isPrime _ _
  have hun : Ideal.under A (centreIdeal₂ hR) = Ideal.under A (centreIdeal₂ hR') := by
    ext a
    change (a : valuationRingsOverInter L O) ∈ centreIdeal₂ hR ↔ (a : valuationRingsOverInter L O) ∈ centreIdeal₂ hR'
    rw [mem_centreIdeal_iff, mem_centreIdeal_iff]
    obtain ⟨x, hx⟩ : ((a : valuationRingsOverInter L O) : M) ∈ Set.range (algebraMap L M) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g ↦ congrArg Subtype.val (a.2 g)
    rw [← hx]
    by_cases h0 : algebraMap L M x = 0
    · simp [h0]
    · rw [valuation_lt_one_iff_inv_not_mem₃ O h0, valuation_lt_one_iff_inv_not_mem₃ O' h0, ← map_inv₀, h]
  obtain ⟨δ, hδ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := A) (G := M ≃ₐ[L] M) (centreIdeal₂ hR) (centreIdeal₂ hR') hun
  have hc : ∀ r : valuationRingsOverInter L O, O.valuation (r : M) < 1 ↔ O'.valuation (δ r) < 1 := fun r ↦ by
    rw [← mem_centreIdeal_iff hR, ← coe_smul_valuationRingsOverInter, ← mem_centreIdeal_iff hR', hδ, Ideal.smul_mem_pointwise_smul_iff]
  refine ⟨δ, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨c, hc1, d, hd1, hc0, hci, e⟩ := exists_fraction_valuationRingsOverInter (L := L) (O := O) (fun _ _ h ↦ h) hz
    have h1 : (δ c)⁻¹ ∈ O' := by
      by_contra hn
      exact (valuation_lt_one_iff_inv_not_mem₃ O hc0).1 ((hc ⟨c, hc1⟩).2 ((valuation_lt_one_iff_inv_not_mem₃ O' (by simpa using hc0)).2 hn)) hci
    have h2 : δ z = δ d * (δ c)⁻¹ := by
      rw [← e, map_mul, mul_inv_cancel_right₀ (by simpa using hc0)]
    rw [h2]
    exact mul_mem (hR' _ (algEquiv_mem_valuationRingsOverInter δ hd1)) h1
  · obtain ⟨c, hc1, d, hd1, hc0, hci, e⟩ := exists_fraction_valuationRingsOverInter (L := L) (O := O) hsub' hz
    have h0 : δ.symm c ≠ 0 := by simpa using hc0
    have h1 : (δ.symm c)⁻¹ ∈ O := by
      by_contra hn
      have h3 := (hc ⟨δ.symm c, algEquiv_mem_valuationRingsOverInter δ.symm hc1⟩).1 ((valuation_lt_one_iff_inv_not_mem₃ O h0).2 hn)
      rw [AlgEquiv.apply_symm_apply] at h3
      exact (valuation_lt_one_iff_inv_not_mem₃ O' hc0).1 h3 hci
    have h2 : z = δ.symm d * (δ.symm c)⁻¹ := by
      rw [← e, map_mul, mul_inv_cancel_right₀ h0, AlgEquiv.symm_apply_apply]
    rw [h2]
    exact mul_mem (hR _ (algEquiv_mem_valuationRingsOverInter δ.symm hd1)) h1
end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

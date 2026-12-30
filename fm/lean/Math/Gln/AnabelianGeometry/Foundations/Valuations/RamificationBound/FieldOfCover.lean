import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FieldOfCover
open HE HR LocalFrobenius ComapCoprimePartFixed 
section V
variable {F E : Type} [Field F] [Field E] (f : F →+* E) (W : ValuationSubring E)
theorem vle (a b : F) : (W.comap f).valuation a ≤ (W.comap f).valuation b ↔ W.valuation (f a) ≤ W.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb; simp
  have h1 : 0 < (W.comap f).valuation b := zero_lt_iff.2 (by simpa using hb)
  have h2 : 0 < W.valuation (f b) := zero_lt_iff.2 (by simpa using hb)
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
theorem comap_valuation_le_zpow_iff (a b : F) (n : ℤ) : (W.comap f).valuation a ≤ (W.comap f).valuation b ^ n ↔ W.valuation (f a) ≤ W.valuation (f b) ^ n := by
  rw [← map_zpow₀, vle, map_zpow₀, map_zpow₀]
theorem comap_valuation_eq_zpow_iff (a b : F) (n : ℤ) : (W.comap f).valuation a = (W.comap f).valuation b ^ n ↔ W.valuation (f a) = W.valuation (f b) ^ n := by
  rw [← map_zpow₀, le_antisymm_iff, vle, vle, ← le_antisymm_iff, map_zpow₀, map_zpow₀]
theorem vlt (a : F) : (W.comap f).valuation a < 1 ↔ W.valuation (f a) < 1 := by
  have := vle f W 1 a
  simp only [map_one] at this
  rw [← not_le, this, not_le]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
theorem root [Algebra F E] (P : F[X]) (hP : P.Monic) (x : E) (hx : aeval x P = 0) (r : Γ) (hr : 1 ≤ r)
    (h : ∀ i, v (algebraMap F E (P.coeff i)) ≤ r) : v x ≤ r := by
  by_contra hl
  rw [not_le] at hl
  have h1 : 1 < v x := hr.trans_lt hl
  have h0 : 0 < v x := zero_lt_one.trans h1
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at hx
  have : v (∑ i ∈ Finset.range P.natDegree, P.coeff i • x ^ i) < v x ^ P.natDegree :=
    v.map_sum_lt (pow_pos h0 _).ne' fun i hi => by
      rw [Algebra.smul_def, map_mul, map_pow]
      calc _ < v x * v x ^ i := mul_lt_mul_of_pos_right ((h i).trans_lt hl) (pow_pos h0 _)
        _ = v x ^ (i + 1) := (pow_succ' _ _).symm
        _ ≤ _ := pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)
  rw [hx, Valuation.map_neg, map_pow] at this
  exact lt_irrefl _ this
theorem valuation_prod_one_add_sub_le₂ {ι : Type} (T : Finset ι) (x : ι → E) (r : Γ) (hr : r ≤ 1) (h : ∀ i, v (x i) ≤ r) :
    v (∏ i ∈ T, (1 + x i) - 1) ≤ r ∧ v (∏ i ∈ T, (1 + x i) - (1 + ∑ i ∈ T, x i)) ≤ r * r := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    generalize ∏ i ∈ T, (1 + x i) = P at *
    have e : v (x a * (P - 1)) ≤ r * r := by rw [map_mul]; exact mul_le_mul' (h a) ih.1
    constructor
    · rw [show (1 + x a) * P - 1 = (P - 1) + x a + x a * (P - 1) by ring]
      exact v.map_add_le (v.map_add_le ih.1 (h a)) (e.trans (mul_le_of_le_one_left' hr))
    · rw [show (1 + x a) * P - (1 + (x a + ∑ i ∈ T, x i)) = (P - (1 + ∑ i ∈ T, x i)) + x a * (P - 1) by ring]
      exact v.map_add_le ih.2 e
theorem v1 {x : E} (h : v (x - 1) < 1) : v x = 1 := by
  have := v.map_one_add_of_lt h
  rwa [add_sub_cancel] at this
end V
theorem card_filter_character_eq_zero_of_sum_eq_zero {ι M k : Type} [Monoid M] [Field k] (T : Finset ι) (χ : ι → M →* k) (h : ∀ m, ∑ i ∈ T, χ i m = 0) (j : ι) (hj : j ∈ T) :
    ((T.filter fun i => χ i = χ j).card : k) = 0 := by
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom M k) (T.image χ)
    (fun ψ => ((T.filter fun i => χ i = ψ).card : k)) ?_ _ (Finset.mem_image_of_mem χ hj)
  funext m
  have := Finset.sum_comp (s := T) (fun ψ : M →* k => ψ m) χ
  rw [h] at this
  simpa [Finset.sum_apply] using this.symm
theorem odv {Q : Type} [Group Q] [Fintype Q] (φ : Q) (f : Q → ℤ) (h : ∀ q, f (φ * q) = f q) : φ ^ (∑ q, f q) = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one]
  have h1 : ∀ (n : ℕ) q, f (φ ^ n * q) = f q := fun n q => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, h, ih]
  have h2 : ∀ (a : Subgroup.zpowers φ) q, f (q * a)⁻¹ = f q⁻¹ := fun a q => by
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem a.2)
    rw [mul_inv_rev, ← hn]; exact h1 n _
  rw [← Equiv.sum_comp (Equiv.inv Q), ← Finset.sum_fiberwise (g := (QuotientGroup.mk : Q → Q ⧸ Subgroup.zpowers φ))]
  refine Finset.dvd_sum fun c _ => ⟨f c.out⁻¹, ?_⟩
  rw [← Fintype.card_zpowers, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  symm
  refine Finset.sum_bij (fun a _ => c.out * a.1) (fun a _ => by simp) (fun a _ b _ e => Subtype.ext (mul_left_cancel e))
    (fun b hb => ⟨⟨c.out⁻¹ * b, QuotientGroup.eq.1 (by simpa using (Finset.mem_filter.1 hb).2.symm)⟩, by simp, by simp⟩) fun a _ => (h2 a _).symm
variable {K : Type} [Field K] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {t : Cl K}
def LL (H : Subgroup (GK K)) : IntermediateField K (Cl K) := separableClosure K (Cl K) ⊓ IntermediateField.fixedField H
theorem fx (y : Cl K) : ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ y ∈ LL H := by
  simp only [ProductFormulaTraceTheory.IsSeparableFixedBy, LL, IntermediateField.mem_inf, mem_separableClosure_iff, IntermediateField.mem_fixedField_iff]
theorem fixedBy_of_le (h : U ≤ H) {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy H y) : ProductFormulaTraceTheory.IsSeparableFixedBy U y := ⟨hy.1, fun g hg => hy.2 g (h hg)⟩
theorem sep (g : GK K) {y : Cl K} (hy : IsSeparable K y) : IsSeparable K (g y) := hy.map g.toAlgHom g.injective
theorem fixedBy_apply_of_normalizes {g : GK K} (hn : ∀ u ∈ U, g⁻¹ * u * g ∈ U) {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) : ProductFormulaTraceTheory.IsSeparableFixedBy U (g y) :=
  ⟨sep g hy.1, fun u hu => by
    have := congrArg g (hy.2 _ (hn u hu))
    simpa [AlgEquiv.mul_apply] using this⟩
theorem mem_range_algebraMap_of_fixedBy_top {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy ⊤ y) : ∃ a, algebraMap K _ a = y := by
  have := (InfiniteGalois.mem_bot_iff_fixed (k := K) (⟨y, hy.1⟩ : separableClosure K (Cl K))).2 fun f => Subtype.ext
    ((AlgEquiv.liftNormal_commutes f (Cl K) ⟨y, hy.1⟩).symm.trans (hy.2 _ trivial))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  exact ⟨a, congrArg Subtype.val ha⟩
theorem ale (g : GK K) (a b : Cl K) : (act g s).valuation a ≤ (act g s).valuation b ↔ s.valuation (g⁻¹ a) ≤ s.valuation (g⁻¹ b) := vle _ s a b
theorem alz (g : GK K) (a b : Cl K) (n : ℤ) : (act g s).valuation a ≤ (act g s).valuation b ^ n ↔ s.valuation (g⁻¹ a) ≤ s.valuation (g⁻¹ b) ^ n := comap_valuation_le_zpow_iff _ s a b n
theorem act_valuation_eq_zpow_iff (g : GK K) (a b : Cl K) (n : ℤ) : (act g s).valuation a = (act g s).valuation b ^ n ↔ s.valuation (g⁻¹ a) = s.valuation (g⁻¹ b) ^ n := comap_valuation_eq_zpow_iff _ s a b n
theorem alt (g : GK K) (a : Cl K) : (act g s).valuation a < 1 ↔ s.valuation (g⁻¹ a) < 1 := vlt _ s a
theorem isUniformizerFixedBy_of_act {g : GK K} (hn : ∀ u ∈ U, g⁻¹ * u * g ∈ U) (hn' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U) (h : IsUniformizerFixedBy U (act g s) t) : IsUniformizerFixedBy U s (g⁻¹ t) :=
  ⟨fixedBy_apply_of_normalizes hn' h.1, (alt g t).1 h.2.1, fun y hy hl => by
    have := (ale g _ _).1 (h.2.2 (g y) (fixedBy_apply_of_normalizes hn hy) ((alt g _).2 (by simpa using hl)))
    simpa using this⟩
theorem uf_of_uf_act {g : GK K} (hg : g ∈ H) (h : IsUniformizerFixedBy H (act g s) t) : IsUniformizerFixedBy H s t := by
  have := isUniformizerFixedBy_of_act (fun u hu => H.mul_mem (H.mul_mem (H.inv_mem hg) hu) hg)
    (fun u hu => H.mul_mem (H.mul_mem (H.inv_mem (H.inv_mem hg)) hu) (H.inv_mem hg)) h
  rwa [h.1.2 _ (H.inv_mem hg)] at this
theorem valuation_eq_of_uf {t' : Cl K} (h : IsUniformizerFixedBy H s t) (h' : IsUniformizerFixedBy H s t') : s.valuation t = s.valuation t' :=
  le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)
theorem ramificationIdx_eq_relIndex_mul (h : U ≤ H) : ee U s = U.relIndex (H ⊓ InertiaGroupAt s) * ee H s := by
  unfold ee
  rw [← Subgroup.inf_relIndex_right H, ← Subgroup.inf_relIndex_right U (H ⊓ InertiaGroupAt s), Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right inf_le_right,
    ← inf_assoc, inf_eq_left.2 h, Subgroup.inf_relIndex_right]
theorem ee_eq_ee_mul_ee_top : ee U s = ee U s * ee ⊤ s := by simp [ee]
def ap (q : H ⧸ U.subgroupOf H) (y : Cl K) : Cl K := q.out.1 y
theorem ap_mk (g : H) {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) : ap (QuotientGroup.mk g : H ⧸ U.subgroupOf H) y = g.1 y := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) g
  rw [ap, hu, Subgroup.coe_mul, AlgEquiv.mul_apply, hy.2 u.1.1 u.2]
theorem cosetApply_smul (g : H) (q : H ⧸ U.subgroupOf H) {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) : ap (g • q) y = g.1 (ap q y) := by
  rw [← MulAction.Quotient.mk_smul_out, ap_mk _ hy]; rfl
variable [Fintype (H ⧸ U.subgroupOf H)]
theorem fixedBy_sum_cosets {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) : ProductFormulaTraceTheory.IsSeparableFixedBy H (∑ q : H ⧸ U.subgroupOf H, ap q y) :=
  ⟨(separableClosure K (Cl K)).sum_mem fun q _ => sep _ hy.1, fun g hg => by
    rw [map_sum]
    exact Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : H)) _ _ fun q => (cosetApply_smul ⟨g, hg⟩ q hy).symm⟩
theorem fixedBy_prod_cosets {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) : ProductFormulaTraceTheory.IsSeparableFixedBy H (∏ q : H ⧸ U.subgroupOf H, ap q y) :=
  ⟨(separableClosure K (Cl K)).prod_mem fun q _ => sep _ hy.1, fun g hg => by
    rw [map_prod]
    exact Fintype.prod_equiv (MulAction.toPerm (⟨g, hg⟩ : H)) _ _ fun q => (cosetApply_smul ⟨g, hg⟩ q hy).symm⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FieldOfCover

import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GaussValuationExtension
open scoped Classical
open Module Polynomial

section
variable {L : Type} [Field L]

lemma nu_mul (W : ValuationSubring L) {x y : L} (hx : x ∈ W.nonunits) (hy : y ∈ W) : x * y ∈ W.nonunits := by
  rw [W.mem_nonunits_iff] at *
  rw [← W.valuation_le_one_iff] at hy
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le hx hy

lemma mul_nu (W : ValuationSubring L) {x y : L} (hx : x ∈ W) (hy : y ∈ W.nonunits) : x * y ∈ W.nonunits := by
  rw [mul_comm]; exact nu_mul W hy hx

lemma mem_of_nu (W : ValuationSubring L) {x : L} (hx : x ∈ W.nonunits) : x ∈ W := W.nonunits_subset hx

lemma one_not_nu (W : ValuationSubring L) : (1 : L) ∉ W.nonunits := by
  simp [W.mem_nonunits_iff]

lemma inv_mem (W : ValuationSubring L) {x : L} (hx : x ∉ W.nonunits) : x⁻¹ ∈ W := by
  rw [W.mem_nonunits_iff_or] at hx; tauto

lemma mul_not_nu (W : ValuationSubring L) {x y : L} (hx : x ∉ W.nonunits) (hy : y ∉ W.nonunits) : x * y ∉ W.nonunits := by
  rw [W.mem_nonunits_iff, not_lt] at *
  rw [map_mul]
  exact one_le_mul hx hy

lemma nu_comap {K : Type} [Field K] (f : K →+* L) (W : ValuationSubring L) (x : K) :
    x ∈ (W.comap f).nonunits ↔ f x ∈ W.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]

lemma exists_max (W : ValuationSubring L) {ι : Type} (c : ι → L) (hf : {s | c s ≠ 0}.Finite) (h : ∃ s, c s ≠ 0) :
    ∃ s, c s ≠ 0 ∧ ∀ s', (c s)⁻¹ * c s' ∈ W := by
  obtain ⟨s, hs, hm⟩ := Set.exists_max_image _ (fun s => W.valuation (c s)) hf h
  refine ⟨s, hs, fun s' => ?_⟩
  by_cases h' : c s' = 0
  · simp [h']
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm s' h') zero_le

lemma torsion {K : Type} [Field K] [Algebra K L] (W : ValuationSubring L) {x : L} (hx : IsAlgebraic K x) (h0 : x ≠ 0) :
    ∃ (n : ℕ) (c : K), 0 < n ∧ W.valuation (algebraMap K L c * x ^ n) = 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra hcon
  push Not at hcon
  set f : ℕ → L := fun i => algebraMap K L (p.coeff i) * x ^ i with hf
  have hne : ∀ i ∈ p.support, W.valuation (f i) ≠ 0 := fun i hi => by
    simpa [hf, h0] using mem_support_iff.1 hi
  have key : ∀ i ∈ p.support, ∀ j, i < j → W.valuation (f i) ≠ W.valuation (f j) := fun i hi j hij he => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    apply hcon (n + 1) (p.coeff (i + n + 1) / p.coeff i) n.succ_pos
    have hc : algebraMap K L (p.coeff i) ≠ 0 := by simpa using mem_support_iff.1 hi
    have : algebraMap K L (p.coeff (i + n + 1) / p.coeff i) * x ^ (n + 1) = f (i + n + 1) / f i := by
      simp only [hf, map_div₀]; field_simp; ring
    rw [this, map_div₀, ← he, div_self (hne i hi)]
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (f i)) (nonempty_support_iff.2 hp)
  have := W.valuation.map_sum_eq_of_lt (f := f) hj (fun i hi => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hm i hi.1) ?_
    rcases lt_or_gt_of_ne hi.2 with h | h
    · exact key i hi.1 j h
    · exact (key j hj i h).symm)
  have h2 : ∑ i ∈ p.support, f i = 0 := by
    rw [← hpx, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  rw [h2, map_zero] at this
  exact hne j hj this.symm

lemma eq_of_le {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {W W' : ValuationSubring L} (h : W ≤ W')
    (hc : W.comap (algebraMap K L) = W'.comap (algebraMap K L)) : W = W' := by
  refine le_antisymm h fun x hx => ?_
  by_contra hn
  have h0 : x ≠ 0 := by rintro rfl; exact hn W.zero_mem
  obtain ⟨n, c, hn0, hv⟩ := torsion (K := K) W (Algebra.IsAlgebraic.isAlgebraic x) h0
  have h1 : (algebraMap K L c * x ^ n)⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, hv, inv_one]
  have h2 : c⁻¹ ∈ W'.comap (algebraMap K L) := by
    have := W'.mul_mem _ _ (h h1) (W'.toSubring.pow_mem hx n)
    rw [ValuationSubring.mem_comap, map_inv₀]
    convert this using 1
    field_simp
  rw [← hc, ValuationSubring.mem_comap, map_inv₀] at h2
  have hc0 : algebraMap K L c ≠ 0 := by rintro h; simp [h] at hv
  have h3 : x ^ n ∈ W := by
    have := W.mul_mem _ _ h2 ((W.valuation_le_one_iff _).1 hv.le)
    rwa [inv_mul_cancel_left₀ hc0] at this
  rw [← W.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn0.ne', W.valuation_le_one_iff] at h3
  exact hn h3

variable {ι : Type} [Fintype ι] (W : ι → ValuationSubring L) (c : ℕ → L) (hc : ∀ i m, c m ∈ W i)
  (hc' : ∀ i m n, c m - c n ∈ (W i).nonunits → m = n)
include hc hc'

lemma denom (a : L) : ∃ s : L, ∀ i, s ∈ W i ∧ s * a ∈ W i ∧ (s ∈ (W i).nonunits ↔ a ∉ W i) := by
  have hfin : (⋃ i, {m | a - c m ∈ (W i).nonunits}).Finite := Set.finite_iUnion fun i =>
    Set.Subsingleton.finite fun m hm n hn => hc' i m n (by
      have := (W i).nonunits.sub_mem hn hm
      rwa [sub_sub_sub_cancel_left] at this)
  obtain ⟨m, hm⟩ := hfin.exists_notMem
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hm
  refine ⟨(a - c m)⁻¹, fun i => ?_⟩
  have h1 := inv_mem _ (hm i)
  have h0 : a - c m ≠ 0 := fun h => hm i (h ▸ (W i).nonunits.zero_mem)
  refine ⟨h1, ?_, ?_⟩
  · have : (a - c m)⁻¹ * a = 1 + (a - c m)⁻¹ * c m := by field_simp; ring
    rw [this]; exact add_mem (one_mem _) (mul_mem h1 (hc i m))
  · rw [ValuationSubring.inv_mem_nonunits_iff]
    simp only [h0, false_or, not_iff_not]
    exact ⟨fun h => by simpa using add_mem h (hc i m), fun h => sub_mem h (hc i m)⟩

lemma approx (hW : ∀ i j, W i ≤ W j → i = j) (i : ι) (a : L) (ha : a ∈ W i) :
    ∃ x, x - a ∈ (W i).nonunits ∧ ∀ j, j ≠ i → x ∈ (W j).nonunits := by
  have h1 : ∀ i j, ∃ s, (∀ l, s ∈ W l) ∧ s ∉ (W i).nonunits ∧ (j ≠ i → s ∈ (W j).nonunits) := fun i j => by
    by_cases h : j = i
    · exact ⟨1, fun _ => one_mem _, one_not_nu _, fun h' => (h' h).elim⟩
    · obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun hle => h (hW i j hle).symm
      obtain ⟨s, hs⟩ := denom W c hc hc' y
      exact ⟨s, fun l => (hs l).1, fun h => (hs i).2.2.1 h hy, fun _ => (hs j).2.2.2 hy'⟩
  choose s hs1 hs2 hs3 using h1
  have h2 : ∀ i, ∃ e, (∀ l, e ∈ W l) ∧ e ∉ (W i).nonunits ∧ ∀ j, j ≠ i → e ∈ (W j).nonunits := fun i => by
    refine ⟨∏ j, s i j, fun l => prod_mem fun j _ => hs1 i j l, ?_, fun j hj => ?_⟩
    · exact Finset.prod_induction _ (· ∉ (W i).nonunits) (fun _ _ => mul_not_nu _) (one_not_nu _) fun j _ => hs2 i j
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      exact nu_mul _ (hs3 i j hj) (prod_mem fun l _ => hs1 i l j)
  choose e he1 he2 he3 using h2
  obtain ⟨d, hd⟩ := denom W c hc hc' a
  set z := ∑ j ∈ Finset.univ.erase i, e j with hz
  have hzi : z ∈ (W i).nonunits := sum_mem fun j hj => he3 j i (Finset.ne_of_mem_erase hj).symm
  have hw : ∀ j, d * e i + z ∉ (W j).nonunits := fun j h => by
    by_cases hj : j = i
    · subst hj
      exact mul_not_nu _ (fun h => (hd j).2.2.1 h ha) (he2 j) (by simpa using sub_mem h hzi)
    · apply he2 j
      have h3 : z ∈ (W j).nonunits := by simpa using sub_mem h (mul_nu _ (hd j).1 (he3 i j hj))
      rw [hz, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)] at h3
      simpa using sub_mem h3 (sum_mem fun l hl => he3 l j (Finset.ne_of_mem_erase hl).symm :
        ∑ l ∈ (Finset.univ.erase i).erase j, e l ∈ (W j).nonunits)
  refine ⟨d * a * e i * (d * e i + z)⁻¹, ?_, fun j hj => nu_mul _ (mul_nu _ (hd j).2.1 (he3 i j hj)) (inv_mem _ (hw j))⟩
  have h0 : d * e i + z ≠ 0 := fun h => hw i (h ▸ (W i).nonunits.zero_mem)
  have : d * a * e i * (d * e i + z)⁻¹ - a = -(a * z * (d * e i + z)⁻¹) := by field_simp; ring
  rw [this]
  exact neg_mem (nu_mul _ (mul_nu _ ha hzi) (inv_mem _ (hw i)))
end

lemma echelon {Ω M ι : Type} [Field Ω] [AddCommGroup M] [Module Ω M] [FiniteDimensional Ω M] (O : ValuationSubring Ω)
    (φ : ι → M →ₗ[Ω] Ω) (hf : ∀ x, {s | φ s x ≠ 0}.Finite) (hs : ∀ x, x ≠ 0 → ∃ s, φ s x ≠ 0) (n : ℕ) :
    ∀ U : Submodule Ω M, n ≤ finrank Ω U → ∃ u : Fin n → M, (∀ j, u j ∈ U) ∧ (∀ j s, φ s (u j) ∈ O) ∧
      ∀ a : Fin n → Ω, (∀ j, a j ∈ O) → (∀ s, φ s (∑ j, a j • u j) ∈ O.nonunits) → ∀ j, a j ∈ O.nonunits := by
  induction n with
  | zero => exact fun U _ => ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun _ _ _ j => j.elim0⟩
  | succ n ih =>
    intro U hU
    obtain ⟨x, hx, hx0⟩ := U.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hU)
    obtain ⟨s, hs0, hm⟩ := exists_max O (fun s => φ s x) (hf x) (hs x hx0)
    have hle : n ≤ finrank Ω (U ⊓ LinearMap.ker (φ s) : Submodule Ω M) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker (φ s))
      have h2 := (φ s).finrank_range_add_finrank_ker
      have h3 := (LinearMap.range (φ s)).finrank_le
      have h4 := (U ⊔ LinearMap.ker (φ s)).finrank_le
      rw [finrank_self] at h3
      omega
    obtain ⟨u, hu, huO, hind⟩ := ih _ hle
    refine ⟨Fin.cons ((φ s x)⁻¹ • x) u, Fin.cases (U.smul_mem _ hx) fun j => (hu j).1,
      Fin.cases (fun s' => by simpa using hm s') huO, fun a ha h => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, smul_eq_mul] at h
    have h0 : a 0 ∈ O.nonunits := by
      have := h s
      have hz : ∀ j, φ s (u j) = 0 := fun j => (hu j).2
      simpa [map_sum, hz, inv_mul_cancel₀ hs0] using this
    refine Fin.cases h0 (hind (fun j => a j.succ) (fun j => ha _) fun s' => ?_)
    simpa using sub_mem (h s') (nu_mul O h0 (hm s'))

end SectionsAndComplements.FunctionField₂.GaussValuationExtension

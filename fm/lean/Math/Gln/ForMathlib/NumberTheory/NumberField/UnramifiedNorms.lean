import Gln.ForMathlib.FieldTheory.FiniteNormTrace
import Gln.ForMathlib.NumberTheory.NumberField.ResidueField
import Gln.ForMathlib.NumberTheory.NumberField.Valuations

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain WithZero
open scoped Classical Pointwise

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section
variable [IsGalois K L]
variable (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (w : NonzeroPrime L) (hw : w.under (𝓞 K) = v)
  (φ : Gal(L/K)) (hφ : IsArithFrobAt (𝓞 K) φ w.asIdeal)

include hv hw hφ in
theorem mem_zpowers_or_mk_smul_eq (x c : 𝓞 L) (hc : ∀ σ : Gal(L/K), σ • c = c)
    (hx : ∀ σ : Gal(L/K), σ • w.asIdeal ≠ w.asIdeal → x - c ∈ σ • w.asIdeal) (σ : Gal(L/K)) :
    (σ ∈ Subgroup.zpowers φ ∧ σ • w.asIdeal = w.asIdeal) ∨
      (σ ∉ Subgroup.zpowers φ ∧ Ideal.Quotient.mk w.asIdeal (σ • x) = Ideal.Quotient.mk w.asIdeal c) := by
  subst hw
  have hs := (orderOf_eq_inertiaDeg_of_isArithFrobAt w hv φ hφ).2.1
  by_cases h : σ • w.asIdeal = w.asIdeal
  · exact Or.inl ⟨hs ▸ MulAction.mem_stabilizer_iff.2 h, h⟩
  · refine Or.inr ⟨fun h' => h (MulAction.mem_stabilizer_iff.1 (hs.symm ▸ h')), ?_⟩
    have h' : σ⁻¹ • w.asIdeal ≠ w.asIdeal := fun e => h (by rw [inv_smul_eq_iff] at e; exact e.symm)
    rw [Ideal.Quotient.eq]
    have := Ideal.smul_mem_pointwise_smul σ _ _ (hx σ⁻¹ h')
    rwa [smul_inv_smul, smul_sub, hc] at this

include hv hw hφ in
theorem mk_prod_smul_eq_prod_pow (x : 𝓞 L) (hx : ∀ σ : Gal(L/K), σ • w.asIdeal ≠ w.asIdeal → x - 1 ∈ σ • w.asIdeal) :
    Ideal.Quotient.mk w.asIdeal (∏ σ : Gal(L/K), σ • x)
      = ∏ i ∈ Finset.range (w.asIdeal.inertiaDeg (𝓞 K)),
          Ideal.Quotient.mk w.asIdeal x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ^ i := by
  have hf := (orderOf_eq_inertiaDeg_of_isArithFrobAt w (hw ▸ hv) φ hφ).1
  rw [map_prod, ← Finset.prod_subset (Finset.subset_univ ((Finset.range (orderOf φ)).image (φ ^ ·)))]
  · rw [Finset.prod_image fun i hi j hj e => pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) e, hf]
    exact Finset.prod_congr rfl fun i _ => hw ▸ mk_pow_smul_of_isArithFrobAt hφ i x
  · intro σ _ hσ
    rcases mem_zpowers_or_mk_smul_eq v hv w hw φ hφ x 1 (fun σ => smul_one σ) hx σ with h | h
    · rw [image_range_orderOf, Set.mem_toFinset] at hσ; exact absurd h.1 hσ
    · rw [h.2, map_one]

include hv hw hφ in
theorem mk_sum_smul_eq_sum_pow (x : 𝓞 L) (hx : ∀ σ : Gal(L/K), σ • w.asIdeal ≠ w.asIdeal → x - 0 ∈ σ • w.asIdeal) :
    Ideal.Quotient.mk w.asIdeal (∑ σ : Gal(L/K), σ • x)
      = ∑ i ∈ Finset.range (w.asIdeal.inertiaDeg (𝓞 K)),
          Ideal.Quotient.mk w.asIdeal x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ^ i := by
  have hf := (orderOf_eq_inertiaDeg_of_isArithFrobAt w (hw ▸ hv) φ hφ).1
  rw [map_sum, ← Finset.sum_subset (Finset.subset_univ ((Finset.range (orderOf φ)).image (φ ^ ·)))]
  · rw [Finset.sum_image fun i hi j hj e => pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) e, hf]
    exact Finset.sum_congr rfl fun i _ => hw ▸ mk_pow_smul_of_isArithFrobAt hφ i x
  · intro σ _ hσ
    rcases mem_zpowers_or_mk_smul_eq v hv w hw φ hφ x 0 (fun σ => smul_zero σ) hx σ with h | h
    · rw [image_range_orderOf, Set.mem_toFinset] at hσ; exact absurd h.1 hσ
    · rw [h.2, map_zero]

end

theorem exists_sub_mem_and_sub_mem_smul [IsGalois K L] (w : NonzeroPrime L) (r : 𝓞 L) (c : 𝓞 L) :
    ∃ x : 𝓞 L, x - r ∈ w.asIdeal ∧ ∀ σ : Gal(L/K), σ • w.asIdeal ≠ w.asIdeal → x - c ∈ σ • w.asIdeal := by
  let s : Finset (Ideal (𝓞 L)) := Finset.univ.image fun σ : Gal(L/K) => σ • w.asIdeal
  have hp : ∀ P ∈ s, Prime P := by
    intro P hP
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hP
    exact (σ • w).prime
  obtain ⟨y, hy⟩ := exists_forall_sub_mem_ideal (s := s) id (fun _ => 1) hp
    (fun _ _ _ _ h => h) (fun P => if P.1 = w.asIdeal then r else c)
  simp only [id, pow_one] at hy
  refine ⟨y, ?_, fun σ hσ => ?_⟩
  · simpa using hy w.asIdeal (Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩)
  · simpa [hσ] using hy (σ • w.asIdeal) (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩)

variable [IsGalois K L] (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)

include hv in
theorem valuation_norm_sub_norm_le (k : ℕ) (b b' : L) (hb' : ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L b' ≤ 1)
    (h : ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L (b - b') ≤ exp (-(k : ℤ))) :
    v.valuation K (Algebra.norm K b - Algebra.norm K b') ≤ exp (-(k : ℤ)) := by
  obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
  rw [← valuation_algebraMap_of_isUnramifiedIn v hv w hw, map_sub, Algebra.norm_eq_prod_automorphisms, Algebra.norm_eq_prod_automorphisms]
  have hb : ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L b ≤ 1 := fun u hu => by
    rw [← sub_add_cancel b b']
    exact (u.valuation L).map_add_le ((h u hu).trans (exp_neg_natCast_anti k.zero_le)) (hb' u hu)
  refine valuation_prod_sub_prod_le _ _ _ _ _ (fun σ _ => ?_) (fun σ _ => ?_) (fun σ _ => ?_)
  all_goals obtain ⟨u, hu, hu'⟩ := exists_valuation_gal_apply_eq (K := K) w σ
  · rw [hu']; exact hb u (hu.trans hw)
  · rw [hu']; exact hb' u (hu.trans hw)
  · rw [← map_sub, hu']; exact h u (hu.trans hw)

include hv in
theorem valuation_eq_one_of_valuation_norm (x : 𝓞 L) (hx : v.valuation K (Algebra.norm K (x : L)) = 1)
    (u : NonzeroPrime L) (hu : u.under (𝓞 K) = v) : u.valuation L (x : L) = 1 := by
  refine le_antisymm (u.valuation_le_one x) (le_of_not_gt fun hlt => ?_)
  have h0 : u.valuation L (algebraMap K L (Algebra.norm K (x : L))) = 1 := by
    rw [valuation_algebraMap_of_isUnramifiedIn v hv u hu, hx]
  have hd : (x : L) = algebraMap (𝓞 L) L x := rfl
  rw [hd, u.valuation_lt_one_iff_mem] at hlt
  have hm : (∏ σ : Gal(L/K), σ • x) ∈ u.asIdeal :=
    Ideal.prod_mem _ (Finset.mem_univ (1 : Gal(L/K))) (by rwa [one_smul])
  rw [← u.valuation_lt_one_iff_mem (K := L)] at hm
  replace hm : u.valuation L (∏ σ : Gal(L/K), σ (x : L)) < 1 := by
    simpa [coe_gal_smul, map_prod] using hm
  rw [Algebra.norm_eq_prod_automorphisms] at h0
  exact hm.ne h0

include hv in
theorem exists_valuation_norm_sub_le_exp_neg_one (a : K) (ha : v.valuation K a = 1) :
    ∃ b : L, (∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L b = 1) ∧
      v.valuation K (Algebra.norm K b - a) ≤ exp (-(1 : ℤ)) := by
  obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
  obtain ⟨φ, hφ⟩ := exists_isArithFrobAt (K := K) w
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer a ha.le
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have hnot : ∀ m : 𝓞 K, m ∉ v.asIdeal → Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) m) ≠ 0 := by
    intro m hm h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h
    exact hm (hw ▸ h)
  have hn : n ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul, ha, one_mul, v.valuation_eq_one_iff_notMem]
    exact hd
  have hq : Nat.card (𝓞 L ⧸ w.asIdeal) = Nat.card (𝓞 K ⧸ v.asIdeal) ^ w.asIdeal.inertiaDeg (𝓞 K) :=
    hw ▸ (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal).symm
  set N := Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) n)
  set D := Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) d)
  obtain ⟨r, hr0, hr⟩ := exists_prod_pow_pow_eq _ _ hq (N / D) (div_ne_zero (hnot n hn) (hnot d hd))
    (by rw [div_pow, mk_algebraMap_pow_card v w hw, mk_algebraMap_pow_card v w hw])
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨x, hx, hx'⟩ := exists_sub_mem_and_sub_mem_smul (K := K) w r' 1
  have hp := mk_prod_smul_eq_prod_pow v hv w hw φ hφ x hx'
  rw [Ideal.Quotient.eq.2 hx, hr] at hp
  have hmem : (∏ σ : Gal(L/K), σ • x) * algebraMap (𝓞 K) (𝓞 L) d - algebraMap (𝓞 K) (𝓞 L) n ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq, map_mul, hp, div_mul_cancel₀ _ (hnot d hd)]
  rw [← w.valuation_lt_one_iff_mem (K := L)] at hmem
  have hcast : algebraMap (𝓞 L) L ((∏ σ : Gal(L/K), σ • x) * algebraMap (𝓞 K) (𝓞 L) d - algebraMap (𝓞 K) (𝓞 L) n)
      = algebraMap K L ((Algebra.norm K (x : L) - a) * algebraMap (𝓞 K) K d) := by
    rw [map_sub, map_mul, map_prod, sub_mul, map_sub, map_mul, Algebra.norm_eq_prod_automorphisms, hnd,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, IsScalarTower.algebraMap_apply (𝓞 K) K L]
    rfl
  replace hmem : w.valuation L (algebraMap K L ((Algebra.norm K (x : L) - a) * algebraMap (𝓞 K) K d)) < 1 :=
    hcast ▸ hmem
  rw [valuation_algebraMap_of_isUnramifiedIn v hv w hw, map_mul, (v.valuation_eq_one_iff_notMem).2 hd, mul_one] at hmem
  have hN : v.valuation K (Algebra.norm K (x : L)) = 1 :=
    ((v.valuation K).map_eq_of_sub_lt (hmem.trans_eq ha.symm)).trans ha
  refine ⟨x, fun u hu => valuation_eq_one_of_valuation_norm v hv x hN u hu, ?_⟩
  · exact (lt_mul_exp_iff_le exp_ne_zero).1 (by rw [← exp_add, neg_add_cancel, exp_zero]; exact hmem)

include hv in
theorem exists_valuation_trace_eq_one : ∃ θ : L, (∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L θ ≤ 1) ∧
    v.valuation K (Algebra.trace K L θ) = 1 := by
  obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
  obtain ⟨φ, hφ⟩ := exists_isArithFrobAt (K := K) w
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have hq : Nat.card (𝓞 L ⧸ w.asIdeal) = Nat.card (𝓞 K ⧸ v.asIdeal) ^ w.asIdeal.inertiaDeg (𝓞 K) :=
    hw ▸ (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal).symm
  obtain ⟨r, hr⟩ := exists_sum_pow_pow_ne_zero _ _ hq
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨x, hx, hx'⟩ := exists_sub_mem_and_sub_mem_smul (K := K) w r' 0
  refine ⟨x, fun u _ => u.valuation_le_one x, ?_⟩
  rw [← valuation_algebraMap_of_isUnramifiedIn v hv w hw, trace_eq_sum_automorphisms]
  have hs := mk_sum_smul_eq_sum_pow v hv w hw φ hφ x hx'
  rw [Ideal.Quotient.eq.2 hx] at hs
  have h1 : (∑ σ : Gal(L/K), σ • x) ∉ w.asIdeal := fun h => hr (hs ▸ Ideal.Quotient.eq_zero_iff_mem.2 h)
  rw [← w.valuation_eq_one_iff_notMem (K := L), map_sum] at h1
  exact h1

include hv in
theorem exists_valuation_norm_sub_le (k : ℕ) (a : K) (ha : v.valuation K a = 1) :
    ∃ b : L, (∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L b = 1) ∧
      v.valuation K (Algebra.norm K b - a) ≤ WithZero.exp (-(k : ℤ)) := by
  induction k using Nat.twoStepInduction with
  | zero => exact (exists_valuation_norm_sub_le_exp_neg_one v hv a ha).imp fun b h => ⟨h.1, h.2.trans (exp_le_exp.2 (by simp))⟩
  | one => exact exists_valuation_norm_sub_le_exp_neg_one v hv a ha
  | more j _ ih =>
    obtain ⟨b, hb, hba⟩ := ih
    obtain ⟨θ, hθ, ht⟩ := exists_valuation_trace_eq_one (L := L) v hv
    set t := Algebra.trace K L θ
    set N := Algebra.norm K b
    have hN : v.valuation K N = 1 :=
      ((v.valuation K).map_eq_of_sub_lt ((valuation_lt_one_of_le_exp_neg j.succ_pos hba).trans_eq ha.symm)).trans ha
    set z := (a - N) / N with hzdef
    have hz : v.valuation K z ≤ exp (-((j + 1 : ℕ) : ℤ)) := by
      rw [hzdef, map_div₀, hN, div_one, Valuation.map_sub_swap]; exact hba
    set y := algebraMap K L (z / t) * θ with hydef
    have hy : ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L y ≤ exp (-((j + 1 : ℕ) : ℤ)) := by
      intro w hw
      rw [hydef, map_mul, valuation_algebraMap_of_isUnramifiedIn v hv w hw, map_div₀, ht, div_one]
      exact (mul_le_mul' hz (hθ w hw)).trans_eq (mul_one _)
    refine ⟨b * (1 + y), fun w hw => ?_, ?_⟩
    · rw [map_mul, hb w hw, one_mul, Valuation.map_one_add_of_lt _ (valuation_lt_one_of_le_exp_neg (by omega) (hy w hw))]
    · obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
      have hne : N ≠ 0 := fun h => by simp [h] at hN
      have htne : t ≠ 0 := fun h => by simp [h] at ht
      have htr : Algebra.trace K L y = z := by
        rw [hydef, ← Algebra.smul_def, map_smul, smul_eq_mul, div_mul_cancel₀ _ htne]
      have e : Algebra.norm K (b * (1 + y)) - a = N * (Algebra.norm K (1 + y) - 1 - z) := by
        rw [map_mul, hzdef]; field_simp; ring
      rw [e, map_mul, hN, one_mul, ← valuation_algebraMap_of_isUnramifiedIn v hv w hw, map_sub (algebraMap K L), map_sub (algebraMap K L),
        map_one (algebraMap K L),
        Algebra.norm_eq_prod_automorphisms, ← htr, trace_eq_sum_automorphisms]
      simp only [map_add, map_one]
      refine (valuation_prod_one_add_sub_le _ (exp (-((j + 1 : ℕ) : ℤ))) (exp_neg_natCast_anti (j + 1).zero_le) _ _ fun σ _ => ?_).trans ?_
      · obtain ⟨u, hu, hu'⟩ := exists_valuation_gal_apply_eq (K := K) w σ
        rw [hu']; exact hy u (hu.trans hw)
      · rw [← exp_add, exp_le_exp]; omega

end AlgebraicNumberTheory

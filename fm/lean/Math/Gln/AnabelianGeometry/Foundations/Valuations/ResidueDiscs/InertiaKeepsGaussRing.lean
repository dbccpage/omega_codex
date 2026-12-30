import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GoodReductionStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

section

variable {k E : Type} [Field k] [Field E] [Algebra k E] {O : ValuationSubring E} {L : Type}
  [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L] {F : Type} [Field F]
  [Algebra E F] [Algebra L F]

theorem exists_eq_sum_linearIndependent_of_mem_adjoin
    (hc : ∀ c : k, algebraMap E F (algebraMap k E c) = algebraMap L F (algebraMap k L c))
    (r : F) (hr : r ∈ Algebra.adjoin E (Set.range (algebraMap L F))) :
    ∃ (ι : Type) (b : ι → L), LinearIndependent k b ∧ ∃ (s : Finset ι) (c : ι → E),
      r = ∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i) := by
  have h1 : r ∈ Submodule.span E (Set.range (algebraMap L F)) := by
    have hr' : r ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range (algebraMap L F))) := hr
    rw [Algebra.adjoin_eq_span] at hr'
    refine Submodule.span_mono ?_ hr'
    intro x hx
    have hle : Submonoid.closure (Set.range (algebraMap L F)) ≤
        MonoidHom.mrange (algebraMap L F).toMonoidHom :=
      Submonoid.closure_le.2 (by rintro _ ⟨y, rfl⟩; exact ⟨y, rfl⟩)
    obtain ⟨y, rfl⟩ := hle hx
    exact ⟨y, rfl⟩
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 h1
  let a : Fin n → L := fun i => (g i).2.choose
  have ha : ∀ i, algebraMap L F (a i) = (g i : F) := fun i => (g i).2.choose_spec
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent k (Set.range a)
  letI : Fintype b := ((Set.finite_range a).subset hbT).fintype
  have hmem : ∀ i, ∃ lam : b → k, ∑ j, lam j • (j : L) = a i := by
    intro i
    have : a i ∈ Submodule.span k (Set.range ((↑) : b → L)) := by
      rw [Subtype.range_coe, hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun k).1 this
  choose lam hlam using hmem
  refine ⟨b, (↑), hli, Finset.univ, fun j => ∑ i, f i * algebraMap k E (lam i j), ?_⟩
  rw [← hfg]
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← ha i, ← hlam i, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← hc]
  ring

theorem goodRed_valuation_algebraMap_lt_one (G : GoodRed E O F L) (e : E) (he : O.valuation e < 1) :
    G.A.valuation (algebraMap E F e) < 1 := by
  by_cases h0 : e = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  have hA : algebraMap E F e ∈ G.A := (G.int_iff e).2 ((O.valuation_le_one_iff e).1 he.le)
  by_contra hc
  have h1 : G.A.valuation (algebraMap E F e) = 1 :=
    le_antisymm ((G.A.valuation_le_one_iff _).2 hA) (not_lt.1 hc)
  have h2 : algebraMap E F e⁻¹ ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h3 := (O.valuation_le_one_iff _).2 ((G.int_iff _).1 h2)
  rw [map_inv₀] at h3
  have h4 : O.valuation e ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  exact absurd ((inv_le_one₀ (zero_lt_iff.2 h4)).1 h3) (not_le.2 he)

theorem valuation_lt_one_of_goodRed_valuation_lt_one (G : GoodRed E O F L) (e : E) (he : O.valuation e ≤ 1)
    (h : G.A.valuation (algebraMap E F e) < 1) : O.valuation e < 1 := by
  by_contra hc
  have h1 : O.valuation e = 1 := le_antisymm he (not_lt.1 hc)
  have h0 : e ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have h2 : e⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have h3 := (G.A.valuation_le_one_iff _).2 ((G.int_iff _).2 h2)
  rw [map_inv₀, map_inv₀] at h3
  have h4 : G.A.valuation (algebraMap E F e) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)
  exact absurd ((inv_le_one₀ (zero_lt_iff.2 h4)).1 h3) (not_le.2 h)

def HasGaussBasis (G : GoodRed E O F L) : Prop :=
  ∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → E),
    (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O

theorem sum_algebraMap_mul_div_algebraMap {ι : Type} (b : ι → L) (s : Finset ι) (c : ι → E) (e : E) :
    (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) / algebraMap E F e =
      ∑ i ∈ s, algebraMap E F (c i / e) * algebraMap L F (b i) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_div₀]; ring

theorem exists_unit_coeff_of_gaussRing_unit (G : GoodRed E O F L) (hB : HasGaussBasis (k := k) G) {ι : Type}
    (b : ι → L) (hb : LinearIndependent k b) (s : Finset ι) (c : ι → E)
    (hr : (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) ∈ G.A)
    (h1 : G.A.valuation (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) = 1) :
    ∃ j ∈ s, O.valuation (c j) = 1 := by
  have hcO := (hB ι b hb s c).1 hr
  by_contra hno
  push Not at hno
  have hlt : ∀ i ∈ s, O.valuation (c i) < 1 := fun i hi =>
    lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hcO i hi)) (hno i hi)
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero] at h1; exact zero_ne_one h1
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => O.valuation (c i)) hs
  by_cases hj0 : c j = 0
  · have hz : ∀ i ∈ s, c i = 0 := fun i hi => by
      have := hmax i hi; rw [hj0, map_zero] at this
      exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, map_zero, zero_mul]), map_zero] at h1
    exact zero_ne_one h1
  have hd : ∀ i ∈ s, c i / c j ∈ O := fun i hi => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax i hi) zero_le
  have hsum := (hB ι b hb s (fun i => c i / c j)).2 hd
  have he : (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) =
      algebraMap E F (c j) * ∑ i ∈ s, algebraMap E F (c i / c j) * algebraMap L F (b i) := by
    rw [← sum_algebraMap_mul_div_algebraMap, mul_div_cancel₀ _ ((map_ne_zero _).2 hj0)]
  rw [he, map_mul] at h1
  have h2 := (G.A.valuation_le_one_iff _).2 hsum
  have h3 := goodRed_valuation_algebraMap_lt_one G (c j) (hlt j hj)
  have : G.A.valuation (algebraMap E F (c j)) *
      G.A.valuation (∑ i ∈ s, algebraMap E F (c i / c j) * algebraMap L F (b i)) < 1 :=
    mul_lt_one_of_lt_of_le h3 h2
  rw [h1] at this; exact lt_irrefl _ this

theorem gaussRing_unit_sum_of_unit_coeff (G : GoodRed E O F L) (hB : HasGaussBasis (k := k) G) (hO : O ≠ ⊤)
    {ι : Type} (b : ι → L) (hb : LinearIndependent k b) (s : Finset ι) (c : ι → E)
    (hc : ∀ i ∈ s, c i ∈ O) (hj : ∃ j ∈ s, O.valuation (c j) = 1) :
    G.A.valuation (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) = 1 := by
  set r := ∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i) with hrdef
  have hr : r ∈ G.A := (hB ι b hb s c).2 hc
  by_contra hne
  have hlt : G.A.valuation r < 1 := lt_of_le_of_ne ((G.A.valuation_le_one_iff _).2 hr) hne
  obtain ⟨e, he0, heO, hle⟩ : ∃ e : E, e ≠ 0 ∧ O.valuation e < 1 ∧
      G.A.valuation r ≤ G.A.valuation (algebraMap E F e) := by
    by_cases hr0 : r = 0
    · obtain ⟨y, hy⟩ : ∃ y : E, y ∉ O := by
        by_contra hcon; push Not at hcon; exact hO (eq_top_iff.2 fun y _ => hcon y)
      have hy0 : y ≠ 0 := fun h => hy (h ▸ O.zero_mem)
      refine ⟨y⁻¹, inv_ne_zero hy0, ?_, by rw [hr0, map_zero]; exact zero_le⟩
      have : 1 < O.valuation y := by
        by_contra hc'; push Not at hc'; exact hy ((O.valuation_le_one_iff y).1 hc')
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ this
    · obtain ⟨e, he⟩ := G.val_surj r
      have he0 : e ≠ 0 := by
        intro h; rw [h, map_zero, map_zero] at he
        exact hr0 ((Valuation.zero_iff _).1 he)
      refine ⟨e, he0, valuation_lt_one_of_goodRed_valuation_lt_one G e ?_ (he ▸ hlt), he.le⟩
      by_contra hc'; push Not at hc'
      have h4 := goodRed_valuation_algebraMap_lt_one G e⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc')
      rw [map_inv₀, map_inv₀] at h4
      have h6 : G.A.valuation (algebraMap E F e) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 he0)
      have h7 : 1 < G.A.valuation (algebraMap E F e) := (inv_lt_one₀ (zero_lt_iff.2 h6)).1 h4
      rw [← he] at h7
      exact absurd hlt (not_lt.2 h7.le)
  have hdiv : r / algebraMap E F e ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  rw [hrdef, sum_algebraMap_mul_div_algebraMap] at hdiv
  obtain ⟨j, hjs, hj1⟩ := hj
  have h1 := (hB ι b hb s _).1 hdiv j hjs
  rw [← O.valuation_le_one_iff, map_div₀, hj1] at h1
  have h2 : O.valuation e ≠ 0 := (Valuation.ne_zero_iff _).2 he0
  rw [one_div, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
  exact absurd h1 (not_le.2 heO)

theorem map_sum_algebraMap_mul_algebraMap (σ : F ≃+* F) (ρ : E ≃+* E)
    (hσL : ∀ a : L, σ (algebraMap L F a) = algebraMap L F a)
    (hσE : ∀ x : E, σ (algebraMap E F x) = algebraMap E F (ρ x)) {ι : Type} (b : ι → L)
    (s : Finset ι) (c : ι → E) :
    σ (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) =
      ∑ i ∈ s, algebraMap E F (ρ (c i)) * algebraMap L F (b i) := by
  simp [map_sum, map_mul, hσL, hσE]

theorem valuation_eq_one_of_mem_of_inv_mem_constants (x : E) (h0 : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff _).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at a2
  exact le_antisymm a1 a2

variable (G : GoodRed E O F L)
  (hc : ∀ c : k, algebraMap E F (algebraMap k E c) = algebraMap L F (algebraMap k L c))
  (hB : HasGaussBasis (k := k) G) (hO : O ≠ ⊤) (σ : F ≃+* F) (ρ : E ≃+* E)
  (hσL : ∀ a : L, σ (algebraMap L F a) = algebraMap L F a)
  (hσE : ∀ x : E, σ (algebraMap E F x) = algebraMap E F (ρ x)) (hρO : ∀ x : E, x ∈ O ↔ ρ x ∈ O)

include hc hB hσL hσE hρO in
theorem aut_mem_gaussRing_of_mem_adjoin (r : F) (hrR : r ∈ Algebra.adjoin E (Set.range (algebraMap L F)))
    (hr : r ∈ G.A) : σ r ∈ G.A := by
  obtain ⟨ι, b, hb, s, c, rfl⟩ := exists_eq_sum_linearIndependent_of_mem_adjoin hc r hrR
  rw [map_sum_algebraMap_mul_algebraMap σ ρ hσL hσE]
  exact (hB ι b hb s _).2 fun i hi => (hρO _).1 ((hB ι b hb s c).1 hr i hi)

include hc hB hO hσL hσE hρO in
theorem gauss_valuation_aut_eq_one (r : F) (hrR : r ∈ Algebra.adjoin E (Set.range (algebraMap L F)))
    (hr : r ∈ G.A) (h1 : G.A.valuation r = 1) : G.A.valuation (σ r) = 1 := by
  obtain ⟨ι, b, hb, s, c, rfl⟩ := exists_eq_sum_linearIndependent_of_mem_adjoin hc r hrR
  obtain ⟨j, hj, hj1⟩ := exists_unit_coeff_of_gaussRing_unit G hB b hb s c hr h1
  rw [map_sum_algebraMap_mul_algebraMap σ ρ hσL hσE]
  have hcO := (hB ι b hb s c).1 hr
  refine gaussRing_unit_sum_of_unit_coeff G hB hO b hb s _ (fun i hi => (hρO _).1 (hcO i hi)) ⟨j, hj, ?_⟩
  have hc0 : c j ≠ 0 := by intro h; rw [h, map_zero] at hj1; exact zero_ne_one hj1
  refine valuation_eq_one_of_mem_of_inv_mem_constants _ ((map_ne_zero ρ).2 hc0) ((hρO _).1 (hcO j hj)) ?_
  rw [← map_inv₀]
  refine (hρO _).1 ?_
  rw [← O.valuation_le_one_iff, map_inv₀, hj1, inv_one]

include hc hB hσL hσE in
theorem gauss_valuation_aut_sub_lt_one (hρr : ∀ x ∈ O, O.valuation (ρ x - x) < 1) (r : F)
    (hrR : r ∈ Algebra.adjoin E (Set.range (algebraMap L F))) (hr : r ∈ G.A) :
    G.A.valuation (σ r - r) < 1 := by
  obtain ⟨ι, b, hb, s, c, rfl⟩ := exists_eq_sum_linearIndependent_of_mem_adjoin hc r hrR
  have hcO := (hB ι b hb s c).1 hr
  have e : σ (∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i)) -
      ∑ i ∈ s, algebraMap E F (c i) * algebraMap L F (b i) =
      ∑ i ∈ s, algebraMap E F (ρ (c i) - c i) * algebraMap L F (b i) := by
    rw [map_sum_algebraMap_mul_algebraMap σ ρ hσL hσE, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, sub_mul]
  rw [e]
  have hd : ∀ i ∈ s, ρ (c i) - c i ∈ O := fun i hi =>
    (O.valuation_le_one_iff _).1 (hρr _ (hcO i hi)).le
  have hA := (hB ι b hb s _).2 hd
  refine lt_of_le_of_ne ((G.A.valuation_le_one_iff _).2 hA) fun h1 => ?_
  obtain ⟨j, hj, hj1⟩ := exists_unit_coeff_of_gaussRing_unit G hB b hb s _ hA h1
  exact absurd hj1 (ne_of_lt (hρr _ (hcO j hj)))

omit [Algebra k E] [Algebra k L] in
theorem exists_eq_div_gaussRing_unit (htop : IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤)
    (f : F) : ∃ p ∈ Algebra.adjoin E (Set.range (algebraMap L F)),
      ∃ q ∈ Algebra.adjoin E (Set.range (algebraMap L F)),
        q ∈ G.A ∧ G.A.valuation q = 1 ∧ f = p / q := by
  have hf : f ∈ IntermediateField.adjoin E (Set.range (algebraMap L F)) :=
    htop ▸ IntermediateField.mem_top
  obtain ⟨p0, hp0, q0, hq0, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  by_cases hz : q0 = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, G.A.one_mem, map_one _, ?_⟩
    rw [hz]; simp
  obtain ⟨c, hc⟩ := G.val_surj q0
  have hc0 : algebraMap E F c ≠ 0 := by
    intro h; rw [h, map_zero] at hc; exact hz ((Valuation.zero_iff _).1 hc)
  have hv0 : G.A.valuation (algebraMap E F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hq1 : G.A.valuation (algebraMap E F c⁻¹ * q0) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, hc, inv_mul_cancel₀ hv0]
  refine ⟨algebraMap E F c⁻¹ * p0, Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hp0,
    algebraMap E F c⁻¹ * q0, Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hq0,
    (G.A.valuation_le_one_iff _).1 hq1.le, hq1, ?_⟩
  rw [mul_div_mul_left _ _ (by rw [map_inv₀]; exact inv_ne_zero hc0)]

include hc hB hO hσL hσE hρO in
theorem map_mem_gaussRing (htop : IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤)
    (f : F) (hf : f ∈ G.A) : σ f ∈ G.A := by
  obtain ⟨p, hp, q, hq, hqA, hq1, rfl⟩ := exists_eq_div_gaussRing_unit G htop f
  have hq0 : q ≠ 0 := by intro h; rw [h, map_zero] at hq1; exact zero_ne_one hq1
  have hpA : p ∈ G.A := by
    have : p = p / q * q := by field_simp
    rw [this]; exact G.A.mul_mem _ _ hf hqA
  rw [map_div₀, ← G.A.valuation_le_one_iff, map_div₀,
    gauss_valuation_aut_eq_one G hc hB hO σ ρ hσL hσE hρO q hq hqA hq1, div_one]
  exact (G.A.valuation_le_one_iff _).2 (aut_mem_gaussRing_of_mem_adjoin G hc hB σ ρ hσL hσE hρO p hp hpA)

include hc hB hO hσL hσE hρO in
theorem gaussRing_valuation_map_sub_lt_one (htop : IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤)
    (hρr : ∀ x ∈ O, O.valuation (ρ x - x) < 1) (f : F) (hf : f ∈ G.A) :
    G.A.valuation (σ f - f) < 1 := by
  obtain ⟨p, hp, q, hq, hqA, hq1, rfl⟩ := exists_eq_div_gaussRing_unit G htop f
  have hq0 : q ≠ 0 := by intro h; rw [h, map_zero] at hq1; exact zero_ne_one hq1
  have hsq1 := gauss_valuation_aut_eq_one G hc hB hO σ ρ hσL hσE hρO q hq hqA hq1
  have hsq0 : σ q ≠ 0 := by intro h; rw [h, map_zero] at hsq1; exact zero_ne_one hsq1
  have hpA : p ∈ G.A := by
    have : p = p / q * q := by field_simp
    rw [this]; exact G.A.mul_mem _ _ hf hqA
  have e : σ (p / q) - p / q = ((σ p - p) * q + -(p * (σ q - q))) / (σ q * q) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, Valuation.map_mul G.A.valuation (σ q) q, hsq1, hq1, mul_one, div_one]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul, hq1, mul_one]; exact gauss_valuation_aut_sub_lt_one G hc hB σ ρ hσL hσE hρr p hp hpA
  · rw [Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' ((G.A.valuation_le_one_iff _).2 hpA)).trans_lt
      (gauss_valuation_aut_sub_lt_one G hc hB σ ρ hσL hσE hρr q hq hqA)

include hc hB hO in
theorem redAt_push_of_redAt (htop : IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤)
    (τ : ConstantPreservingAut₃ E F) (ρ' : E ≃+* E) (hτL : ∀ a : L, τ.σ (algebraMap L F a) = algebraMap L F a)
    (hτE : ∀ x : E, τ.σ (algebraMap E F x) = algebraMap E F (ρ' x))
    (hρO' : ∀ x : E, x ∈ O ↔ ρ' x ∈ O) (hρr' : ∀ x ∈ O, O.valuation (ρ' x - x) < 1)
    (P : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) L) (h : G.RedAt P W) :
    G.RedAt (HPlace.push τ P) W := by
  obtain ⟨f, hfA, hfV, hred⟩ := h
  have h1 := map_mem_gaussRing G hc hB hO τ.σ ρ' hτL hτE hρO' htop f hfA
  refine ⟨τ.σ f, h1, fun V' hV' => ?_, ?_⟩
  · have hne : HPlace.push τ.inv V' ≠ P := fun h => hV' (by rw [← h, HPlace.push_inv])
    have := hfV _ hne
    change f ∈ V'.1.comap τ.inv.σ.symm.toRingHom at this
    rw [ValuationSubring.mem_comap] at this
    simpa [ConstantPreservingAut₃.inv] using this
  · have hres := gaussRing_valuation_map_sub_lt_one G hc hB hO τ.σ ρ' hτL hτE hρO' htop hρr' f hfA
    have e : G.red (τ.σ f) = G.red f := by
      rw [Defs_red_mem G h1, Defs_red_mem G hfA, ← sub_eq_zero, ← map_sub]
      exact (G.res_eq_zero _).2 hres
    rw [e]; exact hred

end

theorem inertiaPreservesReduction_holds : InertiaPreservesReduction := by
  intro k E _ _ _ O L _ _ _ F _ _ _ hset hc htop G hres hB σ ρ hσL hσE hρO hρr
  have hO : O ≠ ⊤ := hset.2.1
  have hσL' : ∀ a : L, σ.σ.symm (algebraMap L F a) = algebraMap L F a := fun a => by
    rw [RingEquiv.symm_apply_eq, hσL]
  have hσE' : ∀ x : E, σ.σ.symm (algebraMap E F x) = algebraMap E F (ρ.symm x) := fun x => by
    rw [RingEquiv.symm_apply_eq, hσE, RingEquiv.apply_symm_apply]
  have hρO' : ∀ x : E, x ∈ O ↔ ρ.symm x ∈ O := fun x => by
    rw [hρO (ρ.symm x), RingEquiv.apply_symm_apply]
  have hρr' : ∀ x ∈ O, O.valuation (ρ.symm x - x) < 1 := fun x hx => by
    have := hρr (ρ.symm x) ((hρO' x).1 hx)
    rw [RingEquiv.apply_symm_apply] at this
    rw [Valuation.map_sub_swap]; exact this
  refine ⟨fun f => ⟨map_mem_gaussRing G hc hB hO σ.σ ρ hσL hσE hρO htop f, fun h => ?_⟩,
    fun f hf => gaussRing_valuation_map_sub_lt_one G hc hB hO σ.σ ρ hσL hσE hρO htop hρr f hf,
    fun P W => ⟨fun h => ?_, redAt_push_of_redAt G hc hB hO htop σ ρ hσL hσE hρO hρr P W⟩⟩
  · have := map_mem_gaussRing G hc hB hO σ.σ.symm ρ.symm hσL' hσE' hρO' htop _ h
    simpa using this
  · have := redAt_push_of_redAt G hc hB hO htop σ.inv ρ.symm hσL' hσE' hρO' hρr' _ W h
    rwa [HPlace.inv_push] at this

end FrobeniusTraceConstantExtension
end G
end PadicSections

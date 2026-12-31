import Gln.AnabelianGeometry.PadicSection.Excision.Defs
import Gln.AnabelianGeometry.PadicSection.Excision.Newton

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.Cartan
open Polynomial Set
open scoped NNReal IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] {t θ f : Ω} {r : ℝ≥0} {d : ℕ}

theorem eq_of_norm_mul_zpow_eq (hr : IsIrrationalRadius p r) {a b : ℚ_[p]} (hb : b ≠ 0) {i j : ℤ}
    (h : ‖a‖₊ * r ^ i = ‖b‖₊ * r ^ j) : i = j := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hb, zpow_ne_zero j hr.1] at h
  wlog hij : j ≤ i generalizing a b i j
  · exact (this ha h.symm hb (not_le.1 hij).le).symm
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  by_contra hn
  refine hr.2 n (-(b / a).valuation) (by simpa using hn) ?_
  have : ‖b / a‖₊ = (p : ℝ≥0) ^ (-(b / a).valuation) :=
    NNReal.eq (by simpa using Padic.norm_eq_zpow_neg_valuation (div_ne_zero hb ha))
  rw [← this, nnnorm_div, eq_div_iff (nnnorm_ne_zero_iff.2 ha)]
  refine mul_right_cancel₀ (zpow_ne_zero j hr.1) ?_
  rw [← h, zpow_add₀ hr.1, zpow_natCast]
  ring

theorem exists_dominant (hr : IsIrrationalRadius p r) (t : Ω) {ι : Type} {s : Finset ι} {e : ι → ℤ}
    (he : InjOn e s) {c : ι → ℚ_[p]} {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) :
    ∃ k, ∀ v : Extension p Ω, v.1 t = r → ‖c i‖₊ * r ^ e i ≤ v.1 (c k • t ^ e k) ∧
      v.1 (∑ j ∈ s, c j • t ^ e j - c k • t ^ e k) < v.1 (c k • t ^ e k) := by
  classical
  obtain ⟨k, hk, max⟩ := s.exists_max_image (fun j => ‖c j‖₊ * r ^ e j) ⟨i, hi⟩
  have h0 := ((mul_pos (nnnorm_pos.2 hc) (zpow_pos hr.1.pos _)).trans_le (max i hi)).ne'
  refine ⟨k, fun v hv => ?_⟩
  have term (j) : v.1 (c j • t ^ e j) = ‖c j‖₊ * r ^ e j := by rw [map_padic_smul, map_zpow₀, hv]
  rw [term, ← Finset.sum_erase_eq_sub hk]
  refine ⟨max i hi, v.1.map_sum_lt h0 fun j hj => ?_⟩
  obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj
  exact (term j).trans_lt ((max j hj).lt_of_ne fun h => ne (he hj hk
    (eq_of_norm_mul_zpow_eq hr (nnnorm_ne_zero_iff.1 (left_ne_zero_of_mul h0)) h)))

theorem term_le_sum (hr : IsIrrationalRadius p r) {v : Extension p Ω} (hv : v.1 t = r) {ι : Type}
    {s : Finset ι} {e : ι → ℤ} (he : InjOn e s) (c : ι → ℚ_[p]) {i : ι} (hi : i ∈ s) :
    ‖c i‖₊ * r ^ e i ≤ v.1 (∑ j ∈ s, c j • t ^ e j) := by
  by_cases hc : c i = 0
  · simp [hc]
  obtain ⟨k, hk⟩ := exists_dominant hr t he hi hc
  exact (hk v hv).1.trans (v.1.map_eq_of_sub_lt (hk v hv).2).ge

theorem exists_dominant_aeval (hr : IsIrrationalRadius p r) (t : Ω) {P : Polynomial ℚ_[p]} (hP : P ≠ 0) :
    ∃ (c : ℚ_[p]) (k : ℤ), ∀ v : Extension p Ω, v.1 t = r →
      v.1 (aeval t P - c • t ^ k) < v.1 (c • t ^ k) := by
  obtain ⟨k, hk⟩ := exists_dominant hr t (e := (Nat.cast : ℕ → ℤ)) (c := P.coeff)
    Nat.cast_injective.injOn (Finset.self_mem_range_succ P.natDegree) (leadingCoeff_ne_zero.2 hP)
  exact ⟨P.coeff k, k, fun v hv => by simpa only [aeval_eq_sum_range, zpow_natCast] using (hk v hv).2⟩

theorem transcendental_of_irrational (hr : IsIrrationalRadius p r) {v : Extension p Ω}
    (hv : v.1 t = r) : Transcendental ℚ_[p] t := by
  rintro ⟨P, hP, h⟩
  obtain ⟨c, k, hk⟩ := exists_dominant_aeval hr t hP
  simpa [h] using hk v hv

variable (t θ d) in
def laurentMonomial (q : ℤ × Fin d) : Ω := t ^ q.1 * θ ^ q.2.1

theorem exists_coeff_bound (hr : IsIrrationalRadius p r) {v₀ : Extension p Ω} (h₀ : v₀.1 t = r)
    {L : IntermediateField ℚ_[p] Ω} [IsGalois L Ω] (ht : t ∈ L) (hd : (minpoly L θ).natDegree = d) :
    ∃ M ≥ 1, ∀ (s : Finset (ℤ × Fin d)) (c : ℤ × Fin d → ℚ_[p]) (C : ℝ≥0),
      (∀ v : Extension p Ω, v.1 t = r → v.1 (∑ q ∈ s, c q • laurentMonomial t θ d q) ≤ C) →
      ∀ q ∈ s, ‖c q‖₊ * r ^ q.1 ≤ M * C := by
  classical
  let R := (minpoly L θ).rootSet Ω
  obtain ⟨M, hM, le⟩ := (finite_range fun a : R × Fin d =>
    v₀.1 ((Lagrange.basis Finset.univ ((↑) : R → Ω) a.1).coeff a.2)).bddAbove.exists_ge 1
  refine ⟨M, hM, fun s c C hC q hq => ?_⟩
  let P : Polynomial Ω := ∑ a ∈ s, monomial a.2 (c a • t ^ a.1)
  have deg : P.degree < (Finset.univ : Finset R).card := by
    rw [Finset.card_univ, card_rootSet_eq_natDegree (IsGalois.separable L θ) (IsGalois.splits L θ), hd]
    exact mem_degreeLT.1 (sum_mem fun a _ => monomial_coe_mem_degreeLT _ _)
  have value (y : R) : v₀.1 (P.eval y.1) ≤ C := by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
      (mem_rootSet.1 y.2).2
    let τ := σ.restrictScalars ℚ_[p]
    have τt : τ t = t := σ.commutes ⟨t, ht⟩
    have τθ : τ θ = y := hσ
    have := hC ⟨v₀.1.comap (τ : Ω →+* Ω), fun a => by simpa using v₀.2 a⟩ (by simpa [τt] using h₀)
    simpa [P, eval_finsetSum, laurentMonomial, τt, τθ] using this
  refine (term_le_sum hr h₀ (s := {a ∈ s | a.2 = q.2}) (e := Prod.fst)
    (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))
    c (Finset.mem_filter.2 ⟨hq, rfl⟩)).trans ?_
  have : ∑ a ∈ s with a.2 = q.2, c a • t ^ a.1 = P.coeff q.2 := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_filter, Fin.val_inj]
  rw [this, Lagrange.eq_interpolate Subtype.val_injective.injOn deg, Lagrange.interpolate_apply,
    finsetSum_coeff, mul_comm]
  exact v₀.1.map_sum_le fun y _ => by rw [coeff_C_mul]; exact map_mul_le (value y) (le _ ⟨(y, q.2), rfl⟩)

variable (p t θ d) in
def strip (I : Set ℤ) : Submodule ℚ_[p] Ω := .span ℚ_[p] (laurentMonomial t θ d '' (Prod.fst ⁻¹' I))

theorem strip_mono {I J : Set ℤ} (h : I ⊆ J) : strip p t θ d I ≤ strip p t θ d J :=
  Submodule.span_mono (image_mono (preimage_mono h))

theorem mem_strip_of_le {i j : ℤ} (hf : f ∈ strip p t θ d (Iic i)) (h : i ≤ j) :
    f ∈ strip p t θ d (Iic j) := strip_mono (Iic_subset_Iic.2 h) hf

theorem monomial_mem_strip {I : Set ℤ} {i : ℤ} {j : ℕ} (hi : i ∈ I) (hj : j < d) :
    t ^ i * θ ^ j ∈ strip p t θ d I := Submodule.subset_span ⟨(i, ⟨j, hj⟩), hi, rfl⟩

theorem pow_mem_strip {j : ℕ} (hj : j < d) : θ ^ j ∈ strip p t θ d (Iic 0) := by
  simpa using monomial_mem_strip (p := p) (t := t) (θ := θ) (self_mem_Iic (a := 0)) hj

theorem strip_fg {I : Set ℤ} (h : I.Finite) : (strip p t θ d I).FG :=
  Submodule.fg_span (.image _ (by rw [← prod_univ]; exact h.prod finite_univ))

theorem mul_mem_of_mem_strip {I : Set ℤ} {N : Submodule ℚ_[p] Ω} {g : Ω} (hg : g ∈ strip p t θ d I)
    (h : ∀ i ∈ I, ∀ j < d, f * (t ^ i * θ ^ j) ∈ N) : f * g ∈ N :=
  (Submodule.span_le (p := N.comap (LinearMap.mulLeft ℚ_[p] f))).2
    (image_subset_iff.2 fun q hq => h q.1 hq q.2 q.2.2) hg

theorem zpow_mul_mem_strip (ht : t ≠ 0) (k : ℤ) {i : ℤ} (hf : f ∈ strip p t θ d (Iic i)) :
    t ^ k * f ∈ strip p t θ d (Iic (k + i)) :=
  mul_mem_of_mem_strip hf fun a ha j hj => by
    rw [← mul_assoc, ← zpow_add₀ ht]
    exact monomial_mem_strip (by simpa using ha) hj

variable (p t θ d) in
def laurentRing : Subalgebra ℚ_[p] Ω where
  carrier := {f | ∃ N, ∀ i, ∀ g ∈ strip p t θ d (Iic i), f * g ∈ strip p t θ d (Iic (N + i))}
  algebraMap_mem' c := ⟨0, fun i g hg => by
    rw [zero_add, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hg⟩
  mul_mem' := fun ⟨M, hM⟩ ⟨N, hN⟩ => ⟨M + N, fun i g hg => by
    rw [mul_assoc, add_assoc]; exact hM _ _ (hN _ _ hg)⟩
  add_mem' := fun ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun i g hg => by
    rw [add_mul]
    exact add_mem (mem_strip_of_le (hM _ _ hg) (by omega)) (mem_strip_of_le (hN _ _ hg) (by omega))⟩

theorem zpow_mem_laurentRing (ht : t ≠ 0) (k : ℤ) : t ^ k ∈ laurentRing p t θ d :=
  ⟨k, fun _ _ => zpow_mul_mem_strip ht k⟩

theorem exists_mul_strip_le {G : Submodule ℚ_[p] Ω} (hG : G.FG)
    (le : G ≤ (laurentRing p t θ d).toSubmodule) :
    ∃ N, G * strip p t θ d (Iic 0) ≤ strip p t θ d (Iic N) := by
  induction G, hG using Submodule.fg_induction with
  | singleton f =>
    obtain ⟨N, hN⟩ := le (Submodule.mem_span_singleton_self f)
    refine ⟨N + 0, fun _ h => ?_⟩
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_span_singleton_mul.1 h
    exact hN 0 g hg
  | sup G G' _ _ ih ih' =>
    obtain ⟨M, hM⟩ := ih (le_sup_left.trans le)
    obtain ⟨N, hN⟩ := ih' (le_sup_right.trans le)
    exact ⟨max M N, (Submodule.sup_mul ..).trans_le (sup_le
      (hM.trans (strip_mono (by simp))) (hN.trans (strip_mono (by simp))))⟩

section Equation
variable {a : Fin d → Algebra.adjoin ℚ_[p] {t}} (eq : θ ^ d = ∑ j, (a j).1 * θ ^ j.1)
include eq

theorem mem_laurentRing (ht : t ≠ 0) : θ ∈ laurentRing p t θ d := by
  have le : Algebra.adjoin ℚ_[p] {t} ≤ laurentRing p t θ d :=
    Algebra.adjoin_singleton_le (by simpa using zpow_mem_laurentRing (p := p) (θ := θ) (d := d) ht 1)
  choose N hN using fun j => le (a j).2
  obtain ⟨M, hM, hNM⟩ := (finite_range N).bddAbove.exists_ge 0
  refine ⟨M, fun i g hg => mul_mem_of_mem_strip hg fun k (hk : k ≤ i) j hj => ?_⟩
  rw [mul_left_comm, ← pow_succ']
  refine mem_strip_of_le (zpow_mul_mem_strip ht k (i := M) ?_) (by omega)
  obtain h | h := (Nat.add_one_le_of_lt hj).lt_or_eq
  · exact mem_strip_of_le (pow_mem_strip h) hM
  · rw [h, eq]
    exact sum_mem fun j _ =>
      mem_strip_of_le (hN j _ _ (pow_mem_strip j.2)) (by simpa using hNM _ ⟨j, rfl⟩)

theorem exists_growth (r : ℝ≥0) :
    ∃ m : ℕ, ∀ (v : Extension p Ω) (H : ℝ≥0), 1 ≤ H → v.1 t ≤ r * H → v.1 θ ≤ (2 * H) ^ m := by
  have one {H : ℝ≥0} (h : 1 ≤ H) : 1 ≤ 2 * H := one_le_mul one_le_two h
  have const (c : ℝ≥0) : ∃ m : ℕ, ∀ H ≥ 1, c * H ≤ (2 * H) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c one_lt_two
    exact ⟨m + 1, fun H hH => (mul_le_mul' (hm.le.trans (pow_le_pow_right' one_le_two m.le_succ))
      (le_self_pow hH m.succ_ne_zero)).trans (mul_pow ..).ge⟩
  have poly {f : Ω} (hf : f ∈ Algebra.adjoin ℚ_[p] {t}) :
      ∃ m : ℕ, ∀ (v : Extension p Ω) (H : ℝ≥0), 1 ≤ H → v.1 t ≤ r * H → v.1 f ≤ (2 * H) ^ m := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact (const r).imp fun m hm v H hH h => hf ▸ h.trans (hm H hH)
    | algebraMap c =>
      exact (const ‖c‖₊).imp fun m hm v H hH _ =>
        (v.2 c).trans_le ((le_mul_of_one_le_right' hH).trans (hm H hH))
    | add f g _ _ hf hg =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hf, hg
      exact ⟨m + n, fun v H hH h => v.1.map_add_le
        ((hm v H hH h).trans (pow_le_pow_right' (one hH) le_self_add))
        ((hn v H hH h).trans (pow_le_pow_right' (one hH) le_add_self))⟩
    | mul f g _ _ hf hg =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hf, hg
      exact ⟨m + n, fun v H hH h => (map_mul_le (hm v H hH h) (hn v H hH h)).trans (pow_add ..).ge⟩
  choose m hm using fun j => poly (a j).2
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine ⟨M, fun v H hH h => not_lt.1 fun lt => (congrArg v.1 eq).not_gt ?_⟩
  have h1 := (one_le_pow₀ (one hH)).trans lt.le
  have h0 := zero_lt_one.trans_le h1
  rw [map_pow]
  refine v.1.map_sum_lt (pow_pos h0 d).ne' fun j _ => lt_of_lt_of_le ?_
    (pow_le_pow_right' h1 (Nat.add_one_le_of_lt j.2))
  rw [map_mul, map_pow, pow_succ']
  exact mul_lt_mul_of_pos_right
    (((hm j v H hH h).trans (pow_le_pow_right' (one hH) (hM j))).trans_lt lt) (pow_pos h0 _)

theorem exists_monomial_bound (hr : r ≠ 0) : ∃ m : ℕ, ∀ (v : Extension p Ω) (q : ℤ × Fin d),
    0 ≤ q.1 ∧ v.1 t ≤ r ∨ q.1 < -m ∧ r ≤ v.1 t → v.1 (laurentMonomial t θ d q) ≤ r ^ q.1 * 2 ^ m := by
  obtain ⟨m, hm⟩ := exists_growth eq r
  refine ⟨m * d, fun v q => ?_⟩
  have key {H : ℝ≥0} (hH : 1 ≤ H) (h : v.1 t ≤ r * H) : v.1 (θ ^ q.2.1) ≤ (2 * H) ^ (m * d) := by
    rw [map_pow, pow_mul]
    exact (pow_le_pow_left' (hm v H hH h) _).trans
      (pow_le_pow_right' (one_le_pow₀ (one_le_mul one_le_two hH)) q.2.2.le)
  generalize m * d = n at key
  rintro (⟨hq, ht⟩ | ⟨hq, ht⟩)
  · exact map_mul_le ((map_zpow₀ ..).trans_le (zpow_le_zpow_left₀ hq (v.1 t).2 ht))
      (by simpa using key le_rfl (by simpa using ht))
  · obtain ⟨H, hH, h⟩ : ∃ H, 1 ≤ H ∧ v.1 t = r * H :=
      ⟨_, (one_le_div hr.pos).2 ht, (mul_div_cancel₀ _ hr).symm⟩
    refine (map_mul_le le_rfl (key hH h.le)).trans ?_
    rw [map_zpow₀, h, mul_zpow, mul_pow, mul_mul_mul_comm, ← zpow_natCast H,
      ← zpow_add₀ (zero_lt_one.trans_le hH).ne']
    exact mul_le_of_le_one_right' (zpow_le_one_of_nonpos₀ hH (by omega))

theorem nonempty_splitting (hr : IsIrrationalRadius p r) {v₀ : Extension p Ω} (h₀ : v₀.1 t = r)
    {L : IntermediateField ℚ_[p] Ω} [IsGalois L Ω] (ht : t ∈ L) (hd : (minpoly L θ).natDegree = d) :
    Nonempty (Splitting t r (laurentRing p t θ d)) := by
  have t0 : t ≠ 0 := v₀.1.ne_zero_iff.1 (h₀.trans_ne hr.1)
  obtain ⟨M, hM, coeff⟩ := exists_coeff_bound hr h₀ ht hd
  obtain ⟨m, hm⟩ := exists_monomial_bound eq hr.1
  have one : 1 ∈ strip p t θ d (Iic 0) :=
    pow_zero θ ▸ pow_mem_strip (hd ▸ minpoly.natDegree_pos (IsGalois.integral L θ))
  have le (I) : strip p t θ d I ≤ (laurentRing p t θ d).toSubmodule :=
    Submodule.span_le.2 <| image_subset_iff.2 fun q _ => (laurentRing p t θ d).mul_mem
      (zpow_mem_laurentRing t0 _) (pow_mem (mem_laurentRing eq t0) _)
  have free : LinearIndependent ℚ_[p] (laurentMonomial t θ d) :=
    linearIndependent_iff'.2 fun s c h q hq => by
      simpa [zpow_ne_zero _ hr.1] using coeff s c 0 (by simp [h]) q hq
  refine ⟨strip p t θ d (Ici 0), strip p t θ d (Iio (-m)), strip p t θ d (Ico (-m) 0), le _, le _, le _,
    strip_fg (finite_Ico ..), fun G hA hG => ?_, M * 2 ^ m, one_le_mul hM (one_le_pow₀ one_le_two), ?_⟩
  · obtain ⟨N, hN⟩ := exists_mul_strip_le hG hA
    refine (strip_fg (p := p) (t := t) (θ := θ) (d := d) (finite_Icc 0 N)).of_le <|
      (inf_le_inf_left _ ((mul_le_mul' le_rfl
        (sup_le (Submodule.one_le.2 one) (strip_mono (Iio_subset_Iic (by omega))))).trans hN)).trans ?_
    simp only [strip, Finsupp.span_image_eq_map_linearCombination]
    rw [← Submodule.map_inf _ free, ← Finsupp.supported_inter]
    rfl
  rintro f ⟨N, hN⟩ C hC
  obtain ⟨c, -, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (hN 0 1 one)
  obtain rfl : ∑ q ∈ c.support, c q • laurentMonomial t θ d q = f := hc.trans (mul_one f)
  have term (v : Extension p Ω) {q} (hq : q ∈ c.support)
      (h : 0 ≤ q.1 ∧ v.1 t ≤ r ∨ q.1 < -m ∧ r ≤ v.1 t) :
      v.1 (c q • laurentMonomial t θ d q) ≤ M * 2 ^ m * C := by
    grw [map_padic_smul, hm v q h, ← mul_assoc, coeff _ c C hC q hq, mul_right_comm]
  have mem (I : Set ℤ) [DecidablePred (· ∈ I)] :
      ∑ q ∈ c.support with q.1 ∈ I, c q • laurentMonomial t θ d q ∈ strip p t θ d I :=
    sum_mem fun q hq => Submodule.smul_mem _ _ (monomial_mem_strip (Finset.mem_filter.1 hq).2 q.2.2)
  refine ⟨_, mem _, _, mem _, ?_, fun v hv => v.1.map_sum_le fun q hq => ?_,
    fun v hv => v.1.map_sum_le fun q hq => ?_⟩
  · convert mem (Ico (-m) 0) using 1
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, mem_Ici, mem_Iio, mem_Ico]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> first | omega | simp
  · exact term v (Finset.mem_filter.1 hq).1 (.inl ⟨(Finset.mem_filter.1 hq).2, hv⟩)
  · exact term v (Finset.mem_filter.1 hq).1 (.inr ⟨(Finset.mem_filter.1 hq).2, hv⟩)

end Equation

theorem exists_splitting [IsGalois ℚ_[p]⟮t⟯ Ω] (hr : IsIrrationalRadius p r) {v₀ : Extension p Ω}
    (h₀ : v₀.1 t = r) (ρ : Ω) : ∃ (A : Subalgebra ℚ_[p] Ω) (_ : Splitting t r A) (u : Ω), ρ * u ∈ A ∧
      ∀ v : Extension p Ω, v.1 t = r → v.1 (u - 1) < 1 := by
  have t0 : t ≠ 0 := v₀.1.ne_zero_iff.1 (h₀.trans_ne hr.1)
  have := (transcendental_of_irrational hr h₀).uniqueFactorizationMonoid_adjoin
  obtain ⟨q, q0, hq⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) ρ)).exists_integral_multiple
  have root := minpoly.aeval (Algebra.adjoin ℚ_[p] {t}) (q • ρ)
  have monic := minpoly.monic hq
  have hd := congrArg natDegree (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p]⟮t⟯ hq)
  generalize minpoly (Algebra.adjoin ℚ_[p] {t}) (q • ρ) = μ at root monic hd
  have eq : (q • ρ) ^ μ.natDegree = ∑ j : Fin μ.natDegree, (-μ.coeff j).1 * (q • ρ) ^ j.1 := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, one_smul,
      Finset.sum_range] at root
    rw [eq_neg_of_add_eq_zero_right root, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (neg_mul ..).symm
  obtain ⟨S⟩ := nonempty_splitting eq hr h₀ (IntermediateField.mem_adjoin_simple_self ℚ_[p] t)
    (hd.trans (monic.natDegree_map _))
  obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval _ _ q.2
  obtain ⟨c, k, hk⟩ := exists_dominant_aeval hr t (P := P) (by rintro rfl; exact q0 (by simpa using hP.symm))
  refine ⟨_, S, q / (c • t ^ k), ?_, fun v hv => ?_⟩
  · rw [← mul_div_assoc, mul_comm, div_eq_mul_inv, smul_inv₀, ← zpow_neg]
    exact mul_mem (mem_laurentRing eq t0) (Subalgebra.smul_mem _ (zpow_mem_laurentRing t0 _) _)
  · have lt := hP ▸ hk v hv
    rwa [div_sub_one (v.1.pos_iff.1 lt.pos), map_div₀, div_lt_one lt.pos]

end MainClauses.AnabelianReciprocity.PadicSection.Excision.Cartan

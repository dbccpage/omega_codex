import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
section

open Polynomial Classical

namespace PadicHodge
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

def Gn (x : K) (P : K[X]) (ρ : ℝ) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun a => max ρ ‖x - a‖).prod
def Dn (Z : Finset K) (x : K) (ρ : ℝ) : ℝ := ∏ z ∈ Z, max ρ ‖x - z‖

omit [IsUltrametricDist K] in
theorem gaussNorm_eq_norm_eval (x y : K) (P : K[X]) (ρ : ℝ) (h : ∀ a ∈ P.roots, ‖y - a‖ = max ρ ‖x - a‖) :
    Gn x P ρ = ‖P.eval y‖ := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul, Gn]
  congr 1
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a ha => (h a ha).symm)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem continuous_gaussNorm (x : K) (P : K[X]) : Continuous (Gn x P) :=
  continuous_const.mul (continuous_multiset_prod _ fun _ _ => continuous_id.max continuous_const)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem Dn_cont (Z : Finset K) (x : K) : Continuous (Dn Z x) :=
  continuous_finsetProd _ fun _ _ => continuous_id.max continuous_const

theorem max_mid {ρ ρ₁ ρ₂ a : ℝ} (h : ρ ^ 2 = ρ₁ * ρ₂) (h1 : 0 ≤ ρ₁) (ha : 0 ≤ a) :
    max ρ a ^ 2 ≤ max ρ₁ a * max ρ₂ a := by
  rcases le_total ρ a with e | e
  · rw [max_eq_right e, sq]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) ha (ha.trans (le_max_right _ _))
  · rw [max_eq_left e, h]
    rcases le_total 0 ρ₂ with e2 | e2
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) e2 (ha.trans (le_max_right _ _))
    · exact (mul_nonpos_of_nonneg_of_nonpos h1 e2).trans (by positivity)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem gaussNorm_sq_le_mul_of_sq_eq_mul (x : K) (P : K[X]) {ρ ρ₁ ρ₂ : ℝ} (h : ρ ^ 2 = ρ₁ * ρ₂) (h1 : 0 ≤ ρ₁) :
    Gn x P ρ ^ 2 ≤ Gn x P ρ₁ * Gn x P ρ₂ := by
  have : ∀ s : Multiset K, (s.map fun a => max ρ ‖x - a‖).prod ^ 2 ≤
      (s.map fun a => max ρ₁ ‖x - a‖).prod * (s.map fun a => max ρ₂ ‖x - a‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [mul_pow, mul_mul_mul_comm]
      exact mul_le_mul (max_mid h h1 (norm_nonneg _)) ih (sq_nonneg _) (by positivity)
  unfold Gn
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (this _) (sq_nonneg _)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem gaussNorm_nonneg_along_radius (x : K) (P : K[X]) (ρ : ℝ) : 0 ≤ Gn x P ρ :=
  mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg fun b hb => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hb
    positivity)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem Dn_mid (Z : Finset K) (x : K) {ρ ρ₁ ρ₂ : ℝ} (h : ρ ^ 2 = ρ₁ * ρ₂) (h1 : ρ₁ ≤ ρ) (h2 : ρ ≤ ρ₂)
    (hk : ∀ z ∈ Z, ‖x - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖x - z‖) : Dn Z x ρ₁ * Dn Z x ρ₂ = Dn Z x ρ ^ 2 := by
  unfold Dn
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun z hz => ?_
  rcases hk z hz with e | e
  · rw [max_eq_left e, max_eq_left (e.trans h1), max_eq_left (e.trans (h1.trans h2)), h]
  · rw [max_eq_right e, max_eq_right (h2.trans e), max_eq_right ((h1.trans h2).trans e), sq]

omit [IsAlgClosed K] in
theorem norm_sub_big {a b : K} (h : ‖a‖ < ‖b‖) : ‖a - b‖ = ‖b‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne),
    norm_neg, max_eq_right h.le]

omit [IsAlgClosed K] in
theorem norm_sub_max (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem generic1 (T : Finset K) : ∃ v : K, ‖v‖ ≤ 1 ∧ ∀ t ∈ T, ‖v - t‖ = max 1 ‖t‖ := by
  let T' := insert 0 (T.filter fun t => ‖t‖ ≤ 1)
  have hT : ∀ t ∈ T', ‖t‖ ≤ 1 := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | h
    · simp
    · exact (Finset.mem_filter.1 h).2
  have hne : T'.Nonempty := Finset.insert_nonempty _ _
  have hd : (∏ t ∈ T', (X - C t) : K[X]).natDegree = T'.card := by
    rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C t]; simp
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (∏ t ∈ T', (X - C t) - C 1 : K[X]) (by
    refine fun h => hne.card_pos.ne' ?_
    rw [← hd, ← natDegree_sub_C (a := 1)]
    exact natDegree_eq_of_degree_eq_some h)
  have e : ∏ t ∈ T', ‖v - t‖ = 1 := by
    have : ∏ t ∈ T', (v - t) = 1 := by simpa [eval_prod, sub_eq_zero] using hv
    rw [← norm_prod, this, norm_one]
  have h1 : ‖v‖ ≤ 1 := by
    by_contra h
    push Not at h
    rw [Finset.prod_congr rfl (g := fun _ => ‖v‖) fun t ht => by
      rw [norm_sub_rev, norm_sub_big ((hT t ht).trans_lt h)], Finset.prod_const] at e
    exact (one_lt_pow₀ h hne.card_pos.ne').ne' e
  have h2 : ∀ t ∈ T', ‖v - t‖ ≤ 1 := fun t ht => (norm_sub_max _ _).trans (max_le h1 (hT t ht))
  refine ⟨v, h1, fun t ht => ?_⟩
  rcases le_or_gt ‖t‖ 1 with h | h
  · have ht' : t ∈ T' := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ht, h⟩)
    rw [max_eq_left h]
    refine le_antisymm (h2 t ht') ?_
    rw [← Finset.mul_prod_erase _ _ ht'] at e
    have := Finset.prod_le_one₀ (s := T'.erase t) (f := fun t => ‖v - t‖) (fun _ _ => norm_nonneg _)
      fun a ha => h2 a (Finset.mem_of_mem_erase ha)
    nlinarith [norm_nonneg (v - t)]
  · rw [max_eq_right h.le, norm_sub_big (h1.trans_lt h)]

theorem generic (S : Finset K) (x r : K) (hr : r ≠ 0) :
    ∃ y, ‖y - x‖ ≤ ‖r‖ ∧ ∀ a ∈ S, ‖y - a‖ = max ‖r‖ ‖x - a‖ := by
  obtain ⟨v, h1, h2⟩ := generic1 (S.image fun a => (a - x) / r)
  refine ⟨x + r * v, ?_, fun a ha => ?_⟩
  · rw [add_sub_cancel_left, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · have e : x + r * v - a = r * (v - (a - x) / r) := by field_simp; ring
    rw [e, norm_mul, h2 _ (Finset.mem_image_of_mem _ ha), mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_one, ← norm_mul, mul_div_cancel₀ _ hr, norm_sub_rev]

omit [IsUltrametricDist K] in
theorem val_dense {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ r : K, a < ‖r‖ ∧ ‖r‖ < b := by
  have hb0 : 0 < b := ha.trans_lt hab
  have hπ : 0 < ‖π‖ := norm_pos_iff.2 h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hπ ((div_lt_one hb0).2 hab)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have e : ‖t‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow]; exact congrArg _ ht
  have t1 : ‖t‖ < 1 := by
    by_contra h
    exact (e ▸ one_le_pow₀ (not_lt.1 h) : 1 ≤ ‖π‖).not_gt h1
  have t0 : a / b < ‖t‖ := by
    refine lt_of_pow_lt_pow_left₀ (n + 1) (norm_nonneg _) ?_
    rw [e, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) ((div_lt_one hb0).2 hab).le).trans_lt hn
  have hex : ∃ m, ‖t‖ ^ m < b := exists_pow_lt_of_lt_one hb0 t1
  refine ⟨t ^ Nat.find hex, ?_, by rw [norm_pow]; exact Nat.find_spec hex⟩
  have hm : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    exact this.not_ge hb
  obtain ⟨m, em⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have := not_lt.1 (Nat.find_min hex (m := m) (by omega))
  rw [em, norm_pow, pow_succ]
  rw [div_lt_iff₀ hb0] at t0
  nlinarith [norm_nonneg t]

end
end PadicHodge
end
section

open Polynomial Classical

namespace PadicHodge
noncomputable section

def upper_classesOfPoint {K L X : Type} [CommRing K] [NormedField L] [Algebra K L] (B : Subalgebra K (X → L))
    (hB : ∀ a ∈ B, ∃ M, ∀ x, ‖a x‖ ≤ M) : Subalgebra K (X → L) where
  carrier := {f | ∀ ε > 0, ∃ a ∈ B, ∀ x, ‖f x - a x‖ ≤ ε}
  algebraMap_mem' c ε h := ⟨_, B.algebraMap_mem c, fun x => by simpa using h.le⟩
  add_mem' := fun {f g} hf hg ε h => by
    obtain ⟨a, ha, e⟩ := hf (ε / 2) (half_pos h)
    obtain ⟨b, hb, e'⟩ := hg (ε / 2) (half_pos h)
    refine ⟨a + b, add_mem ha hb, fun x => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith [e x, e' x])
  mul_mem' := fun {f g} hf hg ε h => by
    obtain ⟨a₀, ha₀, e₀⟩ := hf 1 one_pos
    obtain ⟨b₀, hb₀, e₀'⟩ := hg 1 one_pos
    obtain ⟨M, hM⟩ := hB _ ha₀
    obtain ⟨M', hM'⟩ := hB _ hb₀
    let c := |M| + |M'| + 2
    have hc : 0 < c := by positivity
    have hη : 0 < min 1 (ε / (2 * c)) := by positivity
    obtain ⟨a, ha, e⟩ := hf _ hη
    obtain ⟨b, hb, e'⟩ := hg _ hη
    refine ⟨a * b, mul_mem ha hb, fun x => ?_⟩
    have h1 : ‖f x‖ ≤ c := by
      have := norm_le_norm_add_norm_sub' (f x) (a₀ x)
      linarith [e₀ x, hM x, le_abs_self M, abs_nonneg M']
    have h2 : ‖b x‖ ≤ c := by
      have := norm_le_norm_add_norm_sub' (g x) (b₀ x)
      have := norm_le_norm_add_norm_sub (g x) (b x)
      linarith [e₀' x, hM' x, le_abs_self M', abs_nonneg M, (e' x).trans (min_le_left _ _)]
    rw [show (f * g) x - (a * b) x = f x * (g x - b x) + (f x - a x) * b x by simp; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have k1 := mul_le_mul h1 ((e' x).trans (min_le_right _ _)) (norm_nonneg _) hc.le
    have k2 := mul_le_mul ((e x).trans (min_le_right _ _)) h2 (norm_nonneg _) (by positivity)
    have : c * (ε / (2 * c)) = ε / 2 := by field_simp
    linarith [mul_comm c (ε / (2 * c))]

variable {K : Type} [NormedField K] (Z : Finset K) (δ : ℝ)
def Ch : Type := {x : K // ‖x‖ ≤ 1 ∧ ∀ z ∈ Z, δ ≤ ‖x - z‖}
def rationalFunctionWithPoles (P : K[X]) (k : ℕ) (x : K) : K := P.eval x / (∏ z ∈ Z, (x - z)) ^ k
def nuF (x : K) (P : K[X]) (k : ℕ) (ρ : ℝ) : ℝ := Gn x P ρ / Dn Z x ρ ^ k
variable {Z δ} (hδ : 0 < δ) {L : Type} [NormedField L] [Algebra K L]
include hδ
theorem Ch.q_ne (x : Ch Z δ) : ∏ z ∈ Z, (x.1 - z) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun z hz => norm_pos_iff.1 (hδ.trans_le (x.2.2 z hz))
theorem Ch.D_pos (x : Ch Z δ) (ρ) : 0 < Dn Z x.1 ρ :=
  Finset.prod_pos fun z hz => (hδ.trans_le (x.2.2 z hz)).trans_le (le_max_right _ _)
variable (Z L) in
def ch0 : Subalgebra K (Ch Z δ → L) where
  carrier := {f | ∃ P k, ∀ x, f x = algebraMap K L (rationalFunctionWithPoles Z P k x.1)}
  algebraMap_mem' c := ⟨C c, 0, fun x => by simp [rationalFunctionWithPoles]⟩
  add_mem' := by
    rintro f g ⟨P, k, e⟩ ⟨P', k', e'⟩
    refine ⟨P * (∏ z ∈ Z, (X - C z)) ^ k' + P' * (∏ z ∈ Z, (X - C z)) ^ k, k + k', fun x => ?_⟩
    have := x.q_ne hδ
    rw [Pi.add_apply, e, e', ← map_add]
    congr 1
    simp only [rationalFunctionWithPoles, eval_add, eval_mul, eval_pow, eval_prod, eval_sub, eval_X, eval_C]
    field_simp
    ring
  mul_mem' := by
    rintro f g ⟨P, k, e⟩ ⟨P', k', e'⟩
    refine ⟨P * P', k + k', fun x => ?_⟩
    rw [Pi.mul_apply, e, e', ← map_mul]
    simp only [rationalFunctionWithPoles, eval_mul, pow_add, div_mul_div_comm]

theorem exists_norm_rationalFunctionWithPoles_le (P : K[X]) (k : ℕ) : ∃ M, ∀ x : Ch Z δ, ‖rationalFunctionWithPoles Z P k x.1‖ ≤ M := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x : K, ‖x‖ ≤ 1 → ‖P.eval x‖ ≤ M := by
    induction P using Polynomial.induction_on' with
    | add P Q a b =>
      obtain ⟨M, a⟩ := a
      obtain ⟨M', b⟩ := b
      exact ⟨M + M', fun x h => by
        rw [eval_add]; exact (norm_add_le _ _).trans (add_le_add (a x h) (b x h))⟩
    | monomial n a => exact ⟨‖a‖, fun x h => by
        rw [eval_monomial, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)⟩
  refine ⟨M / (∏ _z ∈ Z, δ) ^ k, fun x => ?_⟩
  rw [rationalFunctionWithPoles, norm_div, norm_pow, norm_prod]
  have := hM _ x.2.1
  have h0 : 0 < ∏ _z ∈ Z, δ := Finset.prod_pos fun _ _ => hδ
  gcongr with z hz
  · exact (norm_nonneg _).trans this
  · exact x.2.2 z hz

theorem continuous_gaussNormRational (x : Ch Z δ) (P k) : Continuous (nuF Z x.1 P k) :=
  (continuous_gaussNorm _ _).div ((Dn_cont _ _).pow _) fun ρ => (pow_pos (x.D_pos hδ ρ) _).ne'

variable (hι : ∀ a, ‖algebraMap K L a‖ = ‖a‖)
variable (Z) in
def chA : Subalgebra K (Ch Z δ → L) := upper_classesOfPoint (ch0 Z hδ L) (by
  rintro f ⟨P, k, e⟩
  obtain ⟨M, h⟩ := exists_norm_rationalFunctionWithPoles_le (Z := Z) hδ P k
  exact ⟨M, fun x => by rw [e, hι]; exact h x⟩)
omit hδ in
def App (f : Ch Z δ → L) (ε : ℝ) (P : K[X]) (k : ℕ) : Prop :=
  ∀ x, ‖f x - algebraMap K L (rationalFunctionWithPoles Z P k x.1)‖ ≤ ε
theorem exists_rational_approx_of_mem_cheeseAlgebra {f} (h : f ∈ chA Z hδ hι) {ε} (hε : 0 < ε) : ∃ P k, App f ε P k := by
  obtain ⟨a, ⟨P, k, e⟩, h⟩ := h ε hε
  exact ⟨P, k, fun x => e x ▸ h x⟩
theorem mem_cheeseAlgebra_of_uniform_limit (f : Ch Z δ → L) (h : ∀ ε > 0, ∃ a ∈ chA Z hδ hι, ∀ x, ‖f x - a x‖ ≤ ε) :
    f ∈ chA Z hδ hι := fun ε hε => by
  obtain ⟨a, ha, e⟩ := h _ (half_pos hε)
  obtain ⟨b, hb, e'⟩ := ha _ (half_pos hε)
  exact ⟨b, hb, fun x => (norm_sub_le_norm_sub_add_norm_sub _ (a x) _).trans (by linarith [e x, e' x])⟩
theorem rationalFunctionWithPoles_mem_cheeseAlgebra (P k) : (fun x : Ch Z δ => algebraMap K L (rationalFunctionWithPoles Z P k x.1)) ∈ chA Z hδ hι :=
  fun ε h => ⟨_, ⟨P, k, fun _ => rfl⟩, fun x => by simpa using h.le⟩

omit hδ in
def Van (f : Ch Z δ → L) (x : K) (ρ : ℝ) : Prop := ∀ ε > 0, ∀ P k, App f ε P k → nuF Z x P k ρ ≤ ε

variable [IsUltrametricDist K] [IsAlgClosed K]
theorem Ch.gen (x : Ch Z δ) {r : K} (h0 : r ≠ 0) (h1 : ‖r‖ ≤ 1) (P k P' k') : ∃ y : Ch Z δ,
    ‖rationalFunctionWithPoles Z P k y.1‖ = nuF Z x.1 P k ‖r‖ ∧ ‖rationalFunctionWithPoles Z P' k' y.1‖ = nuF Z x.1 P' k' ‖r‖ := by
  obtain ⟨y, a, b⟩ := generic (P.roots.toFinset ∪ P'.roots.toFinset ∪ Z) x.1 r h0
  have hD : ‖∏ z ∈ Z, (y - z)‖ = Dn Z x.1 ‖r‖ := by
    rw [norm_prod]; exact Finset.prod_congr rfl fun z hz => b z (by simp [hz])
  refine ⟨⟨y, ?_, fun z hz => ?_⟩, ?_, ?_⟩
  · simpa using (IsUltrametricDist.norm_add_le_max (y - x.1) x.1).trans (max_le (a.trans h1) x.2.1)
  · rw [b z (by simp [hz])]; exact (x.2.2 z hz).trans (le_max_right _ _)
  · rw [rationalFunctionWithPoles, norm_div, norm_pow, hD, ← gaussNorm_eq_norm_eval x.1 y P _ fun a ha => b a (by simp only [Finset.mem_union, Multiset.mem_toFinset, ha, true_or])]; rfl
  · rw [rationalFunctionWithPoles, norm_div, norm_pow, hD, ← gaussNorm_eq_norm_eval x.1 y P' _ fun a ha => b a (by simp only [Finset.mem_union, Multiset.mem_toFinset, ha, true_or, or_true])]; rfl

variable {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
include h0 h1
theorem gaussNormRational_le_of_norm_le (x : Ch Z δ) {P k M} (h : ∀ y : Ch Z δ, ‖rationalFunctionWithPoles Z P k y.1‖ ≤ M) {ρ} (a : 0 < ρ)
    (b : ρ ≤ 1) : nuF Z x.1 P k ρ ≤ M := by
  by_contra hc
  obtain ⟨η, hη, e⟩ := Metric.eventually_nhds_iff.1
    ((continuous_gaussNormRational hδ x P k).continuousAt.eventually (lt_mem_nhds (not_le.1 hc)))
  obtain ⟨r, r1, r2⟩ := val_dense h0 h1 (le_max_left 0 (ρ - η)) (max_lt a (by linarith)) b
  obtain ⟨y, hy, -⟩ := x.gen hδ (norm_pos_iff.1 ((le_max_left _ _).trans_lt r1)) (r2.le.trans b) P k P k
  have := e (y := ‖r‖) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right _ _).trans_lt r1])
  exact this.not_ge (hy ▸ h y)

theorem van_step (x : Ch Z δ) {f} (hf : f ∈ chA Z hδ hι) {ρ₂} (a : 0 < ρ₂) (b : ρ₂ ≤ 1)
    (h : Van f x.1 ρ₂) : ∃ ρ, 0 ≤ ρ ∧ ρ < ρ₂ ∧ Van f x.1 ρ := by
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ, 0 ≤ κ ∧ κ < ρ₂ ∧ ∀ z ∈ Z, ‖x.1 - z‖ ≤ κ ∨ ρ₂ ≤ ‖x.1 - z‖ := by
    generalize x.1 = x
    clear * - a
    induction Z using Finset.induction with
    | empty => exact ⟨0, le_rfl, a, by simp⟩
    | insert z s _ ih =>
      obtain ⟨κ, k0, k1, k2⟩ := ih
      rcases le_or_gt ρ₂ ‖x - z‖ with h | h
      · exact ⟨κ, k0, k1, Finset.forall_mem_insert _ _ _ |>.2 ⟨.inr h, k2⟩⟩
      · exact ⟨max κ ‖x - z‖, le_max_of_le_left k0, max_lt k1 h, Finset.forall_mem_insert _ _ _ |>.2
          ⟨.inl (le_max_right _ _), fun w hw => (k2 w hw).imp_left le_max_of_le_left⟩⟩
  obtain ⟨r, r1, r2⟩ := val_dense h0 h1 (a := (κ + ρ₂) / 2) (by linarith) (by linarith) b
  have r0 : 0 < ‖r‖ := by linarith
  have e : ‖r‖ ^ 2 = ‖r‖ ^ 2 / ρ₂ * ρ₂ := by field_simp
  have l1 : κ ≤ ‖r‖ ^ 2 / ρ₂ := by rw [le_div_iff₀ a]; nlinarith [sq_nonneg (κ - ρ₂)]
  have l2 : ‖r‖ ^ 2 / ρ₂ ≤ ‖r‖ := by rw [div_le_iff₀ a]; nlinarith
  refine ⟨‖r‖, r0.le, r2, fun ε hε P k hP => le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨P₀, k₀, e₀⟩ := exists_rational_approx_of_mem_cheeseAlgebra hδ hι hf one_pos
  obtain ⟨M, hM⟩ := exists_norm_rationalFunctionWithPoles_le (Z := Z) hδ P₀ k₀
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hd : 0 < min (min 1 (η / 2)) ((η / 2) ^ 2 / (M + 2)) := by positivity
  obtain ⟨P', k', e'⟩ := exists_rational_approx_of_mem_cheeseAlgebra hδ hι hf hd
  obtain ⟨y, y1, y2⟩ := x.gen hδ (norm_pos_iff.1 r0) (r2.le.trans b) P k P' k'
  have tri : ∀ {ε ε' P k P' k'}, App f ε P k → App f ε' P' k' → ∀ y : Ch Z δ,
      ‖rationalFunctionWithPoles Z P k y.1‖ ≤ ‖rationalFunctionWithPoles Z P' k' y.1‖ + (ε + ε') := fun {ε ε' P k P' k'} u v y => by
    rw [← hι, ← hι (rationalFunctionWithPoles _ P' _ _)]
    linarith [u y, v y, norm_le_norm_add_norm_sub (f y) (algebraMap K L (rationalFunctionWithPoles Z P k y.1)),
      norm_le_norm_add_norm_sub' (f y) (algebraMap K L (rationalFunctionWithPoles Z P' k' y.1))]
  have d1 := (min_le_left _ ((η / 2) ^ 2 / (M + 2))).trans (min_le_left 1 (η / 2))
  have d2 := (min_le_left _ ((η / 2) ^ 2 / (M + 2))).trans (min_le_right 1 (η / 2))
  have b1 : nuF Z x.1 P' k' (‖r‖ ^ 2 / ρ₂) ≤ M + 2 :=
    gaussNormRational_le_of_norm_le hδ h0 h1 x (fun y => by linarith [tri e' e₀ y, hM y]) (by positivity) (by linarith)
  have b2 := (h _ hd P' k' e').trans (min_le_right _ _)
  have b3 : nuF Z x.1 P' k' ‖r‖ ^ 2 ≤ nuF Z x.1 P' k' (‖r‖ ^ 2 / ρ₂) * nuF Z x.1 P' k' ρ₂ := by
    unfold nuF
    rw [div_mul_div_comm, ← mul_pow, Dn_mid Z x.1 e l2 r2.le fun z hz => (k2 z hz).imp_left
      fun t => t.trans l1, div_pow, ← pow_mul, ← pow_mul, mul_comm k']
    exact div_le_div_of_nonneg_right (gaussNorm_sq_le_mul_of_sq_eq_mul _ _ e (by positivity)) (pow_pos (x.D_pos hδ _) _).le
  have b4 : nuF Z x.1 P' k' ‖r‖ ≤ η / 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine b3.trans ((mul_le_mul b1 b2 (div_nonneg (gaussNorm_nonneg_along_radius _ _ _) (pow_pos (x.D_pos hδ _) _).le)
      (by positivity)).trans_eq ?_)
    field_simp
  linarith [tri hP e' y]

theorem van_zero (x : Ch Z δ) {f} (hf : f ∈ chA Z hδ hι) (h : Van f x.1 1) : f x = 0 := by
  have hc : IsClosed {ρ | Van f x.1 ρ} := by
    simp only [Van, Set.setOf_forall]
    exact isClosed_iInter fun ε => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (continuous_gaussNormRational hδ x P k) continuous_const
  obtain ⟨ρ, ⟨⟨a, b⟩, c⟩, d⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right hc).exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, h⟩
  obtain rfl : 0 = ρ := a.eq_or_lt.resolve_right fun a => by
    obtain ⟨ρ', u, v, w⟩ := van_step hδ hι h0 h1 x hf a b c
    exact v.not_ge (d ⟨⟨u, v.le.trans b⟩, w⟩)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨P, k, e⟩ := exists_rational_approx_of_mem_cheeseAlgebra hδ hι hf (half_pos hε)
  have := c _ (half_pos hε) P k e
  have e2 : nuF Z x.1 P k 0 = ‖algebraMap K L (rationalFunctionWithPoles Z P k x.1)‖ := by
    rw [hι, rationalFunctionWithPoles, nuF, gaussNorm_eq_norm_eval x.1 x.1 P 0 (by simp), norm_div, norm_pow, norm_prod]; simp [Dn]
  linarith [e x, norm_le_norm_add_norm_sub' (f x) (algebraMap K L (rationalFunctionWithPoles Z P k x.1))]

theorem isDomain_cheeseAlgebra (x₀ : Ch Z δ) : IsDomain (chA Z hδ hι) := by
  have : Nonempty (Ch Z δ) := ⟨x₀⟩
  have m : ∀ (x : Ch Z δ) (a : K), max 1 ‖x.1 - a‖ = max 1 ‖a‖ := fun x a => by
    rcases le_or_gt ‖a‖ 1 with h | h
    · rw [max_eq_left h, max_eq_left ((norm_sub_max _ _).trans (max_le x.2.1 h))]
    · rw [norm_sub_big (x.2.1.trans_lt h)]
  have v : ∀ f ∈ chA Z hδ hι, Van f x₀.1 1 → f = 0 := fun f hf h => funext fun x =>
    van_zero hδ hι h0 h1 x hf (by simpa only [Van, nuF, Gn, Dn, m] using h)
  have : NoZeroDivisors (chA Z hδ hι) := ⟨fun {f g} e => by
    by_contra hc
    rw [not_or] at hc
    have a := fun h => hc.1 (Subtype.ext (v _ f.2 h))
    have b := fun h => hc.2 (Subtype.ext (v _ g.2 h))
    simp only [Van, not_forall, not_le, imp_false] at a b
    obtain ⟨ε, -, P, k, a1, a2⟩ := a
    obtain ⟨ε', -, P', k', b1, b2⟩ := b
    obtain ⟨y, y1, y2⟩ := x₀.gen hδ one_ne_zero norm_one.le P k P' k'
    rw [norm_one] at y1 y2
    rcases mul_eq_zero.1 (show f.1 y * g.1 y = 0 from congrFun (congrArg Subtype.val e) y) with h | h
    · have := a1 y
      rw [h, zero_sub, norm_neg, hι] at this; linarith
    · have := b1 y
      rw [h, zero_sub, norm_neg, hι] at this; linarith⟩
  exact NoZeroDivisors.to_isDomain _

end
end PadicHodge
end
section

open Polynomial Classical Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : Type} (fl : X → PadicCoeffField p) (𝒜 : Subalgebra (Qp p) (X → ℂ_[p]))
def integralValuedSubalgebra : Subalgebra ℤ_[p] (∀ x, OE (fl x)) where
  carrier := {f | (fun x => algebraMap (Qp p) ℂ_[p] (f x)) ∈ 𝒜}
  algebraMap_mem' c := 𝒜.algebraMap_mem (algebraMap ℤ_[p] (Qp p) c)
  add_mem' := fun {f g} a b => by
    refine (congrArg (· ∈ 𝒜) (_root_.funext fun x => ?_)).mpr (𝒜.add_mem a b)
    exact _root_.map_add (algebraMap (Qp p) ℂ_[p]) (f x).1 (g x).1
  mul_mem' := fun {f g} a b => by
    refine (congrArg (· ∈ 𝒜) (_root_.funext fun x => ?_)).mpr (𝒜.mul_mem a b)
    exact _root_.map_mul (algebraMap (Qp p) ℂ_[p]) (f x).1 (g x).1

theorem mem_integralValuedSubalgebra {f g} (hg : g ∈ 𝒜) (e : ∀ x, algebraMap (Qp p) ℂ_[p] (f x).1 = g x) : f ∈ integralValuedSubalgebra fl 𝒜 :=
  show _ ∈ 𝒜 from funext e ▸ hg
theorem p_pow_dvd_integralValuedSubalgebra_iff (n : ℕ) (a : integralValuedSubalgebra fl 𝒜) :
    (p : integralValuedSubalgebra fl 𝒜) ^ n ∣ a ↔ ∀ x, ‖(a.1 x : Qp p)‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  constructor
  · intro h x
    have := map_dvd ((Pi.evalRingHom _ x).comp (integralValuedSubalgebra fl 𝒜).val.toRingHom) h
    rw [map_pow, map_natCast] at this
    exact (p_pow_dvd_integers_iff_norm_le _ _ _).1 this
  · intro h
    choose b hb using fun x => (p_pow_dvd_integers_iff_norm_le _ _ _).2 (h x)
    have h0 : (p : Qp p) ^ n ≠ 0 := by rw [← norm_pos_iff, norm_pow, npQ]; exact pow_pos norm_p_padicComplex_pos n
    refine ⟨⟨b, ?_⟩, Subtype.ext (funext hb)⟩
    refine mem_integralValuedSubalgebra _ _ (𝒜.smul_mem a.2 ((p : Qp p) ^ n)⁻¹) fun x => ?_
    rw [Pi.smul_apply, Algebra.smul_def, ← map_mul, hb]
    congr 1
    push_cast
    rw [inv_mul_cancel_left₀ h0]

theorem integralValuedSubalgebra_isCoefficientRing (fin : ∀ x, FiniteDimensional ℚ_[p] (fl x))
    (cl : ∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) :
    Coef p (integralValuedSubalgebra fl 𝒜) := by
  refine ⟨fun a h => Subtype.ext (funext fun x => (integers_isCoefficientRing (fl x)).1 _ (congrFun (congrArg Subtype.val h) x)),
    complete_of _ (fun a ha => ?_) fun a ha => ?_⟩
  · simp only [mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integralValuedSubalgebra_iff] at ha
    refine Subtype.ext (funext fun x => Subtype.ext (norm_le_zero_iff.1 ?_))
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) (ha · x)
  · simp only [mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integralValuedSubalgebra_iff] at ha ⊢
    have : ∀ x, ∃ L : OE (fl x), ∀ n, ‖((a n).1 x - L : OE (fl x)).1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun x => by
      have := (integers_isCoefficientRing (fl x)).2
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := span {(p : OE (fl x))}) (fun n => (a n).1 x)
        fun {m n} h => by
          rw [SModEq.sub_mem, smul_eq_mul, mul_top, mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integers_iff_norm_le]; exact ha m n h x
      refine ⟨L, fun n => ?_⟩
      have := hL n
      rwa [SModEq.sub_mem, smul_eq_mul, mul_top, mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integers_iff_norm_le] at this
    choose L hL using this
    refine ⟨⟨L, cl _ fun ε hε => ?_⟩, fun n x => hL x n⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
    refine ⟨_, (a n).2, fun x => ?_⟩
    rw [← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends, norm_sub_rev]
    exact (hL x n).trans hn.le
end

theorem exists_swissCheese_domain (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (Z : Finset (Qp p)) (N : ℕ)
    (h : ∀ z ∈ Z, z ∈ E ∧ ‖(p : Qp p)‖ ^ N ≤ ‖z‖ ∧ ‖(p : Qp p)‖ ^ N ≤ ‖1 - z‖) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : Dom E A), ∀ z ∈ Z, ∀ (M : ℕ) (z' : OE E),
      z'.1 = p ^ M * z → ∃ w : A, w * (p ^ M * S.s - S.o z') = p ^ (N + M) := by
  have p0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  have p1 : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
  have hδ := pow_pos p0 N
  have hι : ∀ a, ‖algebraMap (Qp p) ℂ_[p] a‖ = ‖a‖ := PadicComplex.norm_extends p
  let X' := Ch Z (‖(p : Qp p)‖ ^ N)
  let fl : X' → PadicCoeffField p := fun x => E ⊔ IntermediateField.adjoin _ {x.1}
  have fin : ∀ x, FiniteDimensional ℚ_[p] (fl x) := fun x => by
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x.1)
    exact IntermediateField.finiteDimensional_sup _ _
  have le : ∀ x, E ≤ fl x := fun x => le_sup_left
  have mx : ∀ x, x.1 ∈ fl x := fun x =>
    (le_sup_right : _ ≤ fl x) (IntermediateField.mem_adjoin_simple_self _ _)
  let 𝒜 := chA Z hδ hι
  let o : OE E →ₐ[ℤ_[p]] integralValuedSubalgebra fl 𝒜 := (AlgHom.pi fun x => inc (le x)).codRestrict _ fun a =>
    𝒜.algebraMap_mem a.1
  let s : integralValuedSubalgebra fl 𝒜 := ⟨fun x => ⟨x.1, mx x, x.2.1⟩, 
    mem_integralValuedSubalgebra _ _ (rationalFunctionWithPoles_mem_cheeseAlgebra (Z := Z) hδ hι X 0) (by simp [rationalFunctionWithPoles])⟩
  let x0 : X' := ⟨0, by simp, fun z hz => by simpa using (h z hz).2.1⟩
  let x1 : X' := ⟨1, by simp, fun z hz => (h z hz).2.2⟩
  refine ⟨integralValuedSubalgebra fl 𝒜, inferInstance, inferInstance, ⟨integralValuedSubalgebra_isCoefficientRing fl 𝒜 fin (mem_cheeseAlgebra_of_uniform_limit hδ hι), o, s, X', 𝒜,
    isDomain_cheeseAlgebra hδ hι (norm_pos_iff.1 p0) p1 x0, mem_cheeseAlgebra_of_uniform_limit hδ hι, fl, fin, le,
    fun x => (Pi.evalAlgHom _ _ x).comp (integralValuedSubalgebra fl 𝒜).val, fun _ => rfl, fun a => a.2, x0, x1, rfl, rfl⟩,
    fun z hz M z' e => ?_⟩
  have nz : ∀ x : X', x.1 - z ≠ 0 := fun x => norm_pos_iff.1 (hδ.trans_le (x.2.2 z hz))
  refine ⟨⟨fun x => ⟨p ^ N / (x.1 - z), div_mem (pow_mem (natCast_mem _ _) _)
    (sub_mem (mx x) (le x (h z hz).1)), ?_⟩, ?_⟩, Subtype.ext (funext fun x => Subtype.ext ?_)⟩
  · rw [norm_div, norm_pow, div_le_one (norm_pos_iff.2 (nz x))]; exact x.2.2 z hz
  · refine mem_integralValuedSubalgebra _ _ (rationalFunctionWithPoles_mem_cheeseAlgebra (Z := Z) hδ hι (p ^ N * ∏ w ∈ Z.erase z, (X - C w)) 1) fun x => ?_
    have q := x.q_ne hδ
    rw [← Finset.mul_prod_erase _ _ hz] at q
    have := right_ne_zero_of_mul q
    simp only [rationalFunctionWithPoles, ← Finset.mul_prod_erase _ _ hz, eval_mul, eval_pow, eval_natCast, eval_prod,
      eval_sub, eval_X, eval_C, pow_one]
    rw [mul_div_mul_right _ _ this]
  · change (p : Qp p) ^ N / (x.1 - z) * (p ^ M * x.1 - z'.1) = p ^ (N + M)
    have := nz x
    rw [e]; field_simp; ring

end
end PadicHodge
end
section

open scoped Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

structure NullSequenceCoordinates (φ : S →+* S) (τ : Fl p →* S) {I : Type} (c : S →+ I → Fl p) : Prop where
  inj : ∀ r, c r = 0 → r = 0
  lin : ∀ b r i, c (τ b * r) i = b * c r i
  phi : ∀ r i, c (φ r) i = c r i ^ p
  τφ : ∀ b, φ (τ b) = τ b ^ p
  null : ∀ r k, {i | ¬ pb p ^ k ∣ c r i}.Finite
  surj : ∀ b : I → Fl p, (∀ k, {i | ¬ pb p ^ k ∣ b i}.Finite) → ∃ r, c r = b

theorem exists_dvd_pFlat_pow_of_ne_zero {d : Fl p} (hd : d ≠ 0) : ∃ N, d ∣ pb p ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos hd) (norm_p_lt (p := p))
  exact ⟨N, (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_pow₃, tiltNorm_pFlat₄]; exact hN.le)⟩
theorem integerTilt_pow_p_eq_pow_pred_mul (x : Fl p) : x ^ p = x ^ (p - 1) * x := by
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
theorem z_pS (x : S) : x ^ p = x ^ (p - 1) * x := by
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
theorem z_small (y : Fl p) (h : pb p ∣ y) : ∃ u, u ^ p = u + y ∧ ∀ k, pb p ^ k ∣ y → pb p ^ k ∣ u := by
  have := (fl1 (p := p)).complete
  have h2 := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, h0⟩ := HenselianRing.is_henselian (R := Fl p) (I := span {pb p})
    (Polynomial.X ^ p - (Polynomial.X + Polynomial.C y))
    (Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X_add_C]; exact_mod_cast h2)) 0
    (by simpa [show p ≠ 0 by omega, mem_span_singleton] using h)
    (by simp [Polynomial.derivative_X_pow, show p - 1 ≠ 0 by omega])
  have e : u ^ p = u + y := by simpa [sub_eq_zero] using hu
  have h1 : pb p ∣ u := by simpa [mem_span_singleton] using h0
  refine ⟨u, e, fun k hk => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have : u = u ^ (p - 1) * u - y := by rw [← integerTilt_pow_p_eq_pow_pred_mul, e]; ring
    rw [this, pow_succ']
    exact dvd_sub (mul_dvd_mul (h1.trans (dvd_pow_self _ (by omega)))
      (ih ((pow_dvd_pow _ k.le_succ).trans hk))) (by rwa [← pow_succ'])
theorem z_as {q : Fl p} (hq : q ≠ 0) : ∃ K, ∀ b : Fl p, ∃ v, v ^ p = q ^ (p - 1) * (v + b) ∧
    ∀ k, pb p ^ (K + k) ∣ b → pb p ^ k ∣ v := by
  obtain ⟨K, d, hd⟩ := exists_dvd_pFlat_pow_of_ne_zero hq
  refine ⟨K + 1, fun b => ?_⟩
  by_cases h : pb p ^ (K + 1) ∣ b
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨u, e, hu⟩ := z_small (pb p * (d * y)) (dvd_mul_right _ _)
    refine ⟨q * u, by rw [mul_pow, e, integerTilt_pow_p_eq_pow_pred_mul q, pow_succ, hd]; ring, fun k hk => ?_⟩
    rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ pFlat_ne_zero₇)] at hk
    exact (hu k ((hk.mul_left d).mul_left _)).mul_left _
  · have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨v, hv⟩ := (fl1 (p := p)).root
      (Polynomial.X ^ p - (Polynomial.C (q ^ (p - 1)) * Polynomial.X + Polynomial.C (q ^ (p - 1) * b)))
      (Polynomial.monic_X_pow_sub (Polynomial.degree_linear_le.trans_lt (by exact_mod_cast h2)))
      (by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> rw [Polynomial.natDegree_X_pow]
        · omega
        · exact Polynomial.natDegree_linear_le.trans_lt h2)
    exact ⟨v, by simpa [sub_eq_zero, mul_add] using hv,
      fun k hk => absurd ((pow_dvd_pow _ (by omega)).trans hk) h⟩

namespace NullSequenceCoordinates
variable {φ : S →+* S} {τ : Fl p →* S} {I : Type} {c : S →+ I → Fl p} (h : NullSequenceCoordinates φ τ c)
include h
theorem ext {r s : S} (e : ∀ i, c r i = c s i) : r = s :=
  sub_eq_zero.1 (h.inj _ (by rw [map_sub, sub_eq_zero]; exact funext e))
theorem nzd {x : Fl p} (hx : x ≠ 0) : τ x ∈ nonZeroDivisors S :=
  mem_nonZeroDivisors_iff_left.2 fun s hs => h.inj _ (funext fun i => by
    have := h.lin x s i
    rw [hs, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hx)
theorem dvd {x : Fl p} (hx : x ≠ 0) (r : S) : τ x ∣ r ↔ ∀ i, x ∣ c r i := by
  refine ⟨fun ⟨s, hs⟩ i => ⟨_, by rw [hs, h.lin]⟩, fun e => ?_⟩
  choose y hy using e
  obtain ⟨K, d, hd⟩ := exists_dvd_pFlat_pow_of_ne_zero hx
  obtain ⟨s, hs⟩ := h.surj y fun k => (h.null r (K + k)).subset fun i hi hk => hi (by
    rw [hy, pow_add, hd, mul_assoc, mul_dvd_mul_iff_left hx] at hk
    exact (dvd_mul_left _ _).trans hk)
  exact ⟨s, h.ext fun i => by rw [h.lin, hs, hy]⟩
theorem as {q : Fl p} (hq : q ≠ 0) (b : S) : ∃ v, φ v = τ q ^ (p - 1) * (v + b) := by
  obtain ⟨K, hK⟩ := z_as hq
  choose v h1 h2 using hK
  obtain ⟨s, hs⟩ := h.surj (fun i => v (c b i)) fun k =>
    (h.null b (K + k)).subset fun i hi hk => hi (h2 _ _ hk)
  exact ⟨s, h.ext fun i => by rw [h.phi, ← map_pow, h.lin, map_add, hs]; exact h1 _⟩
theorem vt {ι : Type} (w : ι → S) {q : Fl p} (hq : q ≠ 0)
    (e : ∀ f, (∀ j, τ q ∣ τ f * w j) → ∀ j, τ q ^ p ∣ τ f * φ (w j)) (j : ι) : τ q ∣ w j := by
  have hp := (Fact.out : p.Prime)
  have H : ∀ k, ∃ f, f ^ p ^ k = q ∧ ∀ j, τ q ∣ τ f * w j := fun k => by
    induction k with
    | zero => exact ⟨q, by simp, fun j => dvd_mul_right _ _⟩
    | succ k ih =>
      obtain ⟨f, h1, h2⟩ := ih
      obtain ⟨g, rfl⟩ := (frobeniusEquiv (Fl p) p).surjective f
      rw [frobeniusEquiv_apply, frobenius_def] at h1 h2
      refine ⟨g, by rw [pow_succ', pow_mul, h1], fun j => (h.dvd hq _).2 fun i => ?_⟩
      have := (h.dvd (pow_ne_zero p hq) (τ (g ^ p) * φ (w j))).1 (by rw [map_pow]; exact e _ h2 j) i
      rw [h.lin, h.phi, ← mul_pow, tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pow₃,
        pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _) hp.ne_zero] at this
      rwa [h.lin, tilt_dvd_iff_nF_le]
  refine (h.dvd hq _).2 fun i => (tilt_dvd_iff_nF_le _ _).2 (not_lt.1 fun hlt => ?_)
  have h0 := tiltNorm_pos hq
  have hy := h0.trans hlt
  have h1 : nF q / nF (c (w j) i) < 1 := (div_lt_one hy).2 hlt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 h1
  obtain ⟨f, h2, h3⟩ := H k
  have h4 := (h.dvd hq _).1 (h3 j) i
  rw [h.lin, tilt_dvd_iff_nF_le, tiltNorm_mul₂, ← le_div_iff₀ hy] at h4
  have h5 := pow_le_pow_left₀ (tiltNorm_nonneg₄ _) h4 (p ^ k)
  rw [← tiltNorm_pow₃, h2] at h5
  exact absurd (h5.trans (pow_le_pow_of_le_one (by positivity) h1.le
    (Nat.lt_pow_self hp.one_lt).le)) (not_le.2 hk)
theorem vtM {q : Fl p} (hq : q ≠ 0) (W L R B : Matrix (Fin n) (Fin n) S)
    (e : W.map φ = τ q ^ (p - 1) • (L * W * R + τ q • B)) : ∃ W', W = τ q • W' ∧
      W'.map φ = L * W' * R + B := by
  choose W' hW using fun x : Fin n × Fin n => h.vt (fun x : Fin n × Fin n => W x.1 x.2) hq
    (fun f hf j => by
      have := congrFun (congrFun e j.1) j.2
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Matrix.mul_apply] at this
      rw [this, z_pS (p := p) (τ q), mul_left_comm, mul_add]
      refine mul_dvd_mul_left _ (dvd_add ?_ ((dvd_mul_right _ _).mul_left _))
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
      obtain ⟨d, hd⟩ := hf (b, a)
      exact ⟨L j.1 b * d * R a j.2, by linear_combination (L j.1 b * R a j.2) * hd⟩) x
  have e2 : W = τ q • Matrix.of fun i j => W' (i, j) := Matrix.ext fun i j => hW (i, j)
  refine ⟨_, e2, smul_cancel (pow_mem (h.nzd hq) p) ?_⟩
  rw [e2, map_smul_one, h.τφ] at e
  rw [e, z_pS (p := p) (τ q), mul_smul, smul_add (τ q), Matrix.mul_smul, Matrix.smul_mul]
theorem solve {x y : Fl p} (hx : x ≠ 0) (hy : y ≠ 0) {Z Y 𝒜 ℬ : Matrix (Fin n) (Fin n) S}
    (h1 : Z.map φ = Z * 𝒜) (h2 : Z * Y = τ x • 1) (h3 : 𝒜 * ℬ = τ y • 1) (b) :
    ∃ W : Matrix (Fin n) (Fin n) S, W.map φ = W * 𝒜 + b := by
  have hq := mul_ne_zero hx hy
  choose V hV using fun i j => h.as hq ((b * ℬ * Y) i j)
  have e : (Matrix.of V).map φ = τ (x * y) ^ (p - 1) • (Matrix.of V + b * ℬ * Y) :=
    Matrix.ext fun i j => hV i j
  obtain ⟨W, -, hW⟩ := h.vtM hq (Matrix.of V * Z) 1 𝒜 b (by
    rw [Matrix.map_mul, e, h1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc (b * ℬ), ← Matrix.mul_assoc Y, mul_comm_of_smul (h.nzd hx) h2, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc b, mul_comm_of_smul (h.nzd hy) h3,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← map_mul, Matrix.mul_assoc])
  exact ⟨W, by simpa using hW⟩
theorem dual {x y m : Fl p} (hx : x ≠ 0) (hy : y ≠ 0) {Z Y 𝒜 ℬ : Matrix (Fin n) (Fin n) S} {u : S}
    (h1 : Z.map φ = Z * 𝒜) (h2 : Z * Y = τ x • 1) (h3 : 𝒜 * ℬ = τ y • 1)
    (h4 : τ m ^ p = τ m * τ y * u) :
    ∃ Y' : Matrix (Fin n) (Fin n) S, Y'.map φ = (u • ℬ) * Y' ∧ Z * Y' = τ m • 1 := by
  have a1 : Z * 𝒜 * Y.map φ = τ x ^ p • 1 := by
    rw [← h1, ← Matrix.map_mul, h2, map_smul_one, h.τφ, Matrix.map_one _ (map_zero _) (map_one _)]
  have a2 : τ y • Y.map φ = τ x ^ (p - 1) • (ℬ * Y) := by
    apply smul_cancel (h.nzd hx)
    have := congrArg (ℬ * Y * ·) a1
    simp only [← Matrix.mul_assoc] at this
    rw [Matrix.mul_assoc ℬ, mul_comm_of_smul (h.nzd hx) h2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, mul_comm_of_smul (h.nzd hy) h3, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [this, smul_smul, mul_comm, ← z_pS (p := p), Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨W, e, hW⟩ := h.vtM hx (τ m • Y) (u • ℬ) 1 0 (by
    rw [map_smul_one, h.τφ, h4, mul_right_comm, mul_smul, a2]
    simp [smul_smul, mul_comm])
  refine ⟨W, by simpa using hW, smul_cancel (h.nzd hx) ?_⟩
  rw [← Matrix.mul_smul, ← e, Matrix.mul_smul, h2, smul_comm]
theorem kern {q : Fl p} (hq : q ≠ 0) {r ξ : S} (e : φ r = ξ * r) (h4 : τ q ^ p = τ q * ξ) :
    ∃ s, r = τ q * s ∧ φ s = s := by
  have h5 : ξ = τ q ^ (p - 1) := (mul_cancel_left_mem_nonZeroDivisors (h.nzd hq)).1 (by
    rw [← h4, z_pS (p := p) (τ q), mul_comm])
  obtain ⟨W, e, hW⟩ := h.vtM hq (Matrix.of fun _ _ : Fin 1 => r) 1 1 0 (by
    ext i j; simp [e, h5])
  exact ⟨W 0 0, congrFun (congrFun e 0) 0, by simpa using congrFun (congrFun hW 0) 0⟩
end NullSequenceCoordinates
end
end PadicHodge
end
section

open scoped Matrix Classical
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem z_complete {R : Type} [CommRing R] {a b : R} [IsAdicComplete (span {b}) R] (h1 : a ∣ b) {k : ℕ}
    (h2 : b ∣ a ^ k) : IsAdicComplete (span {a}) R := by
  have h3 : ∀ m, b ^ m ∣ a ^ ((k + 1) * m) := fun m => by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (h2.trans (pow_dvd_pow _ k.le_succ)) m
  refine complete_of _ (fun x hx => haus_dvd b fun m => (h3 m).trans (mem_span_singleton_pow_iff_pow_dvd.1 (hx _))) fun x hx => ?_
  simp only [mem_span_singleton_pow_iff_pow_dvd] at hx ⊢
  obtain ⟨L, hL⟩ := prec_dvd b (fun m => x ((k + 1) * m)) fun m =>
    (h3 m).trans (dvd_sub_comm.1 (hx _ _ (by nlinarith)))
  refine ⟨L, fun m => ?_⟩
  have := dvd_sub (hx m ((k + 1) * m) (by nlinarith)) ((pow_dvd_pow_of_dvd h1 m).trans (hL m))
  convert this using 1; ring

theorem z_iter_mul {R : Type} [CommRing R] (a : R) (i : ℕ) (x : R) :
    (AddMonoidHom.mulLeft a)^[i] x = a ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]; rfl
theorem z_surj {P S : Type} [CommRing P] [CommRing S] (a : P) (π : S) [IsAdicComplete (span {a}) P]
    [IsAdicComplete (span {π}) S] (T : P →+ S) (hT : ∀ x, T (a * x) = π * T x) (Q : S → Prop)
    (h : ∀ s, Q s → ∃ b s', Q s' ∧ s = T b + π * s') (s : S) (hs : Q s) : ∃ b, s = T b :=
  surj_iter π (AddMonoidHom.mulLeft a) (fun x => by simpa only [z_iter_mul] using sum_lim a x) T hT Q h s hs
theorem z_pi {R ι : Type} [CommRing R] (a : R) [IsAdicComplete (span {a}) R] :
    IsAdicComplete (span {fun _ : ι => a}) (ι → R) := by
  have d : ∀ m (x : ι → R), (fun _ : ι => a) ^ m ∣ x ↔ ∀ i, a ^ m ∣ x i := fun m x =>
    ⟨fun ⟨c, hc⟩ i => ⟨c i, congrFun hc i⟩, fun h => by
      choose c hc using h; exact ⟨c, funext hc⟩⟩
  refine complete_of _ (fun x hx => funext fun i => haus_dvd a fun m => (d _ _).1 (mem_span_singleton_pow_iff_pow_dvd.1 (hx m)) i)
    fun x hx => ?_
  simp only [mem_span_singleton_pow_iff_pow_dvd, d] at hx ⊢
  choose L hL using fun i => prec_dvd a (fun m => x m i) fun m => dvd_sub_comm.1 (hx m _ m.le_succ i)
  exact ⟨L, fun m i => dvd_sub_comm.1 (hL i m)⟩

section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* R) (φ' : S →+* S) (f : R →+* S) (ϖ : R)
  [IsAdicComplete (span {ϖ}) R] (hs : Function.Surjective f) (hk : ∀ r, f r = 0 ↔ ϖ ∣ r)
  (hφ : ∀ r, f (φ r) = φ' (f r)) (hϖ : φ ϖ = ϖ)
include hs hk hφ hϖ
theorem z_lift (𝒜 : Matrix (Fin n) (Fin n) R)
    (h : ∀ b, ∃ W : Matrix (Fin n) (Fin n) S, W.map φ' = W * 𝒜.map f + b) (Z₀ : Matrix (Fin n) (Fin n) S)
    (h0 : Z₀.map φ' = Z₀ * 𝒜.map f) : ∃ Z : Matrix (Fin n) (Fin n) R, Z.map φ = Z * 𝒜 ∧ Z.map f = Z₀ := by
  have h1 := z_pi (ι := Fin n) ϖ
  have h2 := z_pi (ι := Fin n) fun _ : Fin n => ϖ
  have key : ∀ (b : Matrix (Fin n) (Fin n) R) (W : Matrix (Fin n) (Fin n) S),
      W.map φ' = W * 𝒜.map f + b.map f → ∃ V b' : Matrix (Fin n) (Fin n) R, V.map f = W ∧
        b = V.map φ - V * 𝒜 + ϖ • b' := fun b W hW => by
    choose V hV using fun i j => hs (W i j)
    have e : (Matrix.of V).map f = W := Matrix.ext hV
    choose b' hb using fun i j => (hk ((b - ((Matrix.of V).map φ - Matrix.of V * 𝒜)) i j)).1 (by
      have := congrFun (congrFun hW i) j
      rw [← e, ← Matrix.map_mul] at this
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, map_sub, hφ] at this ⊢
      rw [this]; ring)
    exact ⟨_, Matrix.of b', e, sub_eq_iff_eq_add'.1 (Matrix.ext hb)⟩
  let T : (Fin n → Fin n → R) →+ (Fin n → Fin n → R) := AddMonoidHom.mk'
    (fun W i j => φ (W i j) - ∑ k, W i k * 𝒜 k j) fun a b => by
      ext i j
      simp [add_mul, Finset.sum_add_distrib]; ring
  obtain ⟨V, b, e1, e2⟩ := key 0 Z₀ (by simpa using h0)
  obtain ⟨W, hW⟩ := z_surj (fun _ _ => ϖ) (fun _ _ => ϖ) T (fun x => by
      ext i j
      simp [T, hϖ, Finset.mul_sum, mul_sub, mul_assoc]) (fun _ => True)
    (fun s _ => by
      obtain ⟨W, hW⟩ := h ((Matrix.of s).map f)
      obtain ⟨V, b, -, e⟩ := key _ W hW
      exact ⟨V, b, trivial, e⟩) b trivial
  have hW' : b = (Matrix.of W).map φ - Matrix.of W * 𝒜 := hW
  refine ⟨V + ϖ • Matrix.of W, ?_, ?_⟩
  · rw [Matrix.map_add _ (map_add φ), map_smul_one, hϖ, Matrix.add_mul, Matrix.smul_mul, ← sub_eq_zero,
      e2, hW', smul_sub]
    abel
  · rw [Matrix.map_add _ (map_add f), map_smul_one, (hk _).2 dvd_rfl, e1, zero_smul, add_zero]
omit hs hφ hϖ in
theorem z_unit (a : Matrix (Fin n) (Fin n) R) (h : a.map f = 1) : ∃ b, a * b = 1 := by
  obtain ⟨y, hy⟩ := (hk (a.det - 1)).1 (by
    rw [map_sub, RingHom.map_det, RingHom.mapMatrix_apply, h]; simp)
  have := Ideal.mem_jacobson_bot.1
    (IsAdicComplete.le_jacobson_bot (span {ϖ}) (mem_span_singleton_self ϖ)) y
  rw [← hy, sub_add_cancel] at this
  exact ⟨_, Matrix.mul_nonsing_inv a this⟩
end

theorem zlift : T.FrobeniusMatrixLifting p := by
  intro A _ _ hA n h N ϖ 𝒜 ℬ Z₀ Y₀ h1 ⟨k, h2⟩ e1 e2 e3
  have hC := coord (p := p) A hA
  obtain ⟨I, c, hc⟩ := hC.exW ϖ h1 ⟨k, h2⟩
  have := hA.2
  have cA : IsAdicComplete (span {ϖ}) A := z_complete h1 h2
  have := hC.complete
  have : IsAdicComplete (span {(p : AinfWithCoefficients p A)}) (AinfWithCoefficients p A) := complete_span ((J0 p).map (iR p A)) (by
    rw [← map_natCast (iR p A)]
    exact mem_map_of_mem (iR p A) (mem_sup_left (mem_span_singleton_self (p : Ainf p))))
  have h1' : aR p A ϖ ∣ p := by simpa using map_dvd (aR p A) h1
  have cR : IsAdicComplete (span {aR p A ϖ}) (AinfWithCoefficients p A) :=
    z_complete h1' (k := k) (by simpa using map_dvd (aR p A) h2)
  have nz : ∀ r, aR p A ϖ * r = 0 → r = 0 := fun r hr => by
    obtain ⟨J, e, c', hc'⟩ := hC.ex
    obtain ⟨d, hd⟩ := h1'
    refine hc'.inj (funext fun i => ?_)
    have := hc'.lin p r i
    rw [map_natCast, hd, mul_right_comm, hr, zero_mul, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this.symm).resolve_left (WittVector.p_nonzero p _)
  have φa : ∀ a, (mφ p A).R (aR p A a) = aR p A a := fun a => Mor.morphism_map_coeff _ a
  have φi : ∀ a, (mφ p A).R (iR p A a) = iR p A (φA a) := fun a => Mor.morphism_map_ainf _ a
  let f := Ideal.Quotient.mk (span {aR p A ϖ})
  have hk : ∀ r, f r = 0 ↔ aR p A ϖ ∣ r := fun r => by
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  let φ' := Ideal.quotientMap (span {aR p A ϖ}) (mφ p A).R (I := span {aR p A ϖ})
    (by simp [span_le, φa])
  have hφ : ∀ r, f ((mφ p A).R r) = φ' (f r) := fun _ => rfl
  let τ : Fl p →* _ := (f.comp (iR p A)).toMonoidHom.comp (WittVector.teichmuller p)
  have hτ : ∀ a, f (iR p A a) = τ (c0 a) := fun a => by
    obtain ⟨b, hb⟩ := split_p a
    conv_lhs => rw [hb, map_add, map_add, map_mul, map_mul, map_natCast, (hk _).2 h1', zero_mul, add_zero]
    rfl
  let c' : _ →+ I → Fl p := QuotientAddGroup.lift (span {aR p A ϖ}).toAddSubgroup c
    fun r hr => (hc.ker r).2 (mem_span_singleton.1 hr)
  have hc' : ∀ r, c' (f r) = c r := fun _ => rfl
  have W : NullSequenceCoordinates φ' τ c' :=
    { inj := fun r hr => by
        obtain ⟨r, rfl⟩ := hs r; exact (hk r).2 ((hc.ker r).1 hr)
      lin := fun b r i => by
        obtain ⟨r, rfl⟩ := hs r
        exact (hc.lin (tm b) r i).trans (congrArg (· * _) (coeffZero_teichmuller b))
      phi := fun r i => by obtain ⟨r, rfl⟩ := hs r; exact hc.phi r i
      τφ := fun b => by
        rw [← coeffZero_teichmuller b, ← hτ, ← hφ, φi, hτ, hτ, ← map_pow]; rfl
      null := fun r => by obtain ⟨r, rfl⟩ := hs r; exact hc.null r
      surj := fun b hb => let ⟨r, hr⟩ := hc.surj b hb; ⟨f r, hr⟩ }
  have m1 : ∀ X Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), (∀ i j, aR p A ϖ ∣ (X - Y) i j) ↔ X.map f = Y.map f :=
    fun X Y => by simp only [← hk, Matrix.sub_apply, map_sub, sub_eq_zero, ← Matrix.ext_iff, Matrix.map_apply]
  have m2 : ∀ X : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), (X.map (mφ p A).R).map f = (X.map f).map φ' :=
    fun _ => rfl
  have m3 : ∀ a : Ainf p, (iR p A a • (1 : Matrix (Fin n) (Fin n) _)).map f = τ (c0 a) • 1 := fun a => by
    rw [map_smul_one, hτ, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [m1, m2, Matrix.map_mul] at e2
  rw [m1, ← map_pow, m3, Matrix.map_mul] at e3
  rw [← map_pow] at e1
  have e4 := congrArg (·.map f) e1
  simp only [Matrix.map_mul, m3] at e4
  have n1 : c0 (tm (pb p) ^ N) ≠ 0 := by rw [map_pow, coeffZero_teichmuller]; exact pow_ne_zero _ pFlat_ne_zero₇
  have n2 : c0 (xi p ^ h) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ c0_xi_ne
  have n3 : c0 (mu1 p ^ h) ≠ 0 := by
    rw [map_pow, mu1, coeffZero_teichmuller_sub_one]
    exact pow_ne_zero _ (sub_ne_zero.2 fun e => fl1.ep.2 (by rw [e, map_one]))
  obtain ⟨u, hu⟩ := (ai (p := p)).mu.symm
  have hμ : φA (mu1 p ^ h) = mu1 p ^ h * xi p ^ h * (u ^ h).val := by
    rw [map_pow, Units.val_pow_eq_pow_val, ← mul_pow, ← mul_pow, hu]
    simp [mu, mu1, φA, WittVector.map_teichmuller, frobenius_def]
  have hμ' : τ (c0 (mu1 p ^ h)) ^ p = τ (c0 (mu1 p ^ h)) * τ (c0 (xi p ^ h)) * f (iR p A (u ^ h).val) := by
    rw [← W.τφ, ← hτ, ← hτ, ← hφ, φi, hμ, map_mul, map_mul, map_mul, map_mul]
  obtain ⟨Z, z1, z2⟩ := z_lift _ φ' f _ hs hk hφ (φa ϖ) 𝒜 (W.solve n1 n2 e2 e3 e4) _ e2
  obtain ⟨Y', y1, y2⟩ := W.dual n1 n2 e2 e3 e4 hμ'
  have y3 : Y'ᵀ.map φ' = Y'ᵀ * (iR p A (u ^ h).val • ℬ)ᵀ.map f := by
    rw [Matrix.transpose_map, y1, Matrix.transpose_mul, Matrix.transpose_map, map_smul_one]
  obtain ⟨Y, y4, y5⟩ := z_lift _ φ' f _ hs hk hφ (φa ϖ) (iR p A (u ^ h).val • ℬ)ᵀ
    (W.solve n3 n2 y3 (Y := (Z₀.map f)ᵀ) (ℬ := (f (iR p A (u ^ h)⁻¹.val) • 𝒜.map f)ᵀ)
      (by rw [← Matrix.transpose_mul, y2]; simp) (by
        rw [Matrix.transpose_map, ← Matrix.transpose_mul, map_smul_one, Matrix.smul_mul, Matrix.mul_smul,
          e4, smul_smul, ← map_mul, ← map_mul, Units.inv_mul]
        simp)) _ y3
  have y6 : (Z * Yᵀ).map (mφ p A).R = iR p A (xi p ^ h * (u ^ h).val) • (Z * Yᵀ) := by
    rw [Matrix.map_mul, z1, Matrix.transpose_map, y4, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc 𝒜, Matrix.mul_smul, e1, smul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, map_mul, mul_comm]
  have ker : ∀ r, (mφ p A).R r = iR p A (xi p ^ h * (u ^ h).val) * r → iR p A (mu1 p ^ h) ∣ r :=
    fun r hr => by
    obtain ⟨a, ha⟩ := z_surj ϖ (aR p A ϖ) ((AddMonoidHom.mulLeft (iR p A (mu1 p ^ h))).comp
      (aR p A).toAddMonoidHom) (fun x => by simp [mul_left_comm])
      (fun r => (mφ p A).R r = iR p A (xi p ^ h * (u ^ h).val) * r) (fun s hs' => by
        obtain ⟨t, t1, t2⟩ := W.kern n3 (r := f s) (ξ := f (iR p A (xi p ^ h * (u ^ h).val)))
          (by rw [← hφ, hs', map_mul]) (by rw [hμ', map_mul, map_mul, hτ (xi p ^ h), mul_assoc])
        obtain ⟨t, rfl⟩ := hs t
        obtain ⟨a, ha⟩ := hc.coef t fun i => (W.phi (f t) i).symm.trans (congrArg (c' · i) t2)
        obtain ⟨s', e⟩ := (hk (s - iR p A (mu1 p ^ h) * aR p A a)).1 (by
          rw [map_sub, t1, map_mul, hτ, ← mul_sub, ← map_sub, (hk _).2 ha, mul_zero])
        refine ⟨a, s', sub_eq_zero.1 (nz _ ?_), sub_eq_iff_eq_add'.1 e⟩
        have e' := congrArg (mφ p A).R e
        rw [map_sub, map_mul, map_mul, φa, φa, φi, hs', hμ, mul_assoc (mu1 p ^ h),
          map_mul _ (mu1 p ^ h)] at e'
        linear_combination iR p A (xi p ^ h * (u ^ h).val) * e - e') r hr
    exact ⟨_, ha⟩
  choose a ha using fun i j => ker ((Z * Yᵀ) i j) (congrFun (congrFun y6 i) j)
  have a1 : Z * Yᵀ = iR p A (mu1 p ^ h) • Matrix.of a := Matrix.ext ha
  obtain ⟨b, hb⟩ := z_unit f _ hk (Matrix.of a) (smul_cancel (W.nzd n3) (by
    rw [← hτ, ← map_smul_one, ← a1, Matrix.map_mul, z2, Matrix.transpose_map, y5,
      Matrix.transpose_transpose, y2, hτ]))
  exact ⟨Z, Yᵀ * b, z1, by rw [← Matrix.mul_assoc, a1, Matrix.smul_mul, hb, map_pow], (m1 _ _).2 z2⟩
end
end PadicHodge
end
section

open Ideal Polynomial
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem D_loc : IsLocalization.Away (xiBdRPlus p) (BdR p) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers (xiBdRPlus p)) (deRhamSubmonoid p) ?_ ?_).2
    inferInstance
  · exact Submonoid.powers_le.2 (Submonoid.subset_closure ⟨_, kerP_eq, rfl⟩)
  · intro n hn
    induction hn using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨_, Submonoid.mem_powers _, map_dvd (algebraMap (AinfP p) (BdRPlus p))
        (span_singleton_eq_span_singleton.1 (ha.symm.trans kerP_eq)).dvd⟩
    | one => exact ⟨1, one_mem _, dvd_rfl⟩
    | mul x y _ _ a b =>
      obtain ⟨m, h1, h2⟩ := a
      obtain ⟨m', h1', h2'⟩ := b
      exact ⟨_, mul_mem h1 h1', mul_dvd_mul h2 h2'⟩

theorem thetaBdR_padicInt (a : ℤ_[p]) : thD p (aD p (algebraMap _ _ a)) = algebraMap ℚ_[p] ℂ_[p] a :=
  (thetaBdR_ainfToBdRPlus _).trans (θ_alg a)
variable (p) in
def qD : ℚ_[p] →+* BdRPlus p := IsLocalization.lift (M := nonZeroDivisors ℤ_[p])
  (g := (aD p).comp (algebraMap ℤ_[p] _)) fun y => (D_unit _).2 (by
    rw [RingHom.comp_apply, thetaBdR_padicInt]
    simp)
theorem qD_eq_aD_algebraMap (a : ℤ_[p]) : qD p a = aD p (algebraMap _ _ a) := IsLocalization.lift_eq _ a
theorem padic_ringHom_ext_padicInt {T : Type} [CommRing T] {f g : ℚ_[p] →+* T} (h : ∀ a : ℤ_[p], f a = g a) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext h)
theorem thetaBdR_padicToBdRPlus (a : ℚ_[p]) : thD p (qD p a) = algebraMap _ _ a :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := (thD p).comp (qD p)) fun a => by
    rw [RingHom.comp_apply, qD_eq_aD_algebraMap, thetaBdR_padicInt]) a
theorem galois_padicToBdRPlus (g : Γ p) (a : ℚ_[p]) : σDp g (qD p a) = qD p a :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := (σDp g).comp (qD p)) fun a => by
    rw [RingHom.comp_apply, qD_eq_aD_algebraMap, galois_ainfToBdRPlus, AlgHom.commutes]) a
instance : Algebra ℚ_[p] (BdRPlus p) := (qD p).toAlgebra
def thA : BdRPlus p →ₐ[ℚ_[p]] ℂ_[p] := ⟨thD p, thetaBdR_padicToBdRPlus⟩
def σDa (g : Γ p) : BdRPlus p →ₐ[ℚ_[p]] BdRPlus p := ⟨σDp g, galois_padicToBdRPlus g⟩

theorem int_inj {x y : BdRPlus p} (hx : IsIntegral ℚ_[p] x) (hy : IsIntegral ℚ_[p] y)
    (h : thD p x = thD p y) : x = y := by
  by_contra h0
  exact (D_unit _).1 ((hx.sub hy).isUnit (sub_ne_zero.2 h0)) (by rw [map_sub, h, sub_self])
theorem int_surj (a : Qp p) : ∃ x : BdRPlus p, IsIntegral ℚ_[p] x ∧ thD p x = a := by
  have hi : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  obtain ⟨b, hb⟩ := thetaBdR_surjective (a : ℂ_[p])
  have e : ∀ P : ℚ_[p][X], thD p ((P.map (algebraMap _ _)).eval b) = ((aeval a P : Qp p) : ℂ_[p]) := fun P => by
    rw [eval_map_algebraMap]
    refine (aeval_algHom_apply thA b P).symm.trans ?_
    rw [show thA b = algebraMap (Qp p) ℂ_[p] a from hb, aeval_algebraMap_apply]; rfl
  obtain ⟨x, h1, h2⟩ := HenselianRing.is_henselian (I := span {xiBdRPlus p}) _
    ((minpoly.monic hi).map (algebraMap ℚ_[p] (BdRPlus p))) b
    (mem_span_singleton.2 ((thetaBdR_eq_zero_iff_xi_dvd _).1 (by rw [e, minpoly.aeval]; rfl))) (by
      refine IsUnit.map _ ((D_unit _).2 ?_)
      rw [derivative_map, e]
      exact fun h => (Algebra.IsSeparable.isSeparable ℚ_[p] a).aeval_derivative_ne_zero
        (minpoly.aeval _ _) (coe_inj h))
  refine ⟨x, ⟨_, minpoly.monic hi, by rwa [← eval_map]⟩, ?_⟩
  have := (thetaBdR_eq_zero_iff_xi_dvd _).2 (mem_span_singleton.1 h2)
  rw [map_sub, sub_eq_zero] at this
  rw [this, hb]
theorem ex_alg : ∃ f : Qp p →+* BdRPlus p, IsAlg f := by
  choose f h1 h2 using int_surj (p := p)
  refine ⟨⟨⟨⟨f, int_inj (h1 _) isIntegral_one (by rw [h2, map_one]; rfl)⟩, fun a b =>
    int_inj (h1 _) ((h1 _).mul (h1 _)) (by simp [h2, PadicComplex.coe_eq])⟩,
    int_inj (h1 _) isIntegral_zero (by rw [h2, map_zero]; rfl), fun a b =>
    int_inj (h1 _) ((h1 _).add (h1 _)) (by simp [h2, PadicComplex.coe_eq])⟩, h2, fun a => ?_⟩
  refine int_inj (h1 _) (qD_eq_aD_algebraMap a ▸ isIntegral_algebraMap) ?_
  rw [thetaBdR_padicInt]; exact h2 _
variable (p) in
def fD : Qp p →+* BdRPlus p := ex_alg.choose
theorem coe_algClosureToBdRPlus : ⇑(fD p) = algClosureToBdRPlus p := by rw [algClosureToBdRPlus, dif_pos ex_alg]; rfl
theorem thetaBdR_algClosureToBdRPlus (a : Qp p) : thD p (fD p a) = a := ex_alg.choose_spec.1 a
theorem algClosureToBdRPlus_padicInt (a : ℤ_[p]) : fD p (algebraMap _ _ a) = aD p (algebraMap _ _ a) := ex_alg.choose_spec.2 a
theorem algClosureToBdRPlus_padic (a : ℚ_[p]) : fD p (algebraMap _ _ a) = qD p a :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := (fD p).comp (algebraMap _ _)) fun a => by
    rw [RingHom.comp_apply, qD_eq_aD_algebraMap]; exact algClosureToBdRPlus_padicInt a) a
def algClosureToBdRPlusAlgHom : Qp p →ₐ[ℚ_[p]] BdRPlus p := ⟨fD p, algClosureToBdRPlus_padic⟩
theorem isIntegral_algClosureToBdRPlus (a : Qp p) : IsIntegral ℚ_[p] (fD p a) := (Algebra.IsIntegral.isIntegral a).map algClosureToBdRPlusAlgHom
theorem galois_algClosureToBdRPlus (g : Γ p) (a : Qp p) : σDp g (fD p a) = fD p (g a) :=
  int_inj ((isIntegral_algClosureToBdRPlus a).map (σDa g)) (isIntegral_algClosureToBdRPlus _) (by rw [thetaBdR_galois, thetaBdR_algClosureToBdRPlus, thetaBdR_algClosureToBdRPlus, σC_coe])

section abstr
variable {A B : Type} [CommRing A] [CommRing B] (a : A →+* B) (ξ : A) (s : B) (hs : (p : B) * s = 1)
include hs
theorem pow_int (x z : A) (e κ N : ℕ) (hN : κ * (e + 1) ≤ N) :
    ∃ r d, (a x + s ^ e * a (ξ * z)) ^ p ^ N = a r + a ξ ^ κ * d := by
  have hp : p.Prime := Fact.out
  rw [add_comm, add_pow]
  refine Finset.sum_induction _ (fun y => ∃ r d, y = a r + a ξ ^ κ * d) ?_ ⟨0, 0, by simp⟩ fun j hj => ?_
  · rintro _ _ ⟨r, d, rfl⟩ ⟨r', d', rfl⟩
    exact ⟨r + r', d + d', by rw [map_add]; ring⟩
  by_cases h : κ ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨0, _, by rw [map_zero, zero_add, map_mul, mul_left_comm, mul_pow, pow_add, mul_assoc, mul_assoc,
      mul_assoc]⟩
  obtain ⟨c, hc⟩ : p ^ (e * j) ∣ (p ^ N).choose j := by
    rcases eq_or_ne j 0 with rfl | h0
    · simp
    have hj := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne', Nat.factorization_choose_prime_pow hp hj h0]
    have := Nat.factorization_lt p h0
    have : j * (e + 1) ≤ κ * (e + 1) := Nat.mul_le_mul_right _ (by omega)
    have : j * (e + 1) = e * j + j := by ring
    omega
  refine ⟨(ξ * z) ^ j * x ^ (p ^ N - j) * c, 0, ?_⟩
  have : ((p : B) * s) ^ (e * j) = 1 := by rw [hs, one_pow]
  simp only [hc, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] at this ⊢
  linear_combination (a ξ ^ j * a z ^ j * a x ^ (p ^ N - j) * c) * this

theorem as_step (hi : ∀ r, a ξ ∣ a r → ξ ∣ r) (hu : ∀ z : A, IsUnit (1 - p * z)) (x α : A) (w d₀ : B)
    (c κ N : ℕ) (hN : κ * (c + 2) < N) (hw : w ^ p ^ N - p * w = s ^ c * a α + a ξ ^ κ * d₀)
    (h0 : a ξ ∣ w - a x) (i : ℕ) (hi' : i < κ) :
    ∃ z d, w = a x + s ^ (c + 1) * a (ξ * z) + a ξ ^ (i + 1) * d := by
  have hp : p.Prime := Fact.out
  induction i with
  | zero => obtain ⟨d, hd⟩ := h0; exact ⟨0, d, by simp; linear_combination hd⟩
  | succ i ih =>
    obtain ⟨z, d, e⟩ := ih (by omega)
    obtain ⟨r, d', e'⟩ := pow_int a ξ s hs x z (c + 1) κ N hN.le
    set y := a x + s ^ (c + 1) * a (ξ * z) with hy
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by
      have : 1 * 2 ≤ κ * (c + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, κ = i + 2 + k := ⟨κ - (i + 2), by omega⟩
    obtain ⟨t, ht⟩ := Polynomial.powAddExpansion y (a ξ ^ (i + 1) * d) (p ^ (M + 2))
    obtain ⟨t', ht'⟩ : a ξ ∣ y ^ (p ^ (M + 2) - 1) - a x ^ (p ^ (M + 2) - 1) :=
      Dvd.dvd.trans ⟨s ^ (c + 1) * a z, by rw [hy, map_mul]; ring⟩ (sub_dvd_pow_sub_pow _ _ _)
    obtain ⟨u, hu⟩ := hu (p ^ M * x ^ (p ^ (M + 2) - 1))
    have h1 := congrArg a u.inv_mul
    rw [hu] at h1
    generalize ((u⁻¹ : Aˣ) : A) = v at h1
    simp only [map_mul, map_sub, map_pow, map_natCast, map_one] at h1
    have h2 : ∀ n, ((p : B) * s) ^ n = 1 := fun n => by rw [hs, one_pow]
    obtain ⟨D, hD⟩ : ∃ D, s ^ (c + 1) * a (ξ * z) + a ξ ^ (i + 1) * d =
        s ^ (c + 1) * a (ξ * z + v * (p ^ c * r - p ^ (c + 1) * x - ξ * z - α)) + a ξ ^ (i + 2) * D := by
      have h3 : p * (1 - p * (p ^ M * a x ^ (p ^ (M + 2) - 1))) * (a ξ ^ (i + 1) * d) =
          a r - p * y - s ^ c * a α + a ξ ^ (i + 2) * (a ξ ^ k * (d' - d₀) + p ^ (M + 2) * t' * d +
            t * a ξ ^ i * d ^ 2) := by
        rw [e, ht, e'] at hw
        push_cast at hw
        linear_combination -hw + (p : B) ^ (M + 2) * a ξ ^ (i + 1) * d * ht'
      refine ⟨s * a v * (a ξ ^ k * (d' - d₀) + p ^ (M + 2) * t' * d + t * a ξ ^ i * d ^ 2), ?_⟩
      simp only [map_mul, map_add, map_sub, map_pow, map_natCast, hy] at h3 ⊢
      linear_combination s * a v * h3 - (a ξ ^ (i + 1) * d * p * s) * h1 - a ξ ^ (i + 1) * d * hs
        - s * a v * a r * h2 c + a v * a x * (h2 (c + 1) - hs)
        - (a v * a ξ * a z * s ^ (c + 1)) * hs
    generalize ξ * z + _ = R at hD
    obtain ⟨d₁, hd₁⟩ := h0
    obtain ⟨z', rfl⟩ := hi R ⟨p ^ (c + 1) * (d₁ - a ξ ^ (i + 1) * D), by
      rw [hy] at e
      linear_combination (p : B) ^ (c + 1) * (hd₁ - e - hD) - a R * h2 (c + 1)⟩
    exact ⟨z', D, by rw [hy] at e; linear_combination e + hD⟩
end abstr

theorem ex_int (κ : ℕ) (α : Qp p) (hα : ‖α‖ ≤ 1) : ∃ (β : Qp p) (r : Ainf p) (d : BdRPlus p),
    ‖β - α‖ ≤ ‖(p : Qp p)‖ ∧ fD p β = aD p r + xiBdRPlus p ^ κ * d := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := isUnit_p_bdRPlus (p := p)
  have hs : (p : BdRPlus p) * (u⁻¹ : _ˣ) = 1 := by rw [← hu, Units.mul_inv]
  rcases κ with _ | κ
  · exact ⟨α, 0, fD p α, by simp, by simp⟩
  obtain ⟨c, r, d, e⟩ := D_bdd (fD p α) (κ + 1)
  set N := (κ + 1) * (c + 2) + 1 with hN
  have h1 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ p ^ N - C (p : Qp p) * X - C α) (by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast (by omega : p ^ N ≠ 0)
    · rw [degree_X_pow]; exact degree_linear_le.trans_lt (by exact_mod_cast h1))
  have hw : w ^ p ^ N = p * w + α := by
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hw; linear_combination hw
  have hp1 : ‖(p : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hw1 : ‖w‖ ≤ 1 := by
    by_contra! h
    have := IsUltrametricDist.norm_add_le_max (p * w) α
    rw [← hw, norm_pow, norm_mul] at this
    have h2 : ‖w‖ < ‖w‖ ^ p ^ N := by simpa using pow_lt_pow_right₀ h h1
    exact (h2.trans_le this).not_ge (max_le (mul_le_of_le_one_left (norm_nonneg _) hp1) (hα.trans h.le))
  obtain ⟨x, hx⟩ := θ_surj (p := p) ⟨w, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
  have h2 : ∀ n, ((p : BdRPlus p) * (u⁻¹ : _ˣ)) ^ n = 1 := fun n => by rw [hs, one_pow]
  obtain ⟨z, d', e'⟩ := as_step (aD p) (xi p) _ hs (fun _ => xi_dvd_of_xi_dvd_ainfToBdRPlus) (fun z => (A_unit _).2 (by
    rw [map_sub, map_mul, c0_p, map_one, zero_mul, sub_zero]; exact isUnit_one))
    x r (fD p w) ((u⁻¹ : _ˣ) ^ c * d) c (κ + 1) N (by omega) (by
      have := congrArg (fD p) hw
      simp only [map_add, map_mul, map_pow, map_natCast] at this
      linear_combination this + ((u⁻¹ : _ˣ) : BdRPlus p) ^ c * e - fD p α * h2 c)
    ((thetaBdR_eq_zero_iff_xi_dvd _).1 (by rw [map_sub, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, hx, sub_self])) κ (by omega)
  obtain ⟨r', d'', e''⟩ := pow_int (aD p) (xi p) _ hs x z (c + 1) (κ + 1) N (Nat.le_succ _)
  obtain ⟨t, ht⟩ : xiBdRPlus p ^ (κ + 1) ∣ fD p w ^ p ^ N - (aD p x + (u⁻¹ : _ˣ) ^ (c + 1) * aD p (xi p * z)) ^ p ^ N :=
    Dvd.dvd.trans ⟨d', by linear_combination e'⟩ (sub_dvd_pow_sub_pow _ _ _)
  refine ⟨w ^ p ^ N, r', d'' + t, ?_, by rw [map_pow]; linear_combination ht + e''⟩
  rw [hw, add_sub_cancel_right, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hw1

theorem exists_algClosure_approx_teichmuller (x : Fl p) (κ m : ℕ) : ∃ a r d, aD p (tm x) - fD p a = p ^ m * aD p r + xiBdRPlus p ^ κ * d := by
  obtain ⟨α, hα⟩ := exists_padicAlgClosure_norm_sub_lt ((rt (m + κ) x).untilt : ℂ_[p]) (norm_p_padicComplex_pos (p := p))
  have npQ : ‖(p : Qp p)‖ = ‖(p : ℂ_[p])‖ := by rw [← PadicComplex.norm_extends]; simp
  obtain ⟨β, r, d, h1, e⟩ := ex_int (κ + 1) α (by
    rw [← PadicComplex.norm_extends, ← sub_sub_cancel ((rt (m + κ) x).untilt : ℂ_[p]) α, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nOC _)
      (by rw [norm_neg]; exact hα.le.trans norm_p_lt.le)))
  have h2 := congrArg (thD p) e
  rw [thetaBdR_algClosureToBdRPlus, map_add, pow_succ', mul_assoc, map_mul, thetaBdR_xi, zero_mul, add_zero, thetaBdR_ainfToBdRPlus] at h2
  have h3 : θ p (tm (rt (m + κ) x) - r) ∈ span {(p : PadicComplexIntegers₃ p)} ^ 1 := by
    rw [mem_span_p_pow_iff_norm_le, map_sub, theta_teichmuller_eq_untilt₂, pow_one]
    push_cast
    rw [← h2, ← sub_add_sub_cancel _ (α : ℂ_[p])]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα.le ?_)
    rwa [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, norm_sub_rev, ← npQ]
  obtain ⟨o, ho⟩ := mem_span_singleton_pow_iff_pow_dvd.1 h3
  obtain ⟨o, rfl⟩ := θ_surj o
  have h4 : tm (rt (m + κ) x) - r ∈ J0 p := by
    have : tm (rt (m + κ) x) - r - p * o ∈ J0 p := mem_sup_right (show θ p _ = 0 by
      rw [map_sub, ho]; simp)
    simpa using add_mem this (mul_mem_right o _ p_mem_J)
  have h5 := SModEq.pow_pow_add_one (p_mem_J (p := p)) (m := m + κ) (SModEq.sub_mem.2 h4)
  rw [SModEq.sub_mem, ← map_pow, tiltRoot_pow₂] at h5
  obtain ⟨y, z, e'⟩ := J_pow_xi (k := m) (m := κ + 1) h5
  obtain ⟨t, ht⟩ : xiBdRPlus p ^ (κ + 1) ∣ fD p β ^ p ^ (m + κ) - aD p r ^ p ^ (m + κ) :=
    Dvd.dvd.trans ⟨d, by linear_combination e⟩ (sub_dvd_pow_sub_pow _ _ _)
  have := congrArg (aD p) e'
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at this
  exact ⟨β ^ p ^ (m + κ), y, xiBdRPlus p * (aD p z - t), by rw [map_pow]; linear_combination this - ht⟩

theorem dens_A (κ m : ℕ) (x : Ainf p) : ∃ a r d, aD p x - fD p a = p ^ m * aD p r + xiBdRPlus p ^ κ * d := by
  induction m generalizing x with
  | zero => exact ⟨0, x, 0, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := split_p x
    obtain ⟨a, r, d, e⟩ := exists_algClosure_approx_teichmuller (c0 x) κ (m + 1)
    obtain ⟨a', r', d', e'⟩ := ih b
    have := congrArg (aD p) hb
    refine ⟨a + p * a', r + r', d + p * d', ?_⟩
    simp only [map_add, map_mul, map_natCast] at this ⊢
    linear_combination this + e + p * e'

theorem dens_D (x : BdRPlus p) (κ m : ℕ) : ∃ a r d, x - fD p a = p ^ m * aD p r + xiBdRPlus p ^ κ * d := by
  obtain ⟨c, r, d, e⟩ := D_bdd x κ
  obtain ⟨a, r', d', e'⟩ := dens_A κ (m + c) r
  obtain ⟨u, hu⟩ := (isUnit_p_bdRPlus (p := p)).pow c
  refine ⟨a / p ^ c, r', u⁻¹ * (d + d'), u.isUnit.mul_left_cancel ?_⟩
  have h1 : fD p a = p ^ c * fD p (a / p ^ c) := by
    rw [← map_natCast (fD p), ← map_pow, ← map_mul, mul_div_cancel₀]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := u.mul_inv
  rw [hu] at h2 ⊢
  linear_combination e + e' + h1 - xiBdRPlus p ^ κ * (d + d') * h2
end
end PadicHodge.G
end

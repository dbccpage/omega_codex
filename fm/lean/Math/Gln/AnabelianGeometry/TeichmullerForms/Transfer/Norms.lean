import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Bounded.Density
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F} {t t' : Set F}
  {s f g : F} {z : Point F} {v : AbsoluteValue Qbar ℝ} {c c' : ℝ}

namespace Dominated

theorem nonneg (h : Dominated v t c f) : 0 ≤ c := by
  obtain ⟨_, _, _, _, _, h⟩ := h (Classical.arbitrary _)
  exact (v.nonneg _).trans h

theorem nonempty (h : Dominated v t c f) : t.Nonempty := (h (Classical.arbitrary _)).imp fun _ h => h.1

theorem mono (h : Dominated v t c f) (hc : c ≤ c') : Dominated v t c' f := fun z =>
  let ⟨s, hs, a, ha, e, h⟩ := h z
  ⟨s, hs, a, ha, e, h.trans hc⟩

theorem mono_set (h : Dominated v t c f) (ht : t ⊆ t') : Dominated v t' c f := fun z =>
  (h z).imp fun _ h => ⟨ht h.1, h.2⟩

theorem zero (ht : t.Nonempty) (hc : 0 ≤ c) : Dominated v t c (0 : F) := fun z =>
  ht.imp fun s hs => ⟨hs, 0, zero_mem _, by simp, by simpa⟩

theorem of_mem (hs : s ∈ t) : Dominated v t 1 s := fun z => ⟨s, hs, 1, one_mem _, by simp, by simp⟩

theorem smul (h : Dominated v t c f) (a : Qbar) : Dominated v t (v a * c) (a • f) := fun z => by
  obtain ⟨s, hs, b, hb, rfl, h⟩ := h z
  refine ⟨s, hs, a • b, z.smul_mem a hb, by simp, ?_⟩
  rw [z.value_smul, map_mul]
  gcongr

theorem neg (h : Dominated v t c f) : Dominated v t c (-f) := by simpa using h.smul (-1)

theorem mul (hf : Dominated v t c f) (hg : Dominated v t' c' g) : Dominated v (t * t') (c * c') (f * g) := by
  intro z
  obtain ⟨s, hs, a, ha, e, h⟩ := hf z
  obtain ⟨s', hs', b, hb, e', h'⟩ := hg z
  refine ⟨s * s', Set.mul_mem_mul hs hs', a * b, mul_mem ha hb, by rw [e, e']; ring, ?_⟩
  rw [z.value_mul ha hb, map_mul]
  exact mul_le_mul h h' (v.nonneg _) hf.nonneg

theorem pow (h : Dominated v t c f) (n : ℕ) : Dominated v (t ^ n) (c ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using of_mem (v := v) (Set.one_mem_one (α := F))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem trans (h : Dominated v t c f) (ht : ∀ s ∈ t, Dominated v t' c' s) : Dominated v t' (c * c') f := by
  intro z
  obtain ⟨s, hs, a, ha, e, h₁⟩ := h z
  obtain ⟨s', hs', b, hb, e', h₂⟩ := ht s hs z
  refine ⟨s', hs', a * b, mul_mem ha hb, by rw [e, e', mul_assoc], ?_⟩
  rw [z.value_mul ha hb, map_mul]
  exact mul_le_mul h₁ h₂ (v.nonneg _) h.nonneg

private theorem total (v : AbsoluteValue Qbar ℝ) (z : Point F) (f g : F) :
    ∃ r ∈ z.ring, v (z r) ≤ 1 ∧ (f = r * g ∨ g = r * f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, zero_mem _, by simp, by simp⟩
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, zero_mem _, by simp, by simp⟩
  by_cases h : f / g ∈ z.ring
  · rcases le_or_gt (v (z (f / g))) 1 with h₁ | h₁
    · exact ⟨f / g, h, h₁, .inl (by field_simp)⟩
    · refine ⟨(f / g)⁻¹, z.inv_mem (v.pos_iff.1 (one_pos.trans h₁)), ?_, .inr (by field_simp)⟩
      rw [z.value_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ h₁.le
  · refine ⟨(f / g)⁻¹, (z.ring.mem_or_inv_mem _).resolve_left h, ?_, .inr (by field_simp)⟩
    rw [z.value_inv, z.value_of_notMem h]
    simp

private theorem exists_add_eq (hf : Dominated v t c f) (hg : Dominated v t c' g) (z : Point F) :
    ∃ s ∈ t, ∃ a ∈ z.ring, ∃ b ∈ z.ring, f + g = (a + b) * s ∧ v (z a) ≤ c ∧ v (z b) ≤ c' := by
  obtain ⟨s, hs, a, ha, rfl, h⟩ := hf z
  obtain ⟨s', hs', b, hb, rfl, h'⟩ := hg z
  obtain ⟨r, hr, h₁, e⟩ := total v z s s'
  have key : ∀ a ∈ z.ring, v (z (a * r)) ≤ v (z a) := fun a ha => by
    rw [z.value_mul ha hr, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) h₁
  rcases e with rfl | rfl
  · exact ⟨s', hs', a * r, mul_mem ha hr, b, hb, by ring, (key a ha).trans h, h'⟩
  · exact ⟨s, hs, a, ha, b * r, mul_mem hb hr, by ring, h, (key b hb).trans h'⟩

theorem add (hf : Dominated v t c f) (hg : Dominated v t c' g) : Dominated v t (c + c') (f + g) := by
  intro z
  obtain ⟨s, hs, a, ha, b, hb, e, h, h'⟩ := exists_add_eq hf hg z
  exact ⟨s, hs, a + b, add_mem ha hb, e, z.value_add ha hb ▸ (v.add_le _ _).trans (add_le_add h h')⟩

theorem add_of_isNonarchimedean (hf : Dominated v t c f) (hv : IsNonarchimedean v) (hg : Dominated v t c g) :
    Dominated v t c (f + g) := by
  intro z
  obtain ⟨s, hs, a, ha, b, hb, e, h, h'⟩ := exists_add_eq hf hg z
  exact ⟨s, hs, a + b, add_mem ha hb, e, z.value_add ha hb ▸ (hv _ _).trans (max_le h h')⟩

theorem sum {ι : Type*} (ht : t.Nonempty) (I : Finset ι) {f : ι → F} {c : ι → ℝ}
    (h : ∀ i ∈ I, Dominated v t (c i) (f i)) : Dominated v t (∑ i ∈ I, c i) (∑ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero ht le_rfl
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem sum_of_isNonarchimedean {ι : Type*} (hv : IsNonarchimedean v) (ht : t.Nonempty) (hc : 0 ≤ c)
    (I : Finset ι) {f : ι → F} (h : ∀ i ∈ I, Dominated v t c (f i)) : Dominated v t c (∑ i ∈ I, f i) :=
  Finset.sum_induction f _ (fun _ _ h h' => add_of_isNonarchimedean h hv h') (zero ht hc) h

theorem prod {ι : Type*} (I : Finset ι) {f : ι → F} {c : ι → ℝ} {t : ι → Set F}
    (h : ∀ i ∈ I, Dominated v (t i) (c i) (f i)) :
    Dominated v (∏ i ∈ I, t i) (∏ i ∈ I, c i) (∏ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => exact of_mem Set.one_mem_one
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.prod_cons] using h.1.mul (ih h.2)

theorem mem_sections (h : Dominated v t c f) (hf : f ∈ K) : f ∈ sections K t :=
  Submodule.subset_span ⟨hf, fun z => let ⟨s, hs, a, ha, e, _⟩ := h z; ⟨s, hs, a, ha, e⟩⟩

theorem mem_ring (h : Dominated v t c f) (hz : t ⊆ z.ring) : f ∈ z.ring := by
  obtain ⟨s, hs, a, ha, rfl, -⟩ := h z
  exact mul_mem ha (hz hs)

theorem exists_value_div_le (h : Dominated v t c f) (hz : ∀ s ∈ t, s / g ∈ z.ring) :
    ∃ s ∈ t, v (z (f / g)) ≤ c * v (z (s / g)) := by
  obtain ⟨s, hs, a, ha, rfl, h⟩ := h z
  refine ⟨s, hs, ?_⟩
  rw [mul_div_assoc, z.value_mul ha (hz s hs), map_mul]
  gcongr

theorem exists_value_le (h : Dominated v t c f) (hz : t ⊆ z.ring) : ∃ s ∈ t, v (z f) ≤ c * v (z s) := by
  simpa using h.exists_value_div_le (g := 1) (z := z) fun s hs => by simpa using hz hs

theorem map (σ : F ≃+* F) {v' : AbsoluteValue Qbar ℝ} (hv : ∀ a, v' (constants σ a) = v a)
    (h : Dominated v t c f) : Dominated v' (σ '' t) c (σ f) := by
  intro z
  obtain ⟨z, rfl⟩ : ∃ z' : Point F, z'.map σ = z := ⟨z.map σ⁻¹, by rw [z.map_map, mul_inv_cancel, z.map_one]⟩
  obtain ⟨s, hs, a, ha, rfl, h⟩ := h z
  exact ⟨σ s, ⟨s, hs, rfl⟩, σ a, by simpa, map_mul .., by rwa [z.value_map_apply, hv]⟩

theorem of_forall_lt (ht : t.Finite) (h : ∀ c' > c, Dominated v t c' f) : Dominated v t c f := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact zero (h _ (lt_add_one c)).nonempty (le_of_forall_gt_imp_ge_of_dense fun c' hc => (h c' hc).nonneg)
  intro z
  obtain ⟨s, hs, H⟩ := ht.frequently_exists.1
    (eventually_nhdsWithin_of_forall (a := c) (s := Set.Ioi c) fun c' hc => h c' hc z).frequently
  obtain ⟨_, a, ha, rfl, -⟩ := H.exists
  refine ⟨s, hs, a, ha, rfl, le_of_forall_gt fun c' hc => ?_⟩
  obtain ⟨r, ⟨b, -, e, hb⟩, hr⟩ := (H.and_eventually (nhdsWithin_le_nhds (gt_mem_nhds hc))).exists
  rw [mul_right_cancel₀ (right_ne_zero_of_mul hf) e]
  exact hb.trans_lt hr

end Dominated

theorem dominated_pow_iff (ht : IsLinearSystem K t) {n : ℕ} : Dominated v (t ^ n) c f ↔
    ∀ (z : Point F) s, z.InChart t s → (∀ s' ∈ t, v (z (s' / s)) ≤ 1) →
      f / s ^ n ∈ z.ring ∧ v (z (f / s ^ n)) ≤ c := by
  refine ⟨fun h z s hs h₁ => ?_, fun h z => ?_⟩
  · have key : ∀ n, ∀ r ∈ t ^ n, v (z (r / s ^ n)) ≤ 1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [mul_div_mul_comm, z.value_mul ((hs.pow n).2 a ha) (hs.2 b hb), map_mul]
        exact (mul_le_of_le_one_right (v.nonneg _) (h₁ b hb)).trans (ih a ha)
    obtain ⟨r, hr, H⟩ := h.exists_value_div_le (hs.pow n).2
    exact ⟨(hs.pow n).div_mem (h.mem_sections (K := ⊤) trivial),
      H.trans (mul_le_of_le_one_right h.nonneg (key n r hr))⟩
  · obtain ⟨s, hs, h₁⟩ := ht.exists_inChart_le_one v z
    exact ⟨s ^ n, (hs.pow n).1, _, (h z s hs h₁).1,
      (div_mul_cancel₀ _ (pow_ne_zero _ (ht.ne_zero hs.1))).symm, (h z s hs h₁).2⟩

theorem dominated_iff (ht : IsLinearSystem K t) : Dominated v t c f ↔
    ∀ (z : Point F) s, z.InChart t s → (∀ s' ∈ t, v (z (s' / s)) ≤ 1) →
      f / s ∈ z.ring ∧ v (z (f / s)) ≤ c := by
  simpa only [pow_one] using dominated_pow_iff (v := v) (c := c) (f := f) (n := 1) ht

theorem dominated_comap_iff {F' : Type} [Field F'] [Algebra Qbar F'] (j : F →ₐ[Qbar] F') :
    Dominated v (j '' t) c (j f) ↔ Dominated v t c f := by
  refine ⟨fun h z => ?_, fun h z => ?_⟩
  · obtain ⟨z, rfl⟩ := Point.comap_surjective j z
    obtain ⟨_, ⟨s, hs, rfl⟩, a, ha, e, H⟩ := h z
    rcases eq_or_ne s 0 with rfl | h₀
    · exact ⟨0, hs, 0, zero_mem _, by simpa using e, by simpa using h.nonneg⟩
    obtain rfl : j (f / s) = a := by rw [map_div₀, e, mul_div_cancel_right₀ _ (by simpa)]
    exact ⟨s, hs, f / s, ha, by field_simp, by rwa [z.value_comap]⟩
  · obtain ⟨s, hs, a, ha, rfl, H⟩ := h (z.comap j)
    exact ⟨j s, ⟨s, hs, rfl⟩, j a, ha, map_mul .., by rwa [z.value_comap] at H⟩

theorem Dominated.of_pow (ht : IsLinearSystem K t) (hc : 0 ≤ c) {n : ℕ} (hn : n ≠ 0)
    (h : Dominated v (t ^ n) (c ^ n) (f ^ n)) : Dominated v t c f := by
  refine (dominated_iff ht).2 fun z s hs h₁ => ?_
  have H := (dominated_pow_iff ht).1 h z s hs h₁
  rwa [← div_pow, z.value_pow, map_pow, pow_le_pow_iff_left₀ (v.nonneg _) hc hn,
    ← z.ring.valuation_le_one_iff, map_pow, pow_le_one_iff hn, z.ring.valuation_le_one_iff] at H

private theorem abs_le_of_equation (hc : 0 ≤ c) {n : ℕ} {a : ℕ → Qbar} {x : Qbar}
    (ha : ∀ i < n, v (a i) ≤ c ^ (n - i)) (h : x ^ n = ∑ i ∈ Finset.range n, a i * x ^ i) :
    v x ≤ 2 * c ∧ (IsNonarchimedean v → v x ≤ c) := by
  have term : ∀ i ∈ Finset.range n, v (a i * x ^ i) ≤ c ^ (n - i) * v x ^ i := fun i hi => by
    rw [map_mul, map_pow]
    gcongr
    exact ha i (Finset.mem_range.1 hi)
  refine ⟨?_, fun hv => ?_⟩ <;> by_contra! H <;> have hx : 0 < v x := by linarith
  · have key (n : ℕ) : ∑ i ∈ Finset.range n, c ^ (n - i) * v x ^ i < v x ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by
          rw [Nat.succ_sub (Finset.mem_range.1 hi).le, pow_succ', mul_assoc], ← Finset.mul_sum,
          Nat.add_sub_cancel_left, pow_one, pow_succ]
        nlinarith [pow_pos hx n]
    exact (key n).not_ge (by rw [← map_pow, h]; exact (v.sum_le _ _).trans (Finset.sum_le_sum term))
  · refine (Finset.sum_induction (s := .range n) (fun i => a i * x ^ i) (v · < v x ^ n)
      (fun _ _ h h' => (hv _ _).trans_lt (max_lt h h')) (by simpa using pow_pos hx n) fun i hi => ?_).ne
      (by rw [← h, map_pow])
    refine (term i hi).trans_lt ?_
    rw [Finset.mem_range] at hi
    rw [← pow_sub_mul_pow (v x) hi.le]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ H hc (by omega)) (pow_pos hx i)

theorem dominated_of_equation (ht : IsLinearSystem K t) (hc : 0 ≤ c) {n : ℕ} {a : ℕ → F}
    (ha : ∀ i < n, Dominated v (t ^ (n - i)) (c ^ (n - i)) (a i))
    (h : f ^ n = ∑ i ∈ Finset.range n, a i * f ^ i) :
    Dominated v t (2 * c) f ∧ (IsNonarchimedean v → Dominated v t c f) := by
  have key (z : Point F) (s : F) (hs : z.InChart t s) (h₁ : ∀ s' ∈ t, v (z (s' / s)) ≤ 1) :
      f / s ∈ z.ring ∧ v (z (f / s)) ≤ 2 * c ∧ (IsNonarchimedean v → v (z (f / s)) ≤ c) := by
    have hb i hi := (dominated_pow_iff ht).1 (ha i hi) z s hs h₁
    have e : (f / s) ^ n = ∑ i ∈ Finset.range n, a i / s ^ (n - i) * (f / s) ^ i := by
      rw [div_pow, h, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [div_pow, div_mul_div_comm, pow_sub_mul_pow _ (Finset.mem_range.1 hi).le]
    have hf : f / s ∈ z.ring := by
      rw [← z.ring.valuation_le_one_iff]
      by_contra! H
      refine (z.ring.valuation.map_sum_lt (pow_ne_zero n (one_pos.trans H).ne') fun i hi => ?_).ne
        (by rw [← map_pow, e])
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' ((z.ring.valuation_le_one_iff _).2 (hb i hi).1)).trans_lt
        (pow_lt_pow_right₀ H hi)
    refine ⟨hf, abs_le_of_equation hc (fun i hi => (hb i hi).2) ?_⟩
    rw [← z.value_pow, e, z.value_sum _ fun i hi => mul_mem (hb i (Finset.mem_range.1 hi)).1 (pow_mem hf i)]
    exact Finset.sum_congr rfl fun i hi => by
      rw [z.value_mul (hb i (Finset.mem_range.1 hi)).1 (pow_mem hf i), z.value_pow]
  exact ⟨(dominated_iff ht).2 fun z s hs h₁ => (key z s hs h₁).imp_right (·.1),
    fun hv => (dominated_iff ht).2 fun z s hs h₁ => (key z s hs h₁).imp_right (·.2 hv)⟩

open Polynomial in
theorem Dominated.coeff_prod (hv : IsNonarchimedean v) (ht : t.Nonempty) (hc : 0 ≤ c) (m : Multiset F)
    (h : ∀ g ∈ m, Dominated v t c g) (i : ℕ) :
    Dominated v (t ^ (m.card - i)) (c ^ (m.card - i)) ((m.map (X - C ·)).prod.coeff i) := by
  have h₀ (n : ℕ) : Dominated v (t ^ n) (c ^ n) (0 : F) := .zero ht.pow (pow_nonneg hc n)
  induction m using Multiset.induction generalizing i with
  | empty =>
    rcases i with _ | i
    · simpa using (Dominated.zero (v := v) ht hc).pow 0
    · simpa [coeff_one] using h₀ 0
  | cons g m ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, coeff_sub, coeff_C_mul,
      sub_eq_add_neg]
    refine .add_of_isNonarchimedean ?_ hv (.neg ?_)
    · rcases i with _ | i
      · simpa using h₀ (m.card + 1)
      · simpa using ih h.2 i
    · rcases le_or_gt i m.card with hi | hi
      · simpa only [Nat.succ_sub hi, pow_succ'] using h.1.mul (ih h.2 i)
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card]), mul_zero]
        exact h₀ _

private theorem dominated_root_iff {k : Type} [Field k] [Algebra Qbar k] [Algebra k F] [IsScalarTower Qbar k F]
    {P : Polynomial k} [Fact (Irreducible P)] (u : Set k) (h : Polynomial.aeval f P = 0) :
    Dominated v (algebraMap k F '' u) c f ↔ Dominated v (AdjoinRoot.of P '' u) c (AdjoinRoot.root P) := by
  replace h : P.eval₂ (IsScalarTower.toAlgHom Qbar k F) f = 0 := h
  rw [← dominated_comap_iff (AdjoinRoot.liftAlgHom P (IsScalarTower.toAlgHom Qbar k F) f h), Set.image_image]
  simp

theorem Dominated.coeff_minpoly (h : Dominated v t c f) (hv : IsNonarchimedean v) (ht : IsLinearSystem K t)
    (i : ℕ) : Dominated v (t ^ ((minpoly K f).natDegree - i)) (c ^ ((minpoly K f).natDegree - i))
      ((minpoly K f).coeff i : F) := by
  by_cases hf : IsIntegral K f
  swap
  · simpa [minpoly.eq_zero hf] using Dominated.zero (v := v) (Set.one_nonempty (α := F)) zero_le_one
  have := Fact.mk (minpoly.irreducible hf)
  obtain ⟨u, rfl⟩ : ∃ u : Set K, algebraMap K F '' u = t :=
    ⟨_, Set.image_preimage_eq_of_subset fun s hs => ⟨⟨s, ht.subset hs⟩, rfl⟩⟩
  let j := IsScalarTower.toAlgHom Qbar F (AlgebraicClosure F)
  have hm := (minpoly.monic hf).map (algebraMap K (AlgebraicClosure F))
  have hs := IsAlgClosed.splits ((minpoly K f).map (algebraMap K (AlgebraicClosure F)))
  have H := Dominated.coeff_prod hv (h.nonempty.image j) h.nonneg
    ((minpoly K f).aroots (AlgebraicClosure F)) (fun g hg => by
      rw [Set.image_image]
      exact (dominated_root_iff u (Polynomial.mem_aroots.1 hg).2).2
        ((dominated_root_iff u (minpoly.aeval K f)).1 h)) i
  rw [Polynomial.aroots_def, ← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots,
    Polynomial.natDegree_map, Polynomial.coeff_map, ← Set.image_pow] at H
  exact (dominated_comap_iff j).1 H

private def IsStandard (v : AbsoluteValue Qbar ℝ) : Prop := IsNonarchimedean v ∨ ∀ m : ℕ, v m = m

open scoped Classical in
private def size (v : AbsoluteValue Qbar ℝ) (n : ℕ+) : ℝ :=
  if IsNonarchimedean v then (v (n : ℕ))⁻¹ else (n : ℕ)

private theorem natCast_le_one (hv : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => exact Nat.cast_succ (R := Qbar) n ▸ (hv _ _).trans (max_le ih v.map_one.le)

private theorem one_le_size (v : AbsoluteValue Qbar ℝ) (n : ℕ+) : 1 ≤ size v n := by
  unfold size
  split_ifs with hv
  · exact (one_le_inv₀ (v.pos (by simp))).2 (natCast_le_one hv _)
  · exact Nat.one_le_cast.2 n.pos

private theorem size_nonneg (v : AbsoluteValue Qbar ℝ) (n : ℕ+) : 0 ≤ size v n :=
  zero_le_one.trans (one_le_size v n)

private theorem size_mul (v : AbsoluteValue Qbar ℝ) (m n : ℕ+) : size v (m * n) = size v m * size v n := by
  unfold size
  split_ifs <;> simp [mul_comm]

private theorem size_le (v : AbsoluteValue Qbar ℝ) {m n : ℕ+} (h : m ∣ n) : size v m ≤ size v n := by
  obtain ⟨k, rfl⟩ := h
  exact size_mul v m k ▸ le_mul_of_one_le_right (size_nonneg v m) (one_le_size v k)

private theorem size_le_pow (v : AbsoluteValue Qbar ℝ) (m : ℕ → ℕ+) {i n : ℕ} (hi : i < n) :
    size v (m i) ≤ size v (∏ i ∈ Finset.range n, m i) ^ (n - i) :=
  (size_le v (Finset.dvd_prod_of_mem m (Finset.mem_range.2 hi))).trans
    (le_self_pow₀ (one_le_size _ _) (by omega))

private theorem size_two_mul {Q : ℝ → Prop} (hQ : ∀ c c', Q c → c ≤ c' → Q c') {n : ℕ+}
    (h : Q (2 * size v n) ∧ (IsNonarchimedean v → Q (size v n))) : Q (size v (2 * n)) := by
  by_cases hv : IsNonarchimedean v
  · exact hQ _ _ (h.2 hv) (size_le v (dvd_mul_left _ _))
  · simpa [size, hv] using h.1

private theorem exists_ratCast_le_size (q : ℚ) : ∃ n, ∀ v, IsStandard v → v q ≤ size v n := by
  refine ⟨q.num.natAbs.succPNat * q.pnatDen, fun v hv => ?_⟩
  rw [size_mul, Rat.cast_def, map_div₀, ← v.apply_natAbs_eq, div_eq_mul_inv]
  by_cases h : IsNonarchimedean v
  · exact mul_le_mul ((natCast_le_one h _).trans (one_le_size _ _)) (by simp [size, h]) (by positivity)
      (size_nonneg _ _)
  · rw [hv.resolve_left h, hv.resolve_left h]
    exact mul_le_mul (by simp [size, h]) ((Nat.cast_inv_le_one _).trans (one_le_size _ _)) (by positivity)
      (size_nonneg _ _)

private theorem exists_abs_le_size (a : Qbar) : ∃ n, ∀ v, IsStandard v → v a ≤ size v n := by
  obtain ⟨P, hP, e⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a |>.isIntegral
  choose m hm using fun i => exists_ratCast_le_size (-P.coeff i)
  refine ⟨2 * ∏ i ∈ Finset.range P.natDegree, m i, fun v hv => ?_⟩
  refine size_two_mul (Q := (v a ≤ ·)) (fun _ _ => le_trans) <|
    abs_le_of_equation (size_nonneg _ _) (fun i hi => (hm i v hv).trans (size_le_pow v m hi)) ?_
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at e
  simpa [hP.leadingCoeff] using eq_neg_of_add_eq_zero_right e

private theorem exists_dominated_of_mem_span (ht : t.Nonempty) (hf : f ∈ Submodule.span Qbar t) :
    ∃ n, ∀ v, IsStandard v → Dominated v t (size v n) f := by
  induction hf using Submodule.span_induction with
  | mem s hs => exact ⟨1, fun v _ => (Dominated.of_mem hs).mono (one_le_size v 1)⟩
  | zero => exact ⟨1, fun v _ => .zero ht (size_nonneg v 1)⟩
  | add f g _ _ hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨2 * (m * n), fun v hv => ?_⟩
    have h := (hm v hv).mono (size_le v (dvd_mul_right m n))
    have h' := (hn v hv).mono (size_le v (dvd_mul_left n m))
    exact size_two_mul (Q := (Dominated v t · (f + g))) (fun _ _ => Dominated.mono)
      ⟨(h.add h').mono (two_mul _).ge, fun hv => h.add_of_isNonarchimedean hv h'⟩
  | smul a f _ hf =>
    obtain ⟨m, hm⟩ := exists_abs_le_size a
    obtain ⟨n, hn⟩ := hf
    exact ⟨m * n, fun v hv => ((hn v hv).smul a).mono
      (size_mul v m n ▸ mul_le_mul_of_nonneg_right (hm v hv) (size_nonneg v n))⟩

theorem exists_dominated (ht : t.Finite) (ht' : t.Nonempty) (hf : f ∈ sections K t) :
    ∃ n : ℕ, 0 < n ∧ ∀ v : AbsoluteValue Qbar ℝ, (IsNonarchimedean v → Dominated v t (v n)⁻¹ f) ∧
      ((∀ m : ℕ, v m = m) → Dominated v t n f) := by
  suffices ∃ n, ∀ v, IsStandard v → Dominated v t (size v n) f by
    obtain ⟨n, h⟩ := this
    refine ⟨n, n.pos, fun v => ⟨fun hv => by simpa [size, hv] using h v (.inl hv), fun hv => ?_⟩⟩
    have : ¬ IsNonarchimedean v := fun H => by
      have := natCast_le_one H 2
      rw [hv] at this
      norm_num at this
    simpa [size, this] using h v (.inr hv)
  rcases eq_or_ne f 0 with rfl | h₀
  · exact ⟨1, fun v _ => .zero ht' (size_nonneg v 1)⟩
  have H (z : Point F) : ∃ s ∈ t \ {0}, ∃ h ∈ z.ring, f = h * s := by
    obtain ⟨s, hs, h, hh, rfl⟩ := ((mem_sections ht').1 hf).2 z
    exact ⟨s, ⟨hs, right_ne_zero_of_mul h₀⟩, h, hh, rfl⟩
  have hu : IsLinearSystem ⊤ (t \ {0}) :=
    ⟨ht.subset fun _ h => h.1, (H (Classical.arbitrary _)).imp fun _ h => h.1, by simp, fun _ _ => trivial⟩
  obtain ⟨n, a, ha, e⟩ := exists_equation_of_mem_sections (K := ⊤) (f := f) hu.finite
    (Submodule.subset_span ⟨trivial, H⟩)
  choose! m hm using fun i hi => exists_dominated_of_mem_span hu.nonempty.pow (ha i hi)
  refine ⟨2 * ∏ i ∈ Finset.range n, m i, fun v hv => .mono_set (t := t \ {0}) ?_ fun _ h => h.1⟩
  exact size_two_mul (Q := (Dominated v _ · f)) (fun _ _ => Dominated.mono) <|
    dominated_of_equation hu (size_nonneg _ _) (fun i hi => (hm i hi v hv).mono (size_le_pow v m hi)) e

theorem exists_integrable_dominated (ht : t.Finite) (ht' : t.Nonempty) (hf : f ∈ sections K t) :
    ∃ h : Place → ℝ, MeasureTheory.Integrable h ∧ ∀ w, Dominated w.abs t (Real.exp (h w)) f := by
  obtain ⟨n, hn, h⟩ := exists_dominated ht ht' hf
  refine ⟨_, (Place.integrable_log_abs n).abs, fun w => ?_⟩
  have h₀ : 0 < w.abs n := w.abs.pos (by simpa using hn.ne')
  by_cases hw : w.1 = none
  · have e (m : ℕ) : w.abs m = m := by simpa using Place.abs_ratCast_of_none hw m
    exact ((h _).2 e).mono ((e n).ge.trans ((Real.log_le_iff_le_exp h₀).1 (le_abs_self _)))
  · refine ((h _).1 (Place.isNonarchimedean hw)).mono ((Real.log_le_iff_le_exp (inv_pos.2 h₀)).1 ?_)
    rw [Real.log_inv]
    exact neg_le_abs _

theorem Point.exists_near (z : Point F) (hv : v.IsNontrivial) {u S : Set F} (hu : u.Finite) (hS : S.Finite)
    (h : u ⊆ z.ring) {ε : ℝ} (hε : 0 < ε) : ∃ z' : Point F, (∀ f ∈ S, f ∈ z'.ring ∧ (f ≠ 0 → z' f ≠ 0)) ∧
      ∀ f ∈ u, f ∈ z'.ring ∧ v (z' f - z f) < ε := by
  classical
  let : NontriviallyNormedField Qbar := { v.toNormedField with non_trivial := hv.exists_abv_gt_one }
  obtain ⟨a, ha⟩ : ∃ a, ε⁻¹ < v a := NormedField.exists_lt_norm Qbar ε⁻¹
  let B := Algebra.adjoin Qbar ((u ∪ (S ∪ S⁻¹)) ∩ z.ring)
  have hfin := hu.union (hS.union hS.inv)
  have : Algebra.FiniteType Qbar B := .adjoin_of_finite (hfin.inter_of_left _)
  let T : Finset B := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hT (f : F) (hf : f ∈ u ∪ (S ∪ S⁻¹)) (hz : f ∈ z.ring) : ∃ b ∈ T, b.1 = f :=
    ⟨⟨f, Algebra.subset_adjoin ⟨hf, hz⟩⟩, (Set.Finite.mem_toFinset _).2 hf, rfl⟩
  obtain ⟨φ, h₀, h₁⟩ := Moduli.Density.exists_near (z.eval B (Algebra.adjoin_le Set.inter_subset_right))
    (h := ∏ b ∈ T.erase 0, b) (Finset.prod_ne_zero_iff.2 fun _ => Finset.ne_of_mem_erase) (T.image (a • ·))
  obtain ⟨z', hB, hφ⟩ := Point.exists_of_algHom B φ
  rw [map_prod, Finset.prod_ne_zero_iff] at h₀
  have key (f : F) (hf : f ∈ S ∪ S⁻¹) (hz : f ∈ z.ring) (h : f ≠ 0) : z' f ≠ 0 := by
    obtain ⟨b, hb, rfl⟩ := hT f (.inr hf) hz
    exact hφ b ▸ h₀ b (Finset.mem_erase.2 ⟨by simpa using h, hb⟩)
  refine ⟨z', fun f hf => ?_, fun f hf => ?_⟩
  · rcases eq_or_ne f 0 with rfl | h
    · simp
    have : z' f ≠ 0 := (z.ring.mem_or_inv_mem f).elim (key f (.inl hf) · h)
      fun hz => by simpa using key f⁻¹ (.inr (by simpa)) hz (inv_ne_zero h)
    exact ⟨z'.mem_of_value_ne_zero this, fun _ => this⟩
  · obtain ⟨b, hb, rfl⟩ := hT f (.inl hf) (h hf)
    have H := h₁ _ (Finset.mem_image_of_mem _ hb)
    rw [_root_.map_smul, _root_.map_smul, ← smul_sub, norm_smul, ← hφ] at H
    exact ⟨hB b.2, (inv_mul_lt_one₀ hε).1 ((mul_le_mul_of_nonneg_right ha.le (v.nonneg _)).trans_lt H)⟩

theorem dominated_of_general (hv : v.IsNontrivial) (ht : IsLinearSystem K t) {S : Set F} (hS : S.Finite)
    (h : ∀ z : Point F, (∀ g ∈ S, g ∈ z.ring ∧ (g ≠ 0 → z g ≠ 0)) → ∃ s ∈ t, v (z f) ≤ c * v (z s)) :
    Dominated v t c f := by
  have hc : 0 ≤ c := by
    obtain ⟨z, hz⟩ := Point.exists_general (hS.union ht.finite)
    obtain ⟨s, hs, H⟩ := h z fun g hg => hz g (.inl hg)
    exact nonneg_of_mul_nonneg_left ((v.nonneg _).trans H) (v.pos ((hz s (.inr hs)).2 (ht.ne_zero hs)))
  refine (dominated_iff ht).2 fun z s hs h₁ => ?_
  have key (b : F) (hb : b ∈ z.ring) (ha : f / s * b ∈ z.ring) : v (z (f / s * b)) ≤ c * v (z b) := by
    have lim : Filter.Tendsto (fun ε => c * (1 + ε) * (v (z b) + ε) + ε) (nhds 0) (nhds (c * v (z b))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine ge_of_tendsto (lim.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) => ?_)
    obtain ⟨z', hg, hn⟩ := z.exists_near hv (((ht.finite.image (· / s)).insert b).insert (f / s * b))
      ((hS.union ht.finite).insert f)
      (Set.insert_subset ha (Set.insert_subset hb (Set.image_subset_iff.2 hs.2))) hε
    have near g hg := abs_lt.1 ((v.abs_abv_sub_le_abv_sub _ _).trans_lt (hn g hg).2)
    obtain ⟨s', hs', H⟩ := h z' fun g h => hg g (.inr (.inl h))
    have h₀ := (hg s (.inr (.inr hs.1))).2 (ht.ne_zero hs.1)
    have hf := (hg f (.inl rfl)).1
    have : v (z' (f / s * b)) ≤ c * (1 + ε) * (v (z b) + ε) := calc
      _ ≤ c * v (z' (s' / s)) * v (z' b) := by
        rw [z'.value_mul (z'.div_mem hf h₀) (hn b (by simp)).1, z'.value_div hf h₀,
          z'.value_div (hg s' (.inr (.inr hs'))).1 h₀, map_mul, map_div₀, map_div₀, ← mul_div_assoc]
        gcongr
      _ ≤ _ := by
        gcongr
        · linarith [near (s' / s) (.inr (.inr ⟨s', hs', rfl⟩)), h₁ s' hs']
        · linarith [near b (by simp)]
    linarith [near _ (.inl rfl)]
  have hf : f / s ∈ z.ring := by
    by_contra H
    have e := mul_inv_cancel₀ (a := f / s) fun h => H (h ▸ zero_mem _)
    have := key _ ((z.ring.mem_or_inv_mem _).resolve_left H) (e ▸ one_mem _)
    rw [e, z.value_inv, z.value_of_notMem H] at this
    norm_num at this
  exact ⟨hf, by simpa using key 1 (one_mem _) (by simpa)⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer

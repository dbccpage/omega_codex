import Mathlib

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {CC : Type} [NormedField CC] [IsUltrametricDist CC]

def isOrthonormalOver (C : Subfield CC) (s : Set CC) : Prop :=
  (∀ e ∈ s, ‖e‖ ≤ 1) ∧ ∀ (t : Finset CC) (la : CC → CC), (t : Set CC) ⊆ s → (∀ e ∈ t, la e ∈ C) →
    ∀ e ∈ t, ‖la e‖ ≤ ‖∑ e' ∈ t, la e' * e'‖

theorem ultrametric_norm_add_lt₄ {a b : CC} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem ultrametric_norm_sub_lt₃ {a b : CC} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a - b‖ < r := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_lt₄ ha (by rwa [norm_neg])

theorem ultrametric_norm_sum_lt₃ {ι : Type} (t : Finset ι) (f : ι → CC) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ t, ‖f i‖ < r) : ‖∑ i ∈ t, f i‖ < r :=
  Finset.sum_induction f (fun a => ‖a‖ < r) (fun _ _ => ultrametric_norm_add_lt₄) (by simpa using hr) h

omit [IsUltrametricDist CC] in
theorem zorn_exists_maximal_isOrthonormalOver (C F : Subfield CC) :
    ∃ m : Set CC, Maximal (· ∈ {s : Set CC | s ⊆ F ∧ isOrthonormalOver C s}) m := by
  classical
  refine zorn_subset _ fun c hc hch => ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · exact Set.sUnion_subset fun s hs => (hc hs).1
  · rintro e ⟨s, hs, he⟩; exact (hc hs).2.1 e he
  · intro t la ht hla e he
    have key : ∀ t : Finset CC, (t : Set CC) ⊆ ⋃₀ c → t.Nonempty → ∃ s ∈ c, (t : Set CC) ⊆ s := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ h; simp at h
      | insert a t ha ih =>
        intro h _
        obtain ⟨s, hs, has⟩ := h (Finset.mem_coe.2 (Finset.mem_insert_self a t))
        rcases t.eq_empty_or_nonempty with rfl | hn
        · exact ⟨s, hs, by simpa using has⟩
        obtain ⟨s', hs', hts⟩ := ih (fun x hx => h (by simp [Finset.mem_coe.1 hx])) hn
        rw [Finset.coe_insert]
        rcases hch.total hs hs' with h1 | h1
        · exact ⟨s', hs', Set.insert_subset (h1 has) hts⟩
        · exact ⟨s, hs, Set.insert_subset has (hts.trans h1)⟩
    obtain ⟨s, hs, hts⟩ := key t ht ⟨e, he⟩
    exact (hc hs).2.2 t la hts hla e he

theorem exists_mem_span_norm_sub_lt_one_of_maximal (C K F : Subfield CC) (hKC : K ≤ C) (hKF : K ≤ F)
    (hres : ∀ c ∈ C, ‖c‖ ≤ 1 → ∃ k ∈ K, ‖c - k‖ < 1) {m : Set CC}
    (hm : Maximal (· ∈ {s : Set CC | s ⊆ F ∧ isOrthonormalOver C s}) m) (z : CC) (hz : z ∈ F) (hz1 : ‖z‖ ≤ 1) :
    ∃ w ∈ F, w ∈ Submodule.span C m ∧ ‖z - w‖ < 1 := by
  classical
  obtain ⟨hmF, hm1, hmo⟩ := hm.prop
  by_cases hzm : z ∈ m
  · exact ⟨z, hz, Submodule.subset_span hzm, by simp⟩
  have hnot : ¬ isOrthonormalOver C (insert z m) := fun h =>
    hzm (hm.le_of_ge (y := insert z m) ⟨Set.insert_subset hz hmF, h⟩ (Set.subset_insert z m)
      (Set.mem_insert z m))
  have h1 : ∀ e ∈ insert z m, ‖e‖ ≤ 1 := by
    rintro e (rfl | he)
    · exact hz1
    · exact hm1 e he
  simp only [isOrthonormalOver, not_and, not_forall, not_le] at hnot
  obtain ⟨t, la, ht, hla, e, he, hlt⟩ := hnot h1
  obtain ⟨e0, he0, hmax⟩ := t.exists_max_image (fun e => ‖la e‖) ⟨e, he⟩
  have hlt0 : ‖∑ e' ∈ t, la e' * e'‖ < ‖la e0‖ := hlt.trans_le (hmax e he)
  have hzt : z ∈ t := by
    by_contra hzt
    refine absurd (hmo t la (fun x hx => ?_) hla e he) (not_le.2 hlt)
    rcases ht hx with rfl | h
    · exact absurd hx hzt
    · exact h
  have hsub : ((t.erase z : Finset CC) : Set CC) ⊆ m := fun x hx => by
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hx
    exact (ht h3).resolve_left h2
  have hsplit : ∑ e' ∈ t, la e' * e' = la z * z + ∑ e' ∈ t.erase z, la e' * e' :=
    (Finset.add_sum_erase t (fun e' => la e' * e') hzt).symm
  have hz0 : ‖la e0‖ ≤ ‖la z‖ := by
    by_contra hn
    push Not at hn
    have hne : e0 ≠ z := by rintro rfl; exact lt_irrefl _ hn
    have h2 := hmo (t.erase z) la hsub (fun x hx => hla x (Finset.mem_of_mem_erase hx)) e0
      (Finset.mem_erase.2 ⟨hne, he0⟩)
    have h3 : ‖la z * z‖ < ‖la e0‖ := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hz1).trans_lt hn
    have h4 := ultrametric_norm_sub_lt₃ hlt0 h3
    rw [hsplit, add_sub_cancel_left] at h4
    exact absurd h2 (not_le.2 h4)
  have hpos : 0 < ‖la z‖ := ((norm_nonneg _).trans_lt hlt0).trans_le hz0
  have hne : la z ≠ 0 := norm_pos_iff.1 hpos
  have hk : ∀ x, x ∈ t → ∃ k ∈ K, ‖la x / la z - k‖ < 1 := fun x hx =>
    hres _ (C.div_mem (hla x hx) (hla z hzt)) (by
      rw [norm_div, div_le_one hpos]; exact (hmax x hx).trans hz0)
  choose! k hkK hkn using hk
  refine ⟨-∑ x ∈ t.erase z, k x * x, F.neg_mem (F.sum_mem fun x hx => F.mul_mem
    (hKF (hkK x (Finset.mem_of_mem_erase hx))) (hmF (hsub hx))), ?_, ?_⟩
  · refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => ?_)
    exact Submodule.smul_mem _ (⟨k x, hKC (hkK x (Finset.mem_of_mem_erase hx))⟩ : C)
      (Submodule.subset_span (hsub hx))
  · have e1 : z - -∑ x ∈ t.erase z, k x * x =
        (∑ e' ∈ t, la e' * e') / la z - ∑ x ∈ t.erase z, (la x / la z - k x) * x := by
      rw [hsplit, add_div, Finset.sum_div, mul_div_cancel_left₀ _ hne, sub_neg_eq_add,
        add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    refine ultrametric_norm_sub_lt₃ ?_ (ultrametric_norm_sum_lt₃ _ _ one_pos fun x hx => ?_)
    · rw [norm_div, div_lt_one hpos]; exact hlt0.trans_le hz0
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hm1 x (hsub hx))).trans_lt
        (hkn x (Finset.mem_of_mem_erase hx))

theorem exists_isOrthonormalOver_subset_closure_span (C K F : Subfield CC) (hKC : K ≤ C) (hKF : K ≤ F)
    (hres : ∀ c ∈ C, ‖c‖ ≤ 1 → ∃ k ∈ K, ‖c - k‖ < 1) (π : CC) (hπ : π ∈ K) (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (hd : ∀ z ∈ F, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖) :
    ∃ m : Set CC, m ⊆ F ∧ isOrthonormalOver C m ∧ (F : Set CC) ⊆ closure (Submodule.span C m : Set CC) := by
  obtain ⟨m, hm⟩ := zorn_exists_maximal_isOrthonormalOver C F
  refine ⟨m, hm.prop.1, hm.prop.2, fun z hz => ?_⟩
  have hp : 0 < ‖π‖ := norm_pos_iff.2 h0
  have key : ∀ n : ℕ, ∀ z ∈ F, ‖z‖ ≤ 1 → ∃ w ∈ Submodule.span C m, ‖z - w‖ ≤ ‖π‖ ^ n := by
    intro n
    induction n with
    | zero => intro z _ hz; exact ⟨0, Submodule.zero_mem _, by simpa using hz⟩
    | succ n ih =>
      intro z hz hz1
      obtain ⟨w, hwF, hw, hlt⟩ := exists_mem_span_norm_sub_lt_one_of_maximal C K F hKC hKF hres hm z hz hz1
      obtain ⟨w1, hw1, h2⟩ := ih ((z - w) / π) (F.div_mem (F.sub_mem hz hwF) (hKF hπ)) (by
        rw [norm_div, div_le_one hp]; exact hd _ (F.sub_mem hz hwF) hlt)
      refine ⟨w + π * w1, Submodule.add_mem _ hw
        (Submodule.smul_mem _ (⟨π, hKC hπ⟩ : C) hw1), ?_⟩
      have : z - (w + π * w1) = π * ((z - w) / π - w1) := by field_simp; ring
      rw [this, norm_mul, pow_succ']
      gcongr
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (‖z‖ + 1)⁻¹ by positivity) h1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hε (pow_pos hp N)) h1
  obtain ⟨w, hw, h2⟩ := key n (π ^ N * z) (F.mul_mem (F.pow_mem (hKF hπ) N) hz) (by
    rw [norm_mul, norm_pow]
    have : ‖π‖ ^ N * (‖z‖ + 1) < 1 := by rwa [← lt_div_iff₀ (by positivity), one_div]
    nlinarith [pow_pos hp N, norm_nonneg z])
  refine ⟨(π ^ N)⁻¹ * w, Submodule.smul_mem _
    (⟨(π ^ N)⁻¹, C.inv_mem (C.pow_mem (hKC hπ) N)⟩ : C) hw, ?_⟩
  have : z - (π ^ N)⁻¹ * w = (π ^ N * z - w) / π ^ N := by field_simp
  rw [dist_eq_norm, this, norm_div, norm_pow, div_lt_iff₀ (pow_pos hp N)]
  exact h2.trans_lt hn

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end

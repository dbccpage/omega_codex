import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.IntegralExponents

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : Type} [NormedField E] {h : ℕ}
variable {e : ℂ_[p] →+* E} {Λ : Subring E} {b : (Fin h → ℤ_[p]) → E} {k : ℕ}

structure isContinuousUnitCharacter (b : (Fin h → ℤ_[p]) → E) : Prop where
  add : ∀ a a', b (a + a') = b a * b a'
  one : ∀ a, ‖b a‖ = 1
  cont : ∀ η : ℝ, 0 < η → ∃ N, ∀ a ∈ pA p h N, ‖b a - 1‖ ≤ η

lemma norm_zc_eq_norm (x : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p x‖ = ‖x‖ := PadicComplex.norm_extends' p (x : ℚ_[p])

lemma prime_pow_dvd_sub_appr (x : ℤ_[p]) {k N : ℕ} (hk : k ≤ N) : (p : ℤ_[p]) ^ k ∣ x - (x.appr N : ℤ_[p]) :=
  (pow_dvd_pow _ hk).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec N x))

lemma lim_b (hb : isContinuousUnitCharacter b) (a : Fin h → ℤ_[p]) :
    Tendsto (fun N => b fun l => ((a l).appr N : ℤ_[p])) atTop (𝓝 (b a)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := hb.cont (η / 2) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  have e1 : b a = b (fun l => ((a l).appr M : ℤ_[p])) * b (fun l => a l - ((a l).appr M : ℤ_[p])) := by
    rw [← hb.add]; congr 1; ext l : 1; simp
  rw [dist_comm, dist_eq_norm, e1, ← mul_sub_one, norm_mul, hb.one, one_mul]
  exact lt_of_le_of_lt (hN _ fun l => prime_pow_dvd_sub_appr _ hM) (by linarith)

lemma lim_n (he : ∀ x, ‖e x‖ = ‖x‖) (x : ℤ_[p]) :
    Tendsto (fun N => (x.appr N : E)) atTop (𝓝 (e (GaussFieldAbelConverse.zc p x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ => ((p : ℝ)⁻¹) ^ N) (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_real₆))
  have : (x.appr N : E) - e (GaussFieldAbelConverse.zc p x) = -e (GaussFieldAbelConverse.zc p (x - x.appr N)) := by simp
  rw [this, norm_neg, he, norm_zc_eq_norm, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec N x)

lemma der_pad [IsUltrametricDist E] (he : ∀ x, ‖e x‖ = ‖x‖) (H : translationsIsometric p e Λ b k) (hb : isContinuousUnitCharacter b) {ι : Type}
    (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (x : ι → E) (hx : ∀ j ∈ s, x j ∈ Λ) (l0 : Fin h) :
    ‖∑ j ∈ s, x j * e (GaussFieldAbelConverse.zc p (a j l0)) * b (a j)‖ ≤ p * ‖∑ j ∈ s, x j * b (a j)‖ :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum s fun j _ => ((lim_n he (a j l0)).const_mul (x j)).mul (lim_b hb (a j))).norm
    ((tendsto_finsetSum s fun j _ => (lim_b hb (a j)).const_mul (x j)).norm.const_mul (p : ℝ))
    fun N => norm_sum_exponent_derivative_le he H s (fun j l => (a j l).appr N) x hx l0

lemma norm_sum_congruence_class_le [IsUltrametricDist E] (he : ∀ x, ‖e x‖ = ‖x‖)
    (hres : ∀ S : Finset ℂ_[p], ∃ x : ℂ_[p], ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (H : translationsIsometric p e Λ b k) (hb : isContinuousUnitCharacter b) {ι : Type} (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (x : ι → E)
    (hx : ∀ j ∈ s, x j ∈ Λ) (a0 : Fin h → ℤ_[p]) (s' : Finset ι)
    (hs : ∀ j, j ∈ s' ↔ j ∈ s ∧ a j - a0 ∈ pA p h k) :
    ‖∑ j ∈ s', x j * b (a j)‖ ≤ (p : ℝ) ^ h * ‖∑ j ∈ s, x j * b (a j)‖ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum s' fun j _ => (lim_b hb (a j)).const_mul (x j)).norm
    ((tendsto_finsetSum s fun j _ => (lim_b hb (a j)).const_mul (x j)).norm.const_mul ((p : ℝ) ^ h))
    (eventually_atTop.2 ⟨k, fun N hN => ?_⟩)
  have := cls_int he hres H s (fun j l => ((a j l).appr N : ℤ)) x hx (fun l => ((a0 l).appr N : ℤ)) s' fun j => by
    rw [hs]
    refine and_congr_right fun _ => forall_congr' fun l => ?_
    rw [Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]
    have e1 : (a j - a0) l = (((((a j l).appr N : ℤ) - ((a0 l).appr N : ℤ) : ℤ)) : ℤ_[p]) +
        ((a j l - (a j l).appr N) - (a0 l - (a0 l).appr N)) := by
      simp
      ring
    rw [e1]
    exact dvd_add_left (dvd_sub (prime_pow_dvd_sub_appr _ hN) (prime_pow_dvd_sub_appr _ hN))
  simpa only [Int.cast_natCast] using this

lemma exists_common_denominator_closure (W : Subring E) {ι : Type} (T : Finset ι) (z : ι → E)
    (hz : ∀ a ∈ T, z a ∈ Subfield.closure (W : Set E)) : ∃ v ∈ W, v ≠ 0 ∧ ∀ a ∈ T, v * z a ∈ W := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, W.one_mem, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨v, hv, hv0, hT⟩ := ih fun c hc => hz c (mem_insert_of_mem hc)
    obtain ⟨y, hy, w, hw, e1⟩ := Subfield.mem_closure_iff.1 (hz a (mem_insert_self _ _))
    rw [Subring.closure_eq] at hy hw
    by_cases hw0 : w = 0
    · refine ⟨v, hv, hv0, fun c hc => ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · rw [← e1, hw0, div_zero, mul_zero]; exact W.zero_mem
      · exact hT c hc
    · refine ⟨v * w, W.mul_mem hv hw, mul_ne_zero hv0 hw0, fun c hc => ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · rw [← e1, mul_assoc, mul_div_cancel₀ _ hw0]; exact W.mul_mem hv hy
      · rw [mul_right_comm]; exact W.mul_mem (hT c hc) hw

lemma component_bound_closure_fractions (W : Subring E) {ι : Type} (T : Finset ι) (β : ι → E) (D : ℝ) (a0 : ι)
    (hW : ∀ w : ι → E, (∀ a ∈ T, w a ∈ W) → ‖w a0‖ ≤ D * ‖∑ a ∈ T, β a * w a‖)
    (z : ι → E) (hz : ∀ a ∈ T, z a ∈ closure (Subfield.closure (W : Set E) : Set E)) :
    ‖z a0‖ ≤ D * ‖∑ a ∈ T, β a * z a‖ := by
  have hc : IsClosed {z : ι → E | ‖z a0‖ ≤ D * ‖∑ a ∈ T, β a * z a‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hz' : z ∈ closure (Set.pi (T : Set ι) fun _ => (Subfield.closure (W : Set E) : Set E)) := by
    rw [closure_pi_set]; exact fun a ha => hz a ha
  refine closure_minimal (fun y hy => ?_) hc hz'
  obtain ⟨v, -, hv0, hT⟩ := exists_common_denominator_closure W T y fun a ha => hy a ha
  have := hW (fun a => v * y a) hT
  have e1 : ∑ a ∈ T, β a * (v * y a) = v * ∑ a ∈ T, β a * y a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [e1, norm_mul, norm_mul, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 hv0)

lemma exists_sum_of_mem_closure_union_image {R A : Type} [CommRing R] [AddCommGroup A] (Λ : Subring R) (b : A → R) (hb0 : b 0 = 1)
    (hb : ∀ a a', b (a + a') = b a * b a') (A' : AddSubgroup A) {w : R}
    (hw : w ∈ Subring.closure ((Λ : Set R) ∪ b '' (A' : Set A))) :
    ∃ (s : Finset A) (x : A → R), (∀ a ∈ s, a ∈ A' ∧ x a ∈ Λ) ∧ w = ∑ a ∈ s, x a * b a := by
  have h1 : (1 : R) ∈ Submodule.span Λ (b '' (A' : Set A)) := Submodule.subset_span ⟨0, A'.zero_mem, hb0⟩
  have : w ∈ Submodule.span Λ (b '' (A' : Set A)) := by
    induction hw using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · have := Submodule.smul_mem _ (⟨x, hx⟩ : Λ) h1
        rwa [Subring.smul_def, smul_eq_mul, mul_one] at this
      · exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | one => exact h1
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | neg x _ hx => exact Submodule.neg_mem _ hx
    | mul x y _ _ hx hy =>
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
      exact ⟨a + a', A'.add_mem ha ha', hb a a'⟩
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination Λ).1 this
  exact ⟨l.support, fun a => l a, fun a ha => ⟨hl ha, (l a).2⟩, by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]; rfl⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De

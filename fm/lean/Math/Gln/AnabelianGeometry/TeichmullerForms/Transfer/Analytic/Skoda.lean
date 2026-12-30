import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Division
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.FirstKind
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Components
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {W : IntermediateField Qbar F} {f : F} {e t : Set F}
variable {u : Set F} {E E' : R.domain ι → ℝ} {V : Submodule Qbar F}

theorem IsIndependent.mem_of_mem_span {n : ℕ} {c : Fin n → ℂ} (hc : IsIndependent ι c) {f : Fin n → F}
    (hf : ∀ j, f j ∈ R.ring) {h : R.domain ι → ℂ} (hh : h ∈ Submodule.span ℂ (value '' (V : Set F)))
    (he : ∀ p, h p = ∑ j, c j * value (f j) p) (j : Fin n) : f j ∈ V := by
  obtain ⟨l, h1, h2⟩ : ∃ l : ℂ →+ Qbar, (∀ y a, l (y * ι a) = l y * a) ∧ ∀ k, l (c k) = if k = j then 1 else 0 := by
    let := ι.toAlgebra
    have hs (x : Qbar) (y : ℂ) : x • y = y * ι x := mul_comm (ι x) y
    have hi : LinearIndependent Qbar c := Fintype.linearIndependent_iff.2 fun a ha => hc a (by simpa only [hs] using ha)
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hi)
    exact ⟨(Finsupp.lapply j ∘ₗ L).toAddMonoidHom, fun y a => by simp [← hs, mul_comm a], fun k => by
      simpa [Finsupp.single_apply] using congr($hL (.single k 1) j)⟩
  have key a : ∃ g ∈ V, g ∈ R.ring ∧ ∀ (z : Point F) hz, z g = l (a * h (point ι z hz)) := by
    clear he
    induction hh using Submodule.span_induction generalizing a with
    | mem _ hg =>
      obtain ⟨g, hg, rfl⟩ := hg
      by_cases hR : g ∈ R.ring
      · exact ⟨l a • g, V.smul_mem _ hg, R.ring.smul_mem hR _, fun z hz => by simp [value_point z hz hR, h1]⟩
      · exact ⟨0, V.zero_mem, R.ring.zero_mem, by simp [AffineModel.value_of_notMem _ hR]⟩
    | zero => exact ⟨0, V.zero_mem, R.ring.zero_mem, by simp⟩
    | add _ _ _ _ i i' =>
      obtain ⟨⟨g, a1, a2, a3⟩, g', b1, b2, b3⟩ := And.intro (i a) (i' a)
      exact ⟨_, add_mem a1 b1, add_mem a2 b2, fun z hz => by simp [z.value_add (hz a2) (hz b2), a3 z hz, b3 z hz, mul_add]⟩
    | smul b _ _ i => simpa [mul_assoc] using i (a * b)
  obtain ⟨g, hg, hR, hv⟩ := key 1
  by_contra hj
  obtain ⟨L, hL⟩ := exists_approaches ι (Classical.arbitrary (Point F))
  have := hL.neBot
  obtain ⟨z, hz, h0⟩ := ((hL.ring_le R).and (hL.ne_zero (sub_ne_zero.2 (ne_of_mem_of_not_mem hg hj)))).exists
  simp [z.value_sub (hz hR) (hz (hf j)), hv z hz, he, value_point z hz (hf _), h1, h2] at h0

theorem mem_span_mul_of_value (hu : u ⊆ R.ring) (hf : f ∈ R.ring) (h : (value f : R.domain ι → ℂ) ∈
    Submodule.span ℂ (value '' u) * Submodule.span ℂ (value '' (V ∩ R.ring : Set F))) : f ∈ Submodule.span Qbar u * V := by
  rw [Submodule.span_mul_span] at h
  refine IsIndependent.mem_of_mem_span (n := 1) (c := 1) (fun a => by simp) (fun _ => hf) (Submodule.span_mono ?_ h)
    (by simp) 0
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨_, Submodule.mul_mem_mul (Submodule.subset_span ha) hb.1, funext fun p => value_mul p (hu ha) hb.2⟩

variable (R) in
structure IsUnitSystem (e : Set F) : Prop where
  isLinearSystem : IsLinearSystem ⊤ e
  inverts : R.Inverts e

structure IsSemipositive (E : R.domain ι → ℝ) : Prop where
  isWeight : IsWeight E
  psh : ∃ φ c, ∀ p, SmoothPshAt φ p ∧ |φ p - 2 * Real.log (E p)| ≤ c
  growth : ∃ e, IsUnitSystem R e ∧ ∀ p, E p ≤ size e p

namespace IsUnitSystem
variable (h : IsUnitSystem R e)
include h

theorem subset : e ⊆ R.ring := fun f hf => (h.2 f hf).1

theorem mul (h' : IsUnitSystem R u) : IsUnitSystem R (e * u) :=
  ⟨h.1.mul h'.1, forall_mem_image2.2 fun a ha b hb =>
    ⟨mul_mem (h.2 a ha).1 (h'.2 b hb).1, mul_inv a b ▸ mul_mem (h.2 a ha).2 (h'.2 b hb).2⟩⟩

theorem pow (n : ℕ) : IsUnitSystem R (e ^ n) := by
  induction n with
  | zero => exact ⟨h.1.pow 0, by simp [AffineModel.Inverts]⟩
  | succ n ih => exact pow_succ e n ▸ ih.mul h

theorem size_mul_eq (h' : IsUnitSystem R u) (p : R.domain ι) : size (e * u) p = size e p * size u p :=
  size_mul p h.1.finite h'.1.finite h.subset h'.subset

theorem size_mul_pow (h' : IsUnitSystem R u) (n : ℕ) :
    size (e * u ^ n) = fun p : R.domain ι => size e p * size u p ^ n :=
  funext fun p => by rw [h.size_mul_eq (h'.pow n), size_pow p h'.1.finite h'.subset]

theorem isWeight : IsWeight (size e : R.domain ι → ℝ) :=
  let ⟨_, hs⟩ := h.1.nonempty
  ⟨continuous_size h.1.finite, fun p =>
    (norm_pos_iff.2 (h.2.value_ne_zero p hs (h.1.ne_zero hs))).trans_le (norm_le_size p h.1.finite hs)⟩

theorem exists_norm (ι : Qbar →+* ℂ) : ∃ (N : R.domain ι → ℝ) (c : ℝ), IsWeight N ∧
    (∀ p, N p ^ 2 = ∑ s ∈ h.1.finite.toFinset, ‖value s p‖ ^ 2) ∧ ∀ p, |Real.log (N p) - Real.log (size e p)| ≤ c := by
  have h1 (p : R.domain ι) : size e p ≤ √(∑ s ∈ h.1.finite.toFinset, ‖value s p‖ ^ 2) := by
    obtain ⟨s, hs, he⟩ := exists_size_eq p h.1.finite h.1.nonempty
    exact he ▸ Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := (‖value · p‖ ^ 2)) (fun _ _ => sq_nonneg _) (by simpa))
  have h0 := (h.isWeight (ι := ι)).2
  have h2 p := (h0 p).trans_le (h1 p)
  refine ⟨_, Real.log √h.1.finite.toFinset.card, ⟨by fun_prop, h2⟩, fun p => Real.sq_sqrt (by positivity), fun p => ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (h0 p) (h1 p))), ← Real.log_div (h2 p).ne' (h0 p).ne']
  refine Real.log_le_log (div_pos (h2 p) (h0 p)) (Real.le_sqrt_of_sq_le ?_)
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (pow_pos (h0 p) 2), ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun s hs => by grw [norm_le_size p h.1.finite (by simpa using hs)]

theorem isSemipositive : IsSemipositive (size e : R.domain ι → ℝ) := by
  obtain ⟨N, c, hN, hQ, hc⟩ := h.exists_norm ι
  refine ⟨h.isWeight, ⟨_, 2 * c, fun p => ⟨smoothPshAt_log_sum_norm_sq (S := h.1.finite.toFinset)
    (fun s _ => smoothAt_value p s) (hQ p ▸ (pow_pos (hN.2 p) 2).ne'), ?_⟩⟩, e, h, fun _ => le_rfl⟩
  simpa [← hQ, ← mul_sub] using hc p

theorem value_mem_bergman (hf : f ∈ C.topForms e) : value f ∈ bergman (size e : R.domain ι → ℝ) :=
  (mem_bergman h.isWeight.1).2 ⟨fun p => smoothAt_value p f, integrable_of_mem_topForms h.1 h.subset hf⟩

theorem bergman_le (hW : IsSmoothLevel W t) (hR : R.IsModelOf W) (he : IsFree W t e) :
    bergman (size e : R.domain ι → ℝ) ≤ Submodule.span ℂ (value '' (C.topForms e ∩ R.ring : Set F)) :=
  fun _ hf => mem_span_topForms hW hR he h.subset hf.1 ((mem_bergman h.isWeight.1).1 hf).2

end IsUnitSystem

theorem IsSemipositive.exists_span (hE : IsSemipositive E) (hu : IsUnitSystem R u) (m : ℕ) :
    ∃ b : Set F, b.Finite ∧ b ⊆ R.ring ∧ (bergman fun p => E p * size u p ^ m) ≤ Submodule.span ℂ (value '' b) := by
  obtain ⟨e, he, hle⟩ := hE.growth
  have h := he.mul (hu.pow m)
  obtain ⟨b, h1, h2, h3⟩ := exists_finite_span (ι := ι) h.1 h.subset
  refine ⟨b, h1, h2, (bergman_mono (hE.1.mul (hu.isWeight.pow m)) h.isWeight 1 fun p => ?_).trans
    fun f hf => h3 f hf.1 ((mem_bergman h.isWeight.1).1 hf).2⟩
  rw [he.size_mul_pow hu, one_mul]
  exact mul_le_mul_of_nonneg_right (hle p) (pow_nonneg (size_nonneg p) m)

theorem IsSemipositive.bergman_le (hE : IsSemipositive E) (hu : IsUnitSystem R u) {m : ℕ} (hm : u.ncard ≤ m) :
    (bergman fun p => E p * size u p ^ (m + 1)) ≤ Submodule.span ℂ (value '' u) * bergman fun p => E p * size u p ^ m := by
  obtain ⟨φ, c, hφ⟩ := hE.psh
  obtain ⟨N, c', hN, hQ, hc⟩ := hu.exists_norm ι
  have hw : IsWeight fun p => Real.exp (φ p / 2) :=
    ⟨((continuous_of_smoothAt fun p => (hφ p).1.1).div_const 2).rexp, fun _ => Real.exp_pos _⟩
  have e (k : ℕ) : (bergman fun p => E p * size u p ^ k) = bergman fun p => Real.exp (φ p / 2) * N p ^ k := by
    refine bergman_congr (hE.1.mul (hu.isWeight.pow k)) (hw.mul (hN.pow k)) (c / 2 + k * c') fun p => ?_
    rw [Real.log_mul (hE.1.2 p).ne' ((hu.isWeight.pow k).2 p).ne', Real.log_mul (hw.2 p).ne' ((hN.pow k).2 p).ne',
      Real.log_exp, Real.log_pow, Real.log_pow, abs_le]
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := And.intro (abs_le.1 (hφ p).2) (abs_le.1 (hc p))
    exact ⟨by linear_combination a2 / 2 + (k : ℝ) * b2, by linear_combination a1 / 2 + (k : ℝ) * b1⟩
  obtain ⟨b, hb, -, hle⟩ := hE.exists_span hu (m + 1)
  have := Module.Finite.span_of_finite ℂ (hb.image (value : F → R.domain ι → ℂ))
  simp only [e] at hle ⊢
  simp only [pow_succ, ← mul_assoc] at hle ⊢
  simpa using bergman_le_span_mul R.isPseudoconvex (fun p => (hφ p).1) (fun p s _ => smoothAt_value p s) hN hQ (m := m)
    (Nat.cast_pos.2 (((ncard_pos hu.1.finite).2 hu.1.nonempty).trans_le hm))
    (by rwa [Nat.cast_le, ← ncard_eq_toFinset_card u hu.1.finite]) (hw.mul (hN.pow m)) (fun p => by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (pow_pos (hN.2 p) 2), mul_pow, sq (Real.exp _), ← Real.exp_add,
        add_halves, pow_right_comm]) (Submodule.finiteDimensional_of_le hle)

variable (F) in
theorem skoda : Skoda F := by
  intro d C W t e u a m hW hx ht hs ha he hu hut hm f hf hfW
  let ι : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨R, hR, hi⟩ := exists_affineModel hW hx (((he.1.finite.union ht.finite).union hu.finite).insert f)
    (insert_subset hfW (union_subset (union_subset he.1.subset ht.subset) hu.subset))
  have ue : IsUnitSystem R e := ⟨he.1.mono le_top, fun g h => hi g (by simp [h])⟩
  have ut : IsUnitSystem R t := ⟨ht.mono le_top, fun g h => hi g (by simp [h])⟩
  have uu : IsUnitSystem R u := ⟨hu.mono le_top, fun g h => hi g (by simp [h])⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ g ∈ u, Dominated (NumberField.place ι) (t ^ a) c g :=
    Eventually.exists (f := atTop) <| hu.finite.eventually_all.2 fun g hg => by
      obtain ⟨n, -, hn⟩ := exists_dominated (ht.pow a).finite (ht.pow a).nonempty (hut hg)
      exact (eventually_ge_atTop _).mono fun c => ((hn (NumberField.place ι)).2 (by simp)).mono
  have h1 := ((ue.mul ut).mul (uu.pow _)).value_mem_bergman (ι := ι) hf
  rw [(ue.mul ut).size_mul_pow uu] at h1
  refine mem_span_mul_of_value uu.subset (hi f (.inl rfl)).1
    (((ue.mul ut).isSemipositive.bergman_le uu hm).trans (mul_le_mul' le_rfl ?_) h1)
  have h2 := ue.mul (ut.pow (a * m + 1))
  refine (bergman_mono ((ue.mul ut).isWeight.mul (uu.isWeight.pow m)) h2.isWeight (c ^ m) fun p => ?_).trans
    ((h2.bergman_le ⟨hW, ht, ha, hs⟩ hR (he.mul ht (ht.isFree.pow ht _))).trans
      (Submodule.span_mono (image_mono fun g hg => ⟨⟨hg.1, hR.mem g hg.2⟩, hg.2⟩)))
  obtain ⟨g, hg, hs⟩ := exists_size_eq p hu.finite hu.nonempty
  have := size_nonneg (e := e * t) p
  grw [hs, norm_value_le p (ht.pow a).finite (ut.pow a).subset (hc g hg)]
  rw [ue.size_mul_pow ut, ue.size_mul_eq ut, size_pow p ht.finite ut.subset]
  exact le_of_eq (by ring)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic

import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Skoda

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {W : IntermediateField Qbar F} {f : F} {e t : Set F}

variable (C W) in
def adjointSections (e₁ e₂ : Set F) : Submodule Qbar F where
  carrier := {f | f ∈ W ∧ ∀ g ∈ e₂, f * g ∈ C.topForms e₁}
  zero_mem' := by simp
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun g hg => by rw [add_mul]; exact add_mem (h.2 g hg) (h'.2 g hg)⟩
  smul_mem' c _ h := ⟨W.smul_mem h.1, fun g hg => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (h.2 g hg)⟩

theorem exists_adjointSection (ht : IsLinearSystem W t) (hx : ∀ i, C.x i ∈ W) {e₁ e₂ : Set F} (h₁ : IsLinearSystem W e₁)
    (h₂ : IsFree W t e₂) {z : Point F} {s s₁ s₂ : F} (hs : z.InChart t s) (hs₁ : s₁ ∈ e₁) (hs₂ : z.InChart e₂ s₂)
    {C' : Coordinates F d} (hC' : C'.IsEtaleAt W t z) (N : ℕ) :
    ∃ n ≥ N, ∃ f ∈ adjointSections C W (e₁ * t ^ n) e₂, z (f * s₂ / (s₁ * s ^ n * C.jacobian C'.x)) ≠ 0 := by
  have hfin := (finite_range C'.x).union (h₂.1.finite.image (· / s₂))
  obtain ⟨b, hb, hz, hd⟩ := hs.exists_denominator ht hfin
    (union_subset (range_subset_iff.2 hC'.x_mem) (image_subset_iff.2 fun g hg => h₂.div_mem_stalk ht hs₂ hg))
  obtain ⟨n, hn, h1, h2⟩ := ((eventually_ge_atTop N).and ((eventually_mul_pow_mem_sections ht hs.1 hb).and
    (hfin.eventually_all.2 fun g hg => eventually_mul_pow_mem_sections ht hs.1 (hd g hg)))).exists
  have := z.ne_zero_of_value_ne_zero hz
  have := ht.ne_zero hs.1
  have hw := C.wronskian_mem_topForms h1 fun i => h2 _ (.inl (mem_range_self i))
  rw [show (fun i => b * C'.x i * s ^ n / (b * s ^ n)) = C'.x by ext; field_simp] at hw
  refine ⟨n * (d + 1) + n, by omega, (b * s ^ n) ^ (d + 2) * C.jacobian C'.x * s₁ / s₂, ⟨?_, fun g hg => ?_⟩, ?_⟩
  · exact div_mem (mul_mem (mul_mem (pow_mem (mem_of_mem_sections h1) _)
      (C.jacobian_mem hx fun i => Point.mem_of_mem_stalk (hC'.x_mem i))) (h₁.subset hs₁)) (h₂.1.subset hs₂.1)
  · rw [pow_add t, pow_mul, mul_comm e₁]
    convert C.mul_mem_topForms (C.mul_mem_topForms hw (h2 _ (.inr ⟨g, hg, rfl⟩)))
      (mem_sections_of_mem hs₁ (h₁.subset hs₁)) using 1
    ring
  · refine ne_of_eq_of_ne ((congrArg z ?_).trans (z.value_pow b (d + 2))) (pow_ne_zero _ hz)
    field_simp [h₁.ne_zero hs₁, h₂.1.ne_zero hs₂.1, C.jacobian_ne_zero C']
    ring

theorem mem_span_mul_adjointSections (hW : IsSmoothLevel W t) (hR : R.IsModelOf W) {e₁ e₂ : Set F} (h₁ : IsFree W t e₁)
    (h₂ : IsLinearSystem W e₂) (hu : R.Inverts (e₁ ∪ e₂ ∪ t)) {φ : R.domain ι → ℝ} (hφ : ∀ p, SmoothPshAt φ p) {c : ℝ}
    (hc : ∀ p, |φ p - 2 * Real.log (size e₁ p) + 2 * Real.log (size e₂ p)| ≤ c) {n : ℕ} (hn : t.ncard ≤ n)
    (hf : f ∈ adjointSections C W (e₁ * t ^ (n + 1)) e₂) (hfR : f ∈ R.ring) :
    f ∈ Submodule.span Qbar t * adjointSections C W (e₁ * t ^ n) e₂ := by
  have ht := hW.isLinearSystem
  have u₁ : IsUnitSystem R e₁ := ⟨h₁.1.mono le_top, fun g h => hu g (by simp [h])⟩
  have u₂ : IsUnitSystem R e₂ := ⟨h₂.mono le_top, fun g h => hu g (by simp [h])⟩
  have ut : IsUnitSystem R t := ⟨ht.mono le_top, fun g h => hu g (by simp [h])⟩
  have un k := u₁.mul (ut.pow k)
  have hE : IsSemipositive fun p : R.domain ι => size e₁ p / size e₂ p := by
    obtain ⟨g, hg⟩ := h₂.nonempty
    have ug : IsUnitSystem R {g⁻¹} := ⟨⟨by simp, by simp, by simpa using (h₂.ne_zero hg).symm, by simp⟩, by
      simpa [AffineModel.Inverts] using (u₂.2 g hg).symm⟩
    refine ⟨u₁.isWeight.div u₂.isWeight, ⟨φ, c, fun p => ⟨hφ p, ?_⟩⟩, _, u₁.mul ug, fun p => ?_⟩
    · rw [Real.log_div (u₁.isWeight.2 p).ne' (u₂.isWeight.2 p).ne', mul_sub, ← sub_add]
      exact hc p
    rw [div_le_iff₀ (u₂.isWeight.2 p), u₁.size_mul_eq ug, mul_assoc, ← ug.size_mul_eq u₂]
    refine le_mul_of_one_le_right (size_nonneg p) (le_trans ?_ (norm_le_size p (ug.mul u₂).1.finite (mul_mem_mul rfl hg)))
    simp [h₂.ne_zero hg]
  have hw k := hE.1.mul (ut.isWeight.pow k)
  have e k (p : R.domain ι) : size e₁ p / size e₂ p * size t p ^ k = size (e₁ * t ^ k) p / size e₂ p := by
    rw [u₁.size_mul_pow ut, div_mul_eq_mul_div]
  refine mem_span_mul_of_value ut.subset hfR ((hE.bergman_le ut hn).trans (mul_le_mul' le_rfl fun h hh => ?_) ?_)
  · obtain ⟨b, -, hb, hle⟩ := hE.exists_span ut n
    obtain ⟨k, a, f, hi, hf, he⟩ := exists_independent_sum le_rfl (Submodule.span_mono (image_mono hb) (hle hh))
    refine mem_span_of_eq_sum he fun j => ⟨⟨hR.mem _ (hf j), fun g hg => ?_⟩, hf j⟩
    have := (un n).bergman_le hW hR (h₁.mul ht (ht.isFree.pow ht n)) <|
      mul_mem_bergman (hw n) (un n).isWeight hh (fun p => smoothAt_value p g) 1 fun p => by
        rw [e, ← mul_comm_div]
        exact mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (norm_le_size p h₂.finite hg) (size_nonneg p)) (size_nonneg p)
    exact hi.mem_of_mem_span (fun j => R.ring.mul_mem (hf j) (u₂.subset hg))
      (Submodule.span_mono (image_mono inter_subset_left) this)
      (fun p => by simp [he, value_mul p (hf _) (u₂.subset hg), Finset.sum_mul, mul_assoc]) j
  refine (mem_bergman (hw _).1).2 ⟨fun p => smoothAt_value p f, (integrable_finsetSum h₂.finite.toFinset fun g hg =>
    integrable_of_mem_topForms (un _).1 (un _).subset (hf.2 g (by simpa using hg))).mono'
      ((((continuous_value f).norm.pow 2).measurable.div ((hw _).1.pow 2).measurable).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)⟩
  obtain ⟨g, hg, hs⟩ := exists_size_eq p h₂.finite h₂.nonempty
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (h₂.finite.mem_toFinset.2 hg))
  rw [Real.norm_of_nonneg (by positivity), e, hs, value_mul p hfR (u₂.subset hg), norm_mul, div_pow, div_div_eq_mul_div, mul_pow]

theorem exists_adjoint_generator (hW : IsSmoothLevel W t) (hR : R.IsModelOf W) {e₁ e₂ : Set F}
    (h₁ : IsFree W t e₁) (h₂ : IsFree W t e₂) (hu : R.Inverts (e₁ ∪ e₂ ∪ t)) {φ : R.domain ι → ℝ}
    (hφ : ∀ p, SmoothPshAt φ p) {c : ℝ} (hc : ∀ p, |φ p - 2 * Real.log (size e₁ p) + 2 * Real.log (size e₂ p)| ≤ c)
    {z : Point F} {s s₁ s₂ : F} (hs : z.InChart t s) (hs₁ : z.InChart e₁ s₁) (hs₂ : z.InChart e₂ s₂)
    {C' : Coordinates F d} (hC' : C'.IsEtaleAt W t z) {N : ℕ} (hN : t.ncard ≤ N) :
    ∃ f ∈ W, (∀ g ∈ e₂, f * g ∈ C.topForms (e₁ * t ^ N)) ∧ z (f * s₂ / (s₁ * s ^ N * C.jacobian C'.x)) ≠ 0 := by
  have ht := hW.isLinearSystem
  have hx i := hR.mem _ (R.x_mem i)
  obtain ⟨n, hn, f, hf, h0⟩ := exists_adjointSection ht hx h₁.1 h₂ hs hs₁.1 hs₂ hC' N
  contrapose! h0
  refine And.right (a := f * s₂ / (s₁ * s ^ n * C.jacobian C'.x) ∈ z.ring) ?_
  induction n, hn using Nat.le_induction generalizing f with
  | base =>
    have he := h₁.mul ht (ht.isFree.pow ht N)
    have hz := hs₁.mul (hs.pow N)
    exact ⟨Point.mem_ring_of_mem_stalk (hC'.div_mem_stalk ht hx (he.1.subset hz.1) (fun _ => he.div_mem_stalk ht hz)
      (hf.2 _ hs₂.1) (mul_mem hf.1 (h₂.1.subset hs₂.1))), h0 f hf.1 hf.2⟩
  | succ n hn ih =>
    obtain ⟨G, hG⟩ := R.fg
    obtain ⟨R', hR', hi⟩ := exists_affineModel hW.fg hx (G.finite_toSet.insert f)
      (insert_subset hf.1 fun g hg => hR.mem g (hG ▸ Algebra.subset_adjoin hg))
    have hle : R.ring ≤ R'.ring := hG ▸ Algebra.adjoin_le fun g hg => (hi g (.inr hg)).1
    have hsize e (he : e ⊆ e₁ ∪ e₂) (p : R'.domain ι) : size e (restrict hle p) = size e p :=
      iSup_congr fun g => by rw [value_restrict hle p (hu g (.inl (he g.2))).1]
    have := mem_span_mul_adjointSections hW hR' h₁ h₂.1 (fun g hg => ⟨hle (hu g hg).1, hle (hu g hg).2⟩)
      (fun p => (isMorphism_restrict hle).smoothPshAt (hφ _)) (c := c)
      (fun p => by rw [← hsize e₁ subset_union_left, ← hsize e₂ subset_union_right]; exact hc _) (hN.trans hn) hf
      (hi f (.inl rfl)).1
    refine Submodule.mul_induction_on this (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have ha := hs.div_mem (Submodule.span_le.2 (fun g hg => mem_sections_of_mem hg (ht.subset hg)) ha)
      rw [show a * b * s₂ / (s₁ * s ^ (n + 1) * C.jacobian C'.x) = a / s * (b * s₂ / (s₁ * s ^ n * C.jacobian C'.x)) by ring]
      exact ⟨mul_mem ha (ih b hb).1, by rw [z.value_mul ha (ih b hb).1, (ih b hb).2, mul_zero]⟩
    · rw [add_mul, add_div]
      exact ⟨add_mem ha.1 hb.1, by rw [z.value_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic

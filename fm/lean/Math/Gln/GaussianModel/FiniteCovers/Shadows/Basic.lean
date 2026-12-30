import Gln.GaussianModel.FiniteCovers.Shadows.Notation
import Gln.GaussianModel.Foundations.Motives.Reductions.Order

namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {Ω : SubField L} {F G : L.Sheaf ι} {v : L.Place} {s t x : ℝ}

theorem ae_weight {J : L.Div} {p : L.Place → Prop} : (∀ᵐ v ∂weight J, p v) ↔ ∀ᵐ v, 0 < order J v → p v := by
  simp [weight, ae_withDensity_iff (measurable_order J).ennreal_ofReal]

theorem integral_weight (J : L.Div) (f : L.Place → ℝ) : ∫ v, f v ∂weight J = ∫ v, order J v * f v := by
  simp [weight, integral_withDensity_eq_integral_toReal_smul (measurable_order J).ennreal_ofReal, order_nonneg]

namespace Probe
variable (P : Probe L Z)

theorem ae_of {p : L.Place → Prop} (h : ∀ᵐ v, p v) : ∀ᵐ v ∂P.μ, p v := ae_weight.2 (h.mono fun _ h _ => h)

theorem mass : P.μ.real univ = ddeg P.J := by simpa [integral_order P.nonneg] using integral_weight P.J fun _ => 1

structure Good (v : L.Place) : Prop where
  pos : 0 < order P.J v
  hasOrder : HasOrder v P.J (order P.J v)

theorem ae_good : ∀ᵐ v ∂P.μ, P.Good v := ae_weight.2 ((ae_hasOrder P.nonneg).mono fun _ h p => ⟨p, h⟩)

variable {P} in
theorem Good.regular (h : P.Good v) : RegularPlace v := h.hasOrder.regular h.pos

@[fun_prop] theorem measurable_len (x) (F : L.Sheaf ι) : Measurable (P.len x F) :=
  (measurable_id.lenTo ((measurable_order _).const_mul x)).div (measurable_order _)

@[fun_prop] theorem measurable_corank (s t) (F : L.Sheaf ι) : Measurable (P.layerCorank s t F) := by unfold layerCorank; fun_prop

@[simp] theorem layerCorank_move (g) (F : L.Sheaf ι) : P.layerCorank s t (move g F) = P.layerCorank s t F := by ext; simp [layerCorank, len]

theorem layerCorank_eq (F : L.Sheaf ι) (v) :
    P.layerCorank s t F v = Nat.card ι - (lenTo F v ((s + t) * order P.J v) - lenTo F v (s * order P.J v)) / (t * order P.J v) := by
  unfold layerCorank len; ring

section
variable (hs : 0 ≤ s) (ht : 0 < t)
include hs ht

theorem corank_le_tail (p : 0 < order P.J v) (F : L.Sheaf ι) : P.layerCorank s t F v ≤ tail F v (s * order P.J v) := by
  rw [layerCorank_eq, sub_le_comm, le_div_iff₀ (by positivity)]
  linarith [le_lenTo_sub F v (a := s * order P.J v) (b := (s + t) * order P.J v) (by positivity) (by nlinarith)]

theorem tail_le_corank (p : 0 < order P.J v) (F : L.Sheaf ι) : tail F v ((s + t) * order P.J v) ≤ P.layerCorank s t F v := by
  rw [layerCorank_eq, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [lenTo_sub_le F v (a := s * order P.J v) (b := (s + t) * order P.J v) (by positivity) (by nlinarith)]

theorem corank_mem_Icc (F : L.Sheaf ι) (v) : P.layerCorank s t F v ∈ Icc (0 : ℝ) (Nat.card ι) := by
  obtain p | p := (order_nonneg P.J v).eq_or_lt
  · simp [layerCorank_eq, ← p]
  · exact ⟨(tail_nonneg ..).trans (P.tail_le_corank hs ht p F), (P.corank_le_tail hs ht p F).trans (tail_le_card ..)⟩

theorem integrable_corank₂ (F : L.Sheaf ι) (ν : Measure L.Place) [IsFiniteMeasure ν] : Integrable (P.layerCorank s t F) ν :=
  .of_mem_Icc _ _ (by fun_prop) (.of_forall (P.corank_mem_Icc hs ht F))

theorem layerCorank_anti (l : F ≤ G) (v) : P.layerCorank s t G v ≤ P.layerCorank s t F v := by
  have p := order_nonneg P.J v
  simp only [layerCorank_eq, lenTo_sub _ v (mul_nonneg hs p) (by nlinarith : _ ≤ (s + t) * order P.J v)]
  gcongr _ - ?_ / _
  exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun a => sub_le_sub_left (tail_anti l v a) _

theorem layerCorank_sheaf (p : 0 < order P.J v) {X : L.Sub ι} (x : Bdl X) : P.layerCorank s t (sheaf X) v = Nat.card ι - rk X := by
  rw [layerCorank_eq, lenTo_sheaf x v (by positivity), lenTo_sheaf x v (by positivity)]; field_simp; ring

end

variable {P} {f g : L.Place → ℝ} {V V' : L.Div}

namespace Galois

protected theorem const (c : ℝ) : P.Galois fun _ => c := ⟨fun _ => c, measurable_const, by simp⟩

theorem comp₂ (φ : ℝ × ℝ → ℝ) (m : Measurable φ) : P.Galois f → P.Galois g → P.Galois fun v => φ (f v, g v) :=
  fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, m.comp (a.prodMk b), by filter_upwards [e, k] with v e k; simp [e, k]⟩

protected theorem add : P.Galois f → P.Galois g → P.Galois fun v => f v + g v := comp₂ _ measurable_add
protected theorem sub : P.Galois f → P.Galois g → P.Galois fun v => f v - g v := comp₂ _ measurable_sub
protected theorem mul : P.Galois f → P.Galois g → P.Galois fun v => f v * g v := comp₂ _ measurable_mul

protected theorem sum {α : Type*} {S : Finset α} {f : α → L.Place → ℝ} (h : ∀ a ∈ S, P.Galois (f a)) : P.Galois fun v => ∑ a ∈ S, f a v := by
  simp only [← Finset.sum_apply]; exact Finset.sum_induction _ P.Galois (fun _ _ => Galois.add) (.const 0) h

theorem congr (h : P.Galois f) (e : ∀ᵐ v ∂P.μ, g v = f v) : P.Galois g :=
  h.imp fun _ k => ⟨k.1, by filter_upwards [e, k.2] with v e k using e.trans k⟩

theorem exists_set (h : P.Galois f) {A : Set ℝ} (m : MeasurableSet A) : ∃ U, MeasurableSet U ∧ ∀ᵐ v ∂P.μ, P.ζ v ∈ U ↔ f v ∈ A :=
  let ⟨_, a, e⟩ := h; ⟨_, a m, e.mono fun v e => by simp [e]⟩

end Galois

theorem Over.galois_layerCorank (o : P.Over Ω) (h : P.sheaves Ω F) (s t) : P.Galois (P.layerCorank s t F) := by
  have k x : P.Galois (P.len x F) := (lt_or_ge 0 x).elim (o.galois h) fun l =>
    (Galois.const 0).congr (by simp [len, lenTo_of_nonpos (mul_nonpos_of_nonpos_of_nonneg l (order_nonneg ..))])
  exact (Galois.const _).sub (((k _).sub (k _)).mul (.const _))

variable (P) in
theorem isDiv_self : P.IsDiv P.J := ⟨P.nonneg, 1, 1, measurable_const, by simp⟩

theorem isDiv_part {U} (m : MeasurableSet U) (p : 0 ≤ V) (e : order V =ᵐ[volume] (P.ζ ⁻¹' U).indicator (order P.J)) : P.IsDiv V :=
  ⟨p, U.indicator 1, 1, measurable_const.indicator m, fun z => by by_cases h : z ∈ U <;> simp [h],
    e.mono fun v e => by by_cases h : P.ζ v ∈ U <;> simp [e, h]⟩

protected theorem IsDiv.smul : P.IsDiv V → 0 ≤ t → P.IsDiv (t • V) := fun ⟨n, g, C, m, b, e⟩ p =>
  ⟨smul_nonneg p n, _, t * C, m.const_mul t, fun z => ⟨mul_nonneg p (b z).1, mul_le_mul_of_nonneg_left (b z).2 p⟩, by
    filter_upwards [e, order_smul n p] with v e k; rw [k, e, mul_assoc]⟩

protected theorem IsDiv.add : P.IsDiv V → P.IsDiv V' → P.IsDiv (V + V') := fun ⟨n, g, C, m, b, e⟩ ⟨n', g', C', m', b', e'⟩ =>
  ⟨add_nonneg n n', fun z => g z + g' z, C + C', m.add m', fun z => ⟨add_nonneg (b z).1 (b' z).1, add_le_add (b z).2 (b' z).2⟩, by
    filter_upwards [e, e', order_add n n'] with v e e' k; rw [k, e, e', add_mul]⟩

variable (P) in
theorem sheaves_sheaf {X : L.Sub ι} (h : Ω X) : P.sheaves Ω (sheaf X) := fun _ q => q.1 h

theorem IsDiv.sheaves (h : P.IsDiv V) : P.sheaves Ω (ideal V) := fun _ q => q.2 V h

end Probe
end FiniteCoverTheory.Shadows

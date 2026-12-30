import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable {P R : Type} [Group P] [AddCommGroup R]

theorem iteratedDifference_cons_apply (k : P) (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ (k :: l) Φ g = IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g := rfl

theorem pf_left (h : P) (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ l (fun x => Φ (h * x)) g = IteratedDifference₃ l Φ (h * g) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih => rw [iteratedDifference_cons_apply, iteratedDifference_cons_apply, ih, ih, mul_assoc]

theorem iteratedDifference_sub_apply (l : List P) (Φ Ψ : P → R) (g : P) : IteratedDifference₃ l (fun x => Φ x - Ψ x) g = IteratedDifference₃ l Φ g - IteratedDifference₃ l Ψ g := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih => rw [iteratedDifference_cons_apply, iteratedDifference_cons_apply, iteratedDifference_cons_apply, ih, ih]; abel

theorem iteratedDifference_comp_hom_apply (σ : P →* P) (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ l (Φ ∘ σ) g = IteratedDifference₃ (l.map σ) Φ (σ g) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih => rw [List.map_cons, iteratedDifference_cons_apply, iteratedDifference_cons_apply, ih, ih, map_mul]

variable [TopologicalSpace P] [IsTopologicalGroup P] {N : Subgroup P} {j : ℕ} {Φ : P → R}

theorem Dg_mul_left (H : IsDegreeBelow N j Φ) {h : P} (hh : h ∈ N) : IsDegreeBelow N j fun x => Φ (h * x) :=
  ⟨H.1.comp_continuous (continuous_const_mul h), fun l hl hN g hg => by rw [pf_left]; exact H.2 l hl hN _ (mul_mem hh hg)⟩

theorem Dg_mul_left_sub (H : IsDegreeBelow N (j + 1) Φ) {h : P} (hh : h ∈ N) : IsDegreeBelow N j fun x => Φ (h * x) - Φ x := by
  refine ⟨(Dg_mul_left H hh).1.sub H.1, fun l hl hN g hg => ?_⟩
  have c : ∀ k ∈ N, IteratedDifference₃ l Φ k = IteratedDifference₃ l Φ 1 := fun k hk => by
    have := H.2 (k :: l) (by simp [hl]) (by simpa [hk] using hN) 1 (one_mem _)
    rwa [iteratedDifference_cons_apply, one_mul, sub_eq_zero] at this
  rw [iteratedDifference_sub_apply, pf_left, c _ (mul_mem hh hg), c _ hg, sub_self]

theorem Dg_mul_right_sub (H : IsDegreeBelow N (j + 1) Φ) {h : P} (hh : h ∈ N) : IsDegreeBelow N j fun x => Φ (x * h) - Φ x := by
  refine ⟨(H.1.comp_continuous (continuous_mul_const h)).sub H.1, fun l hl hN g hg => ?_⟩
  have := H.2 (l ++ [h]) (by simp [hl]) (fun k hk => by
    rcases List.mem_append.1 hk with hk | hk
    · exact hN k hk
    · rwa [List.mem_singleton.1 hk]) g hg
  rwa [IteratedDifference₃, List.foldr_append] at this

omit [IsTopologicalGroup P] in
theorem isDegreeBelow_succ (H : IsDegreeBelow N j Φ) : IsDegreeBelow N (j + 1) Φ := by
  refine ⟨H.1, fun l hl hN g hg => ?_⟩
  cases l with
  | nil => simp at hl
  | cons k l =>
    have h2 := H.2 l (by simpa using hl) (fun a ha => hN a (List.mem_cons_of_mem _ ha))
    rw [iteratedDifference_cons_apply, h2 _ hg, h2 _ (mul_mem hg (hN k List.mem_cons_self)), sub_self]
end

theorem measure_product_lemma_six : DegreeFiltrationProperties := by
  intro p _ P _ _ _ N j
  have A : ∀ f ∈ DegreeFiltrationSet p N j, ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N (j + 1) Φ → ∀ g ∈ N,
      Φ (g * f) = Φ g + Φ f - Φ 1 ∧ Φ (f * g) = Φ g + Φ f - Φ 1 := by
    intro f hf k Φ H g hg
    have h1 := hf.2 k _ (Dg_mul_left_sub H hg)
    have h2 := hf.2 k _ (Dg_mul_right_sub H hg)
    simp only [mul_one, one_mul] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  have I : ∀ f ∈ DegreeFiltrationSet p N j, f⁻¹ ∈ DegreeFiltrationSet p N j := fun f hf => ⟨inv_mem hf.1, fun k Φ H => by
    have h1 := (A f hf k Φ (isDegreeBelow_succ H) _ (inv_mem hf.1)).1
    rw [inv_mul_cancel] at h1
    linear_combination -h1 - hf.2 k Φ H⟩
  refine ⟨A, ⟨⟨⟨⟨DegreeFiltrationSet p N j, fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun k Φ H => ?_⟩⟩, ⟨one_mem _, fun _ _ _ => rfl⟩⟩, fun {a} ha => I a ha⟩, rfl⟩,
    fun f hf => ⟨hf.1, fun k Φ H => hf.2 k Φ (isDegreeBelow_succ H)⟩, fun g hg f hf => ?_, fun σ hσ hN f hf => ⟨hN f hf.1, fun k Φ H => ?_⟩⟩
  · rw [(A b hb k Φ (isDegreeBelow_succ H) a ha.1).1, ha.2 k Φ H, hb.2 k Φ H, add_sub_cancel_right]
  · have hc : g * f * g⁻¹ ∈ N := mul_mem (mul_mem hg hf.1) (inv_mem hg)
    refine ⟨mul_mem hc (inv_mem hf.1), fun k Φ H => ?_⟩
    have h1 := (A _ (I f hf) k Φ H _ hc).1
    have h2 := A f hf k _ (Dg_mul_left H hg) _ (inv_mem hg)
    have h3 := h2.1.trans h2.2.symm
    simp only [mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel, one_mul] at h3
    have h4 := (A f hf k Φ H _ (inv_mem hf.1)).1
    rw [inv_mul_cancel] at h4
    linear_combination h1 - h3 - h4
  · have := hf.2 k (Φ ∘ σ) ⟨H.1.comp_continuous hσ, fun l hl hl' g hg => by
      rw [iteratedDifference_comp_hom_apply]
      refine H.2 _ (by simp [hl]) (fun a ha => ?_) _ (hN g hg)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hN b (hl' b hb)⟩
    simpa using this
end ProPGrothendieck.MeasureValuedCocycles

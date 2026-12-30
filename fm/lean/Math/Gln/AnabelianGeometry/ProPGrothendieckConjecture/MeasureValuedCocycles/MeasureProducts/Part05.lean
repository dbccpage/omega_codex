import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

private theorem Dl_comp_monoidHom₂ {P R : Type} [Group P] [AddCommGroup R] (σ : P →* P) (Φ : P → R) (l : List P) (g : P) :
    IteratedDifference₃ l (Φ ∘ σ) g = IteratedDifference₃ (l.map σ) Φ (σ g) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = IteratedDifference₃ (l.map σ) Φ (σ g * σ k) - IteratedDifference₃ (l.map σ) Φ (σ g)
    rw [ih, ih, map_mul]

private theorem iteratedDifference_append_map_eq_pow_mul (hPM : IteratedDifferencePermutation) {P R : Type} [Group P] [TopologicalSpace P] [Pf P] [CommRing R] (N : Subgroup P) (Φ : P → R) (c : R)
    {ι : Type} (a a' : ι → P) (ha : ∀ i, a i ∈ N) (ha' : ∀ i, a' i ∈ N)
    (h : ∀ i (β : P → R), IsLocallyConstant β → (∀ k ∈ N, ∀ k' ∈ N, β (k * k') = β k + β k') → β (a i) = c * β (a' i))
    (l : List ι) : ∀ l0 : List P, (∀ k ∈ l0, k ∈ N) → IsDegreeBelow N (l0.length + l.length + 1) Φ →
      IteratedDifference₃ (l0 ++ l.map a) Φ 1 = c ^ l.length * IteratedDifference₃ (l0 ++ l.map a') Φ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro l0 h0 hΦ
    obtain ⟨h1, h2⟩ := hPM P R N l0 (l.map a) Φ (by simpa [add_assoc] using hΦ) h0 (by simpa using fun i _ => ha i)
    have h3 := h i _ h1 h2
    have h4 := ih (l0 ++ [a' i]) (by
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h0 k hk
      · rw [List.mem_singleton.1 hk]; exact ha' i) (by convert hΦ using 1; simp; omega)
    simp only [List.append_assoc, List.singleton_append] at h4
    simp only [List.map_cons, List.length_cons] at h3 ⊢
    rw [h3, h4]; ring

theorem measure_product_lemma_five_of_lemmas : IteratedDifferencePermutation → FreePairDegreeLemma := by
  intro hPM p _ P _ _ _ A j k Φ σ b τ ⟨hc, hN, hY⟩ hΦ
  refine ⟨⟨hΦ.1.comp_continuous hc, fun l hl h g hg => ?_⟩, fun t => ?_⟩
  · rw [Dl_comp_monoidHom₂]
    refine hΦ.2 _ (by simpa using hl) ?_ _ (hN g hg)
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hN a (h a ha)
  have hm : ∀ t b, A.Y t b ∈ A.N := fun t b => by
    change A.ex _ = 1
    simp [FreePair₂.Y, A.xy]
  have := iteratedDifference_append_map_eq_pow_mul hPM A.N Φ (PadicInt.toZModPow k b) (fun i => σ (A.Y (t i) 1)) (fun i => A.Y (τ (t i)) 1)
    (fun i => hN _ (hm _ _)) (fun i => hm _ _) (fun i β h1 h2 => ?_) (List.ofFn id) [] (by simp) (by simpa using hΦ)
  · rw [FreePair₂.sy, Dl_comp_monoidHom₂, FreePair₂.sy]
    simpa [List.map_ofFn, Function.comp_def] using this
  obtain ⟨q, hq, h3⟩ := hY (t i)
  have h0 : β 1 = 0 := by simpa using h2 1 (one_mem _) 1 (one_mem _)
  have h4 := h2 q hq q⁻¹ (inv_mem hq)
  rw [mul_inv_cancel, h0] at h4
  let f : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun s => ofAdd (β (A.Y (τ (t i)) (toAdd s)))) fun s s' => by
    rw [← ofAdd_add, ← h2 _ (hm _ _) _ (hm _ _)]
    simp [FreePair₂.Y, mul_assoc]
  let g : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
    MonoidHom.mk' (fun s => ofAdd (PadicInt.toZModPow k (toAdd s) * β (A.Y (τ (t i)) 1))) fun s s' => by simp [add_mul]
  have hfg : f = g := by
    refine continuous_hom_padicInt_ext_one f g ?_ ((isLocallyConstant_toZModPow₉ k).comp fun r => ofAdd (r * β (A.Y (τ (t i)) 1))).continuous (by simp [f, g])
    refine h1.continuous.comp (f := fun s => A.Y (τ (t i)) (toAdd s)) ?_
    unfold FreePair₂.Y
    fun_prop
  have h5 : β (A.Y (τ (t i)) b) = PadicInt.toZModPow k b * β (A.Y (τ (t i)) 1) := DFunLike.congr_fun hfg (ofAdd b)
  simp only [h3]
  rw [h2 _ (mul_mem hq (hm _ _)) _ (inv_mem hq), h2 _ hq _ (hm _ _), h5]
  linear_combination -h4
end ProPGrothendieck.MeasureValuedCocycles

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.AdditiveFunctionOnPowers

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

private theorem exists_symbol_of_degree_succ {j k : ℕ} {Φ : P → ZMod (p ^ k)} (hΦ : IsDegreeBelow A.N (j + 1) Φ) :
    ∃ s : LocallyConstant (Fin j → F) (ZMod (p ^ k)), A.IsSymbolOf j Φ s := by
  let S : (Fin j → P) → ZMod (p ^ k) := fun q => IteratedDifference₃ (List.ofFn fun i => q i * A.c 1 * (q i)⁻¹) Φ 1
  have hS : IsLocallyConstant S :=
    ps_aux hΦ.1 j (fun i (q : Fin j → P) => q i * A.c 1 * (q i)⁻¹) (fun i => by fun_prop) _ continuous_const
  have hq : ∀ q q' : Fin j → P, (∀ i, A.φ (q i) = A.φ (q' i)) → S q = S q' := by
    intro q q' h
    have := Dl_append_map_eq_pow_mul A.N Φ 1 (fun i => q i * A.c 1 * (q i)⁻¹) (fun i => q' i * A.c 1 * (q' i)⁻¹)
      (fun i => conj_cusp_mem_N A _ _) (fun i => conj_cusp_mem_N A _ _) (fun i β _ h2 => ?_) (List.ofFn id) [] (by simp) (by simpa using hΦ)
    · simpa [List.map_ofFn, Function.comp_def] using this
    have hn : q i * (q' i)⁻¹ ∈ A.N := by
      change A.φ _ = 1
      simp [h i]
    have e1 := h2 _ hn _ (conj_cusp_mem_N A (q' i) 1)
    have e2 := h2 _ (conj_cusp_mem_N A (q i) 1) _ hn
    have e3 : q i * (q' i)⁻¹ * (q' i * A.c 1 * (q' i)⁻¹) = q i * A.c 1 * (q i)⁻¹ * (q i * (q' i)⁻¹) := by group
    rw [e3] at e1
    linear_combination e1 - e2
  choose u hu using A.onto
  have hc : Continuous fun q : Fin j → P => A.φ ∘ q := continuous_pi fun i => A.φ.continuous_toFun.comp (continuous_apply i)
  have hQ : Topology.IsQuotientMap fun q : Fin j → P => A.φ ∘ q :=
    hc.isClosedMap.isQuotientMap hc fun t => ⟨u ∘ t, funext fun i => hu _⟩
  have e : ∀ q : Fin j → P, S q = S (u ∘ (A.φ ∘ q)) := fun q => hq _ _ fun i => (hu _).symm
  refine ⟨⟨fun t => S (u ∘ t), fun V => hQ.isOpen_preimage.1 ?_⟩, e⟩
  convert hS V using 1
  ext q
  simp only [Set.mem_preimage, ← e]

private theorem degree_of_symbol_zero {j k : ℕ} {Φ : P → ZMod (p ^ k)} (hΦ : IsDegreeBelow A.N (j + 1) Φ) (hs : A.IsSymbolOf j Φ 0) : IsDegreeBelow A.N j Φ := by
  have key : ∀ l : List P, (∀ k ∈ l, k ∈ A.N) → ∀ l0 : List P, l0.length + l.length = j →
      IteratedDifference₃ (l0.map (fun q => q * A.c 1 * q⁻¹) ++ l) Φ 1 = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ l0 h
      obtain rfl : l0.length = j := h
      have := hs l0.get
      rw [List.append_nil]
      refine Eq.trans ?_ this
      congr 1
      conv_lhs => rw [← List.ofFn_get l0, List.map_ofFn]
      rfl
    | cons a l ih =>
      intro hl l0 h
      have hl' : ∀ k ∈ l, k ∈ A.N := fun a ha => hl a (by simp [ha])
      obtain ⟨h1, h2⟩ := measure_product_lemma_seven P _ A.N (l0.map fun q => q * A.c 1 * q⁻¹) l Φ (by convert hΦ using 1; simp at h ⊢; omega)
        (fun x hx => by obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact conj_cusp_mem_N A q 1) hl'
      set β := fun k => IteratedDifference₃ (l0.map (fun q => q * A.c 1 * q⁻¹) ++ k :: l) Φ 1
      change ∀ k ∈ A.N, ∀ k' ∈ A.N, β (k * k') = β k + β k' at h2
      have h0 : β 1 = 0 := by simpa using h2 1 (one_mem _) 1 (one_mem _)
      let H : Subgroup P :=
        { carrier := {a | a ∈ A.N ∧ β a = 0}
          one_mem' := ⟨one_mem _, h0⟩
          mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [h2 a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
          inv_mem' := fun {a} ha => by
            have := h2 a ha.1 _ (inv_mem ha.1)
            rw [mul_inv_cancel, h0, ha.2, zero_add] at this
            exact ⟨inv_mem ha.1, this.symm⟩ }
      exact N_subset_of_conj_cusp_mem A H _ (h1.isClosed_fiber 0) (fun a ha => ha.2)
        (fun q => ⟨conj_cusp_mem_N A q 1, by simpa using ih hl' (l0 ++ [q]) (by simp at h ⊢; omega)⟩) a (hl a (by simp))
  refine ⟨hΦ.1, fun l hl h g hg => ?_⟩
  have h1 : IteratedDifference₃ l Φ 1 = 0 := key l h [] (by simpa using hl)
  have h2 : IteratedDifference₃ l Φ (1 * g) - IteratedDifference₃ l Φ 1 = 0 := hΦ.2 (g :: l) (by simp [hl]) (by simpa using ⟨hg, h⟩) 1 (one_mem _)
  rwa [one_mul, h1, sub_zero] at h2
end

theorem cuspidalInertia_SB_holds : FilledSurfaceGroupLemmaOne := by
  intro p _ g n P F _ _ _ _ _ _ A j k Φ hΦ
  refine ⟨exists_symbol_of_degree_succ A hΦ, degree_of_symbol_zero A hΦ, fun σ b τ s ⟨hc, hY⟩ hs => ?_⟩
  choose u hu hY using hY
  have hN : ∀ f ∈ A.N, σ f ∈ A.N :=
    N_subset_of_conj_cusp_mem A (A.N.comap σ) {f | A.φ (σ f) = 1} (isClosed_eq (A.φ.continuous_toFun.comp hc) continuous_const) (fun _ h => h) fun q => by
      rw [Subgroup.mem_comap, hY]
      exact conj_cusp_mem_N A _ _
  refine ⟨hN, ⟨hΦ.1.comp_continuous hc, fun l hl h g hg => ?_⟩, fun q => ?_⟩
  · rw [iteratedDifference_comp_hom_apply]
    refine hΦ.2 _ (by simpa using hl) ?_ _ (hN g hg)
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hN a (h a ha)
  have := Dl_append_map_eq_pow_mul A.N Φ (PadicInt.toZModPow k b) (fun i => u (q i) * A.c b * (u (q i))⁻¹) (fun i => u (q i) * A.c 1 * (u (q i))⁻¹)
    (fun i => conj_cusp_mem_N A _ _) (fun i => conj_cusp_mem_N A _ _) (fun i β h1 h2 => additive_conj_cusp_eq_toZModPow_mul A β h1 h2 _ _) (List.ofFn id) [] (by simp) (by simpa using hΦ)
  have e := hs fun i => u (q i)
  have e2 : (A.φ ∘ fun i => u (q i)) = τ ∘ A.φ ∘ q := funext fun i => hu _
  rw [e2] at e
  rw [iteratedDifference_comp_hom_apply, map_one, List.map_ofFn]
  simp only [Function.comp_def, hY] at e ⊢
  rw [← e, map_pow]
  simpa [List.map_ofFn, Function.comp_def] using this
end ProPGrothendieck.CuspidalExtension

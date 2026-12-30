import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part08

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem Dl_append_map_eq_pow_mul {P R : Type} [Group P] [TopologicalSpace P] [Pf P] [CommRing R] (N : Subgroup P) (Φ : P → R) (c : R)
    {ι : Type} (a a' : ι → P) (ha : ∀ i, a i ∈ N) (ha' : ∀ i, a' i ∈ N)
    (h : ∀ i (β : P → R), IsLocallyConstant β → (∀ k ∈ N, ∀ k' ∈ N, β (k * k') = β k + β k') → β (a i) = c * β (a' i))
    (l : List ι) : ∀ l0 : List P, (∀ k ∈ l0, k ∈ N) → IsDegreeBelow N (l0.length + l.length + 1) Φ →
      IteratedDifference₃ (l0 ++ l.map a) Φ 1 = c ^ l.length * IteratedDifference₃ (l0 ++ l.map a') Φ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro l0 h0 hΦ
    obtain ⟨h1, h2⟩ := measure_product_lemma_seven P R N l0 (l.map a) Φ (by simpa [add_assoc] using hΦ) h0 (by simpa using fun i _ => ha i)
    have h3 := h i _ h1 h2
    have h4 := ih (l0 ++ [a' i]) (by
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h0 k hk
      · rw [List.mem_singleton.1 hk]; exact ha' i) (by convert hΦ using 1; simp; omega)
    simp only [List.append_assoc, List.singleton_append] at h4
    simp only [List.map_cons, List.length_cons] at h3 ⊢
    rw [h3, h4]; ring

variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

omit [Pf P] in
theorem map_cusp_eq_one (t : ℤ_[p]) : A.φ (A.c t) = 1 := by
  have h1 : A.c 1 ∈ (A.φ.toMonoidHom.ker : Set P) := by
    rw [A.ker]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  have := continuous_hom_padicInt_ext_one (A.φ.toMonoidHom.comp (A.T.c (Fin.last n)).toMonoidHom) 1
    (A.φ.continuous_toFun.comp (A.T.c (Fin.last n)).continuous_toFun) continuous_const h1
  exact DFunLike.congr_fun this (ofAdd t)

omit [Pf P] in
theorem conj_cusp_mem_N (q : P) (t : ℤ_[p]) : q * A.c t * q⁻¹ ∈ A.N := by
  change A.φ _ = 1
  simp [map_cusp_eq_one]

omit [Pf P] [Pf F] in
theorem N_subset_of_conj_cusp_mem (H : Subgroup P) (S : Set P) (hS : IsClosed S) (hH : (H : Set P) ⊆ S) (h : ∀ q, q * A.c 1 * q⁻¹ ∈ H) : ∀ f ∈ A.N, f ∈ S := by
  intro f hf
  have h1 : f ∈ (A.φ.toMonoidHom.ker : Set P) := hf
  rw [A.ker] at h1
  refine closure_minimal (subset_trans ?_ hH) hS h1
  refine (Subgroup.closure_le H).2 fun a ha => ?_
  obtain ⟨b, rfl, hb⟩ := Group.mem_conjugatesOfSet_iff.1 ha
  obtain ⟨q, rfl⟩ := isConj_iff.1 hb
  exact h q

theorem additive_conj_cusp_eq_toZModPow_mul {k : ℕ} (β : P → ZMod (p ^ k)) (h1 : IsLocallyConstant β) (h2 : ∀ k ∈ A.N, ∀ k' ∈ A.N, β (k * k') = β k + β k') (q : P) (b : ℤ_[p]) :
    β (q * A.c b * q⁻¹) = PadicInt.toZModPow k b * β (q * A.c 1 * q⁻¹) := by
  let f : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun s => ofAdd (β (q * A.c (toAdd s) * q⁻¹))) fun s s' => by
    rw [← ofAdd_add, ← h2 _ (conj_cusp_mem_N A _ _) _ (conj_cusp_mem_N A _ _)]
    simp [FilledCuspSurfaceGroup.c, mul_assoc]
  let g : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
    MonoidHom.mk' (fun s => ofAdd (PadicInt.toZModPow k (toAdd s) * β (q * A.c 1 * q⁻¹))) fun s s' => by simp [add_mul]
  have hfg : f = g := by
    refine continuous_hom_padicInt_ext_one f g ?_ ((isLocallyConstant_toZModPow₉ k).comp fun r => ofAdd (r * β (q * A.c 1 * q⁻¹))).continuous (by simp [f, g])
    refine h1.continuous.comp (f := fun s => q * A.c (toAdd s) * q⁻¹) ?_
    unfold FilledCuspSurfaceGroup.c
    fun_prop
  exact DFunLike.congr_fun hfg (ofAdd b)
end ProPGrothendieck.CuspidalExtension

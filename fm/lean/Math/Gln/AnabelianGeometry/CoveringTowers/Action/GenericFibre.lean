import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cosets

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Polynomial

variable {p : ℕ} [Fact p.Prime] {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T₀]
  [TopologicalSpace T₀] {K : Crowell p T} {K₀ : Crowell p T₀} {j : T →ₜ* T₀}

theorem map_of_sub_one_ne_zero [IsFree p T₀] {x : T} (hx : j x ≠ 1) :
    Iwasawa.map p j (Iwasawa.of p x - 1) ≠ 0 := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  rw [map_sub, map_one, Iwasawa.map_of, sub_ne_zero]
  exact (map_ne_one_iff _ Iwasawa.of_injective).2 hx

theorem exists_map_smul_mem_range (hj : ∃ x, j x ≠ 1) (f : K.Transition K₀ j) (w : K₀.module) :
    ∃ a, Iwasawa.map p j a ≠ 0 ∧ ∃ v, f.hom v = Iwasawa.map p j a • w := by
  have := K₀.isFree
  have := f.finite
  obtain ⟨x, hx⟩ := hj
  let l : ℤ_[p][X] →ₗ[ℤ_[p]] K₀.module ⧸ LinearMap.range f.hom := Submodule.mkQ _ ∘ₗ
    (aeval (Iwasawa.map p j (Iwasawa.of p x - 1))).toLinearMap.smulRight w
  have hl : ¬ Function.Injective l := fun h => Polynomial.not_finite (.of_injective l h)
  simp only [injective_iff_map_eq_zero, not_forall] at hl
  obtain ⟨P, hP, hP₀⟩ := hl
  refine ⟨aeval (Iwasawa.of p x - 1) P, ?_⟩
  rw [← aeval_algHom_apply]
  refine ⟨fun h => ?_, (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom)).1 hP⟩
  obtain ⟨c, hc, hdvd⟩ := IsAlgebraic.exists_nonzero_dvd ⟨P, hP₀, h⟩
    (mem_nonZeroDivisors_of_ne_zero (map_of_sub_one_ne_zero hx))
  exact hc (by simpa using map_dvd (Iwasawa.augmentation p T₀) hdvd)

theorem exists_independent_transition (hj : ∃ x, j x ≠ 1) (f : K.Transition K₀ j) {ι : Type}
    [Fintype ι] {t : ι → T₀} (ht : ∀ i i' y, j y * t i = t i' → i = i') :
    ∃ v : ι × Fin (K₀.rank - 2) → K.module, ∀ c : ι × Fin (K₀.rank - 2) → Iwasawa p T,
      ∑ i, Iwasawa.map p j (c i) • f.hom (v i) = 0 → ∀ i, Iwasawa.map p j (c i) = 0 := by
  have := K.isFree
  have := K₀.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank K₀.finrank_module.ge
  choose a ha v hv using fun i : ι × Fin (K₀.rank - 2) =>
    exists_map_smul_mem_range hj f (Iwasawa.of p (t i.1) • b i.2)
  refine ⟨v, fun c hc i => ?_⟩
  have h := Fintype.linearIndependent_iff.1 hb
    (fun l => ∑ k, Iwasawa.map p j (c (k, l) * a (k, l)) * Iwasawa.of p (t k))
    (by simpa only [Fintype.sum_prod_type_right, hv, Finset.sum_smul, map_mul, mul_smul] using hc) i.2
  simpa [ha] using Iwasawa.map_eq_zero_of_sum_map_mul_of j ht h i.1

private theorem eq_zero_of_frame {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] {φ : Iwasawa p T →+* R} (g : K.module →ₛₗ[φ] V) {s : Iwasawa p T}
    (F : K.Frame s) (hs : φ s ≠ 0) {v : K.module} (hv : ∀ i, φ (F.toFree v i) = 0) : g v = 0 := by
  refine (smul_eq_zero_iff_right hs).1 ?_
  rw [← g.map_smulₛₗ, ← F.ofFree_toFree, F.ofFree.pi_apply_eq_sum_univ]
  simp [hv]

theorem eq_of_transition_eq (hj : ∃ x, j x ≠ 1) (f : K.Transition K₀ j) {ι : Type} [Fintype ι]
    {t : ι → T₀} (ht : ∀ i i' y, j y * t i = t i' → i = i')
    (hrank : K.rank - 2 = Nat.card ι * (K₀.rank - 2)) {R V : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V] {φ : Iwasawa p T →+* R}
    (hφ : ∀ a, φ a = 0 ↔ Iwasawa.map p j a = 0) (g : K.module →ₛₗ[φ] V) {w w' : K.module}
    (hw : f.hom w = f.hom w') : g w = g w' := by
  have := K₀.isFree
  rw [← sub_eq_zero, ← map_sub] at hw ⊢
  generalize w - w' = z at hw ⊢
  obtain ⟨v, hv⟩ := exists_independent_transition hj f ht
  obtain ⟨x, hx⟩ := hj
  let q := RingHom.ker (Iwasawa.map p j)
  have : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, ⟨F⟩⟩ := K.exists_frame q fun h =>
    map_of_sub_one_ne_zero hx (h (Iwasawa.of_sub_one_mem x))
  have hdep : ¬ LinearIndependent (Iwasawa p T ⧸ q)
      fun i l => Ideal.Quotient.mk q (F.toFree (Option.elim i z v) l) := fun h => by
    have := h.fintype_card_le_finrank
    simp [hrank] at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left c
  have hF (l) : F.toFree (∑ i, c i • Option.elim i z v) l ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using congrFun hc l
  have hf : f.hom (∑ i, c i • Option.elim i z v) = 0 :=
    eq_zero_of_frame (φ := (Iwasawa.map p j).toRingHom) ⟨f.hom.toAddHom, f.semilinear⟩ F hs hF
  have hsome := hv (fun i => c (some i)) (by simpa [f.semilinear, hw] using hf)
  have hnone : φ (c none) ≠ 0 := fun h => hi <| Ideal.Quotient.eq_zero_iff_mem.2 <| by
    cases i with
    | none => exact (hφ _).1 h
    | some i => exact hsome i
  simpa [hnone, fun i => (hφ _).2 (hsome i)] using
    eq_zero_of_frame g F (mt (hφ s).1 hs) fun l => (hφ _).2 (hF l)

end MainClauses.AnabelianReciprocity.Tower.Action

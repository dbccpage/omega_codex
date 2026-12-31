import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mul_mem_span_intermediateField (M E : IntermediateField K Ω) {a b : Ω}
    (ha : a ∈ Submodule.span M (E : Set Ω)) (hb : b ∈ Submodule.span M (E : Set Ω)) :
    a * b ∈ Submodule.span M (E : Set Ω) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    induction hb using Submodule.span_induction with
    | mem e' he' => exact Submodule.subset_span (mul_mem he he')
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul m u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul m u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

theorem mem_span_of_mem_subring_closure (M E : IntermediateField K Ω) {y : Ω}
    (hy : y ∈ Subring.closure ((M : Set Ω) ∪ (E : Set Ω))) : y ∈ Submodule.span M (E : Set Ω) := by
  induction hy using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · have : z = (⟨z, hz⟩ : M) • (1 : Ω) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem E))
    · exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | one => exact Submodule.subset_span (one_mem E)
  | add u v _ _ hu hv => exact add_mem hu hv
  | neg u _ hu => exact neg_mem hu
  | mul u v _ _ hu hv => exact mul_mem_span_intermediateField M E hu hv

theorem exists_div_span_of_mem_sup (M E : IntermediateField K Ω) {y : Ω} (hy : y ∈ M ⊔ E) :
    ∃ ν d : Ω, ν ∈ Submodule.span M (E : Set Ω) ∧ d ∈ Submodule.span M (E : Set Ω) ∧ d ≠ 0 ∧ y = ν / d := by
  have hy' : y ∈ (M ⊔ E).toSubfield := hy
  rw [IntermediateField.sup_toSubfield, ← M.toSubfield.closure_eq, ← E.toSubfield.closure_eq,
    ← Subfield.closure_union] at hy'
  obtain ⟨ν, hν, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 hy'
  by_cases hd0 : d = 0
  · refine ⟨0, 1, zero_mem _, Submodule.subset_span (one_mem E), one_ne_zero, ?_⟩
    rw [hd0, div_zero, zero_div]
  · exact ⟨ν, d, mem_span_of_mem_subring_closure M E hν, mem_span_of_mem_subring_closure M E hd, hd0, rfl⟩

end

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intermediateField_smul_eq_mul (M : IntermediateField K Ω) (m : M) (y : Ω) : m • y = (m : Ω) * y := by
  rw [Algebra.smul_def]; rfl

theorem sum_proj_mul_eq_zero_of_relation (L0 M L' E : IntermediateField K Ω) (h0M : L0 ≤ M) (hML : M ≤ L') (h0E : L0 ≤ E)
    (hfree : ∀ (r : ℕ) (b : Fin r → Ω), (∀ j, b j ∈ E) → LinearIndependent L0 b → ∀ c : Fin r → Ω,
      (∀ j, c j ∈ L') → ∑ j, c j * b j = 0 → ∀ j, c j = 0)
    (π : Ω →ₗ[M] M) {ι : Type} [Fintype ι] (c ν : ι → Ω) (hc : ∀ i, c i ∈ L')
    (hν : ∀ i, ν i ∈ Submodule.span M (E : Set Ω)) (hrel : ∑ i, c i * ν i = 0) :
    ∑ i, ((π (c i) : M) : Ω) * ν i = 0 := by
  choose F hFE hFspan using fun i => Submodule.mem_span_finite_of_mem_span (hν i)
  set G : Finset Ω := Finset.univ.biUnion F with hG
  have hGE : ∀ e ∈ G, e ∈ E := by
    intro e he
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 he
    exact hFE i hi
  set V : Submodule L0 Ω := Submodule.span L0 (G : Set Ω)
  have : FiniteDimensional L0 V := FiniteDimensional.span_finset L0 G
  have : Module.Free L0 V := Module.Free.of_divisionRing L0 V
  set bV := Module.finBasis L0 V
  set r := Module.finrank L0 V
  set b : Fin r → Ω := fun j => (bV j : Ω) with hbdef
  have hbli : LinearIndependent L0 b := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hVE : ∀ y ∈ V, y ∈ E := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem e he => exact hGE e he
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul a u _ hu =>
      rw [intermediateField_smul_eq_mul]
      exact mul_mem (h0E a.2) hu
  have hbE : ∀ j, b j ∈ E := fun j => hVE _ (bV j).2
  have hexp : ∀ e ∈ V, ∃ a : Fin r → Ω, (∀ j, a j ∈ L0) ∧ e = ∑ j, a j * b j := by
    intro e he
    refine ⟨fun j => (bV.repr ⟨e, he⟩ j : Ω), fun j => (bV.repr ⟨e, he⟩ j).2, ?_⟩
    have h1 := congrArg Subtype.val (bV.sum_repr ⟨e, he⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, intermediateField_smul_eq_mul] at h1
    exact h1.symm
  have hkey : ∀ i, ∀ y ∈ Submodule.span M (F i : Set Ω), ∃ n : Fin r → Ω, (∀ j, n j ∈ M) ∧ y = ∑ j, n j * b j := by
    intro i y hs
    induction hs using Submodule.span_induction with
    | mem e he =>
      have heV : e ∈ V := Submodule.subset_span (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩)
      obtain ⟨a, ha, hae⟩ := hexp e heV
      exact ⟨a, fun j => h0M (ha j), hae⟩
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨n, hn, rfl⟩ := hu
      obtain ⟨n', hn', rfl⟩ := hv
      refine ⟨n + n', fun j => add_mem (hn j) (hn' j), ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; ring
    | smul m u _ hu =>
      obtain ⟨n, hn, rfl⟩ := hu
      refine ⟨fun j => (m : Ω) * n j, fun j => mul_mem m.2 (hn j), ?_⟩
      rw [intermediateField_smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hν' : ∀ i, ∃ n : Fin r → Ω, (∀ j, n j ∈ M) ∧ ν i = ∑ j, n j * b j := fun i => hkey i _ (hFspan i)
  choose n hnM hnν using hν'
  have hcoef : ∀ j, ∑ i, c i * n i j = 0 := by
    refine hfree r b hbE hbli (fun j => ∑ i, c i * n i j)
      (fun j => sum_mem fun i _ => mul_mem (hc i) (hML (hnM i j))) ?_
    have e1 : ∑ i, c i * ν i = ∑ j, (∑ i, c i * n i j) * b j := by
      simp only [hnν, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [← e1]; exact hrel
  have hπ : ∀ j, ∑ i, ((π (c i) : M) : Ω) * n i j = 0 := by
    intro j
    have h2 : ∑ i, (⟨n i j, hnM i j⟩ : M) • c i = 0 := by
      simp only [intermediateField_smul_eq_mul]
      rw [← hcoef j]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h3 : π (∑ i, (⟨n i j, hnM i j⟩ : M) • c i) = 0 := by rw [h2, map_zero]
    rw [map_sum] at h3
    simp only [map_smul] at h3
    have h4 := congrArg Subtype.val h3
    rw [IntermediateField.coe_sum] at h4
    simp only [smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_zero] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∑ i, ((π (c i) : M) : Ω) * ν i = ∑ j, (∑ i, ((π (c i) : M) : Ω) * n i j) * b j := by
    simp only [hnν, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e2]
  simp [hπ]

end

end PadicSections.G.Mv

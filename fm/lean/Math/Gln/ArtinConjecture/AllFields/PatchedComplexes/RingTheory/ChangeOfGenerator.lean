import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.FlatnessByNorm
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open Ideal IsLocalRing ArtinAllFields.CyclicPatchedModules.OneModule₂
variable {A ι : Type} [CommRing A] {p q : ℕ} {u dL : ι → A} {σ a : ι} {𝔯 𝔞 𝔣 : Ideal A} {L L' γ s t t' c : A}

theorem sup_span_pair_eq_sup_sup : 𝔯 ⊔ span {s, t} = 𝔯 ⊔ span {t} ⊔ span {s} := by rw [sup_span_insert, sup_right_comm]
theorem simple_ne (d : IsSimple p σ 𝔯 L L' dL) : 𝔯 ⊔ span {(p : A), L} ≠ ⊤ := fun e => d.ne (e.ge trivial)
theorem simple_ne' (d : IsSimple p σ 𝔯 L L' dL) : 𝔯 ⊔ span {L} ≠ ⊤ := ne_top_of_le_ne_top (simple_ne d) (le_sup_left.trans sup_span_pair_eq_sup_sup.ge)

section
variable (h : IsFirst p u 𝔯 𝔞 L dL) (un : IsUnit (dL a))
include h un
theorem first_mod : 𝔞 ⊔ span {(p : A)} ⊔ span {u a} = 𝔯 ⊔ span {(p : A), L} := by rw [sup_span_pair_eq_sup_sup, sup_right_comm, h.quot a un]
theorem first_gen (m : s ∈ 𝔯) : ∃ γ, s - u a * γ ∈ 𝔞 := OneModule₂.mem_sup.1 ((h.quot a un).ge (mem_sup_left m))
theorem first_sup (b) : 𝔞 ⊔ span {u b} ⊔ span {u a} = 𝔯 ⊔ span {L} := by rw [sup_right_comm, h.quot a un, sup_of_mem (mem_sup_left (h.u_mem b))]

theorem first_gamma (d : IsSimple p σ 𝔯 L L' dL) (hγ : u σ - u a * γ ∈ 𝔞) : 𝔯 ⊔ span {(p : A), L} ⊔ span {L'} = 𝔯 ⊔ span {(p : A), L} ⊔ span {γ} := by
  rw [← sup_unit un (x := dL σ) (y := γ) (by by_mem h.law a σ γ (mem_sup_left hγ))]
  simpa only [sup_span_insert] using d.dσ
end

variable (𝔯 𝔞 L L' s t) in
def Good : Prop := ∀ γ, s - t * γ ∈ 𝔞 → (Ann (𝔞 ⊔ span {s}) t γ ∧ Ann (𝔞 ⊔ span {s}) γ t) ∧ 𝔯 ⊔ span {L, γ} = 𝔯 ⊔ span {L, L'}

theorem Good.unit (h : Good 𝔯 𝔞 L L' s t) (un : IsUnit c) (e : t' - t * c ∈ 𝔞) : Good 𝔯 𝔞 L L' s t' := fun γ k => by
  obtain ⟨h1, h2⟩ := h (γ * c) (by by_mem add_mem k (𝔞.mul_mem_left γ e))
  have := span_singleton_mul_right_unit un γ
  exact ⟨pair_congr h1 (sup_unit un (mem_sup_left e)) (by rw [this]), by rw [← h2, sup_span_insert, sup_span_insert, this]⟩

theorem step_of_good (h : IsFirst p u 𝔯 𝔞 L dL) (cm : IsCM (A ⧸ 𝔞)) (reg : Reg 𝔞 (p : A)) (free : Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1)))
    (g : ∀ a, IsUnit (dL a) → Good 𝔯 𝔞 L L' (u σ) (u a)) : IsStep p q u σ 𝔯 𝔞 L L' dL :=
  ⟨h, cm, reg, free, fun a γ u k => (g a u γ k).1, fun a γ u k => (g a u γ k).2⟩

theorem ann_col (h : Ann 𝔞 t γ) (c1 : Col 𝔞 c (𝔞 ⊔ 𝔣)) (c2 : Col (𝔞 ⊔ span {γ}) c (𝔞 ⊔ span {γ} ⊔ 𝔣)) : Ann (𝔞 ⊔ 𝔣) t γ := fun z => by
  rw [← c1, mul_left_comm, h, c2, sup_right_comm]

variable [IsLocalRing A]

theorem unit_of (ne : 𝔯 ≠ ⊤) (h : t' - t * c ∈ 𝔯) (u : IsUnit t') : IsUnit c := by_contra fun n =>
  (by by_mem add_mem (le_maximalIdeal ne h) ((maximalIdeal A).mul_mem_left t n) : t' ∈ maximalIdeal A) u

theorem gamma_small (h : IsStep p q u σ 𝔯 𝔞 L L' dL) (un : IsUnit (dL a)) (hγ : u σ - u a * γ ∈ 𝔞) (z) (hz : u a * z ∈ 𝔞) :
    z ∈ 𝔞 ⊔ span {u σ} ⊔ span {γ} * maximalIdeal A := by
  obtain ⟨w, hw⟩ := ann_ex (h.pair a γ un hγ).1 (mem_sup_left hz)
  by_cases n : IsUnit w
  · obtain ⟨v, e⟩ := n.exists_right_inv
    have := ((h.pair a (γ - z * v) un (by by_mem add_mem hγ (𝔞.mul_mem_left v hz))).1 z).1 (mem_sup_left hz)
    exact mem_sup_left (sup_le' le_rfl (mem_of_dvd _ ⟨-v, by linear_combination -γ * e⟩ hw) this)
  · exact Submodule.mem_sup.2 ⟨_, hw, _, mem_span_singleton_mul.2 ⟨w, n, rfl⟩, by ring⟩

end ArtinAllFields.CyclicPatchedModules.LocalRingTheory

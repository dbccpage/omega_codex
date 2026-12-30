import Mathlib

noncomputable section

namespace PadicSections.G.SubspaceMeetIndependence

open Module

theorem la {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (W0 W1 W2 : Submodule L V) (h0 : finrank L W0 ≤ 2) (h2 : finrank L W2 ≤ 2)
    (v : V) (hv0 : v ∈ W0) (hv1 : v ∉ W1) (h02 : W0 ⊓ W2 ≠ ⊥) (h12 : W1 ⊓ W2 ≠ ⊥)
    (h3 : ¬ W2 ≤ W0 ⊔ W1) : W0 ⊓ W1 ≤ W2 := by
  obtain ⟨u0, hu0, hu0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h02
  obtain ⟨u1, hu1, hyp498⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h12
  obtain ⟨hu00, hu02⟩ := Submodule.mem_inf.1 hu0
  obtain ⟨hu11, hu12⟩ := Submodule.mem_inf.1 hu1
  let S := Submodule.span L ({u0, u1} : Set V)
  have hS2 : S ≤ W2 := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hu02
    · exact hu12
  have hS01 : S ≤ W0 ⊔ W1 := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left hu00
    · exact Submodule.mem_sup_right hu11
  have hu0W1 : u0 ∈ W1 := by
    by_cases hS : 2 ≤ finrank L S
    · exact absurd ((Submodule.eq_of_le_of_finrank_le hS2 (h2.trans hS)) ▸ hS01) h3
    · push Not at hS
      have hs1 : L ∙ u1 ≤ S := Submodule.span_mono (by simp)
      have he : L ∙ u1 = S := Submodule.eq_of_le_of_finrank_le hs1
        (by rw [finrank_span_singleton hyp498]; omega)
      have : u0 ∈ L ∙ u1 := he ▸ Submodule.subset_span (by simp)
      exact (Submodule.span_le.2 (by simpa using hu11)) this
  have hI : W0 ⊓ W1 < W0 := by
    refine lt_of_le_of_ne inf_le_left fun h => hv1 ?_
    have : v ∈ W0 ⊓ W1 := by rw [h]; exact hv0
    exact (Submodule.mem_inf.1 this).2
  have hIr : finrank L ↥(W0 ⊓ W1) ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hI
    omega
  have hs0 : L ∙ u0 ≤ W0 ⊓ W1 := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.mem_inf.2 ⟨hu00, hu0W1⟩
  have he : L ∙ u0 = W0 ⊓ W1 := Submodule.eq_of_le_of_finrank_le hs0
    (by rw [finrank_span_singleton hu0ne]; exact hIr)
  rw [← he, Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact hu02

theorem meet {L V : Type} [Field L] [AddCommGroup V] [Module L V] (P0 T0 P1 T1 : V)
    (hi0 : ∀ α β : L, α • P0 + β • T0 = 0 → α = 0 ∧ β = 0)
    (hi1 : ∀ α β : L, α • P1 + β • T1 = 0 → α = 0 ∧ β = 0) (c : Fin 4 → L) (hc : c ≠ 0)
    (hrel : c 0 • P0 + c 1 • T0 + c 2 • P1 + c 3 • T1 = 0) :
    Submodule.span L {P0, T0} ⊓ Submodule.span L {P1, T1} ≠ ⊥ := by
  intro hbot
  have hm0 : c 0 • P0 + c 1 • T0 ∈ Submodule.span L {P0, T0} :=
    Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  have he : c 0 • P0 + c 1 • T0 = (-c 2) • P1 + (-c 3) • T1 := by
    rw [neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero, ← add_assoc]
    exact hrel
  have hm1 : c 0 • P0 + c 1 • T0 ∈ Submodule.span L {P1, T1} :=
    he ▸ Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  have hz : c 0 • P0 + c 1 • T0 = 0 := by
    have : c 0 • P0 + c 1 • T0 ∈ (⊥ : Submodule L V) := hbot ▸ Submodule.mem_inf.2 ⟨hm0, hm1⟩
    simpa using this
  obtain ⟨h0, h1⟩ := hi0 _ _ hz
  have hz' : c 2 • P1 + c 3 • T1 = 0 := by
    rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at hrel
    exact hrel
  obtain ⟨h2, h3⟩ := hi1 _ _ hz'
  apply hc
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem ind {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] (h : F →+* L)
    (dr : Derivation k F F) {n : ℕ} (b : Fin n → F) (j1 j2 : Fin n)
    (hW : b j1 * dr (b j2) ≠ b j2 * dr (b j1)) (α β : L)
    (hz : α • (fun j => h (b j)) + β • (fun j => h (dr (b j))) = 0) : α = 0 ∧ β = 0 := by
  have e1 := congrFun hz j1
  have e2 := congrFun hz j2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
  have hD : h (b j1) * h (dr (b j2)) - h (b j2) * h (dr (b j1)) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    intro h0
    apply hW
    exact sub_eq_zero.1 (h.injective (h0.trans (map_zero h).symm))
  have ha : α * (h (b j1) * h (dr (b j2)) - h (b j2) * h (dr (b j1))) = 0 := by
    linear_combination (h (dr (b j2))) * e1 - h (dr (b j1)) * e2
  have hb : β * (h (b j1) * h (dr (b j2)) - h (b j2) * h (dr (b j1))) = 0 := by
    linear_combination (-(h (b j2))) * e1 + h (b j1) * e2
  exact ⟨(mul_eq_zero.1 ha).resolve_right hD, (mul_eq_zero.1 hb).resolve_right hD⟩

end PadicSections.G.SubspaceMeetIndependence

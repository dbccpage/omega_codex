import Mathlib

namespace PadicSections
namespace G

theorem card_torsion_mul_le {A : Type*} [AddCommGroup A] (T : ℕ → AddSubgroup A)
    (hT : ∀ (n : ℕ) (x : A), x ∈ T n ↔ n • x = 0) (a b : ℕ) (ha : Finite (T a))
    (hb : Finite (T b)) :
    Finite (T (a * b)) ∧ Nat.card (T (a * b)) ≤ Nat.card (T a) * Nat.card (T b) := by
  classical
  let c : A → A := fun y => if h : ∃ x : A, (a * b) • x = 0 ∧ b • x = y then h.choose else 0
  have hc : ∀ x : A, (a * b) • x = 0 → b • c (b • x) = b • x := by
    intro x hx
    have h : ∃ z : A, (a * b) • z = 0 ∧ b • z = b • x := ⟨x, hx, rfl⟩
    simp only [c, dif_pos h]
    exact h.choose_spec.2
  have h1 : ∀ x : T (a * b), (b • (x : A)) ∈ T a := by
    intro x
    rw [hT, smul_smul]
    exact (hT _ _).1 x.2
  have h2 : ∀ x : T (a * b), ((x : A) - c (b • (x : A))) ∈ T b := by
    intro x
    rw [hT, smul_sub, hc _ ((hT _ _).1 x.2), sub_self]
  let ψ : T (a * b) → T a × T b := fun x => (⟨_, h1 x⟩, ⟨_, h2 x⟩)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    rw [e1] at e2
    exact Subtype.ext (sub_left_inj.1 e2)
  refine ⟨Finite.of_injective ψ hψ, ?_⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective ψ hψ

theorem card_torsion_le_pow_of_independent_le {A : Type*} [AddCommGroup A] (T : AddSubgroup A) (q d : ℕ)
    (hq : q.Prime) (hT : ∀ x : A, x ∈ T ↔ q • x = 0)
    (h : ∀ (s : ℕ) (x : Fin s → A), (∀ i, q • x i = 0) →
      (∀ n : Fin s → ℤ, ∑ i, n i • x i = 0 → ∀ i, (q : ℤ) ∣ n i) → s ≤ d) :
    Finite T ∧ Nat.card T ≤ q ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have : Fact (m + 1).Prime := ⟨hq⟩
  letI : Module (ZMod (m + 1)) T := AddCommGroup.zmodModule (n := m + 1) fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact (hT _).1 x.2)
  have hr : Module.rank (ZMod (m + 1)) T ≤ d := by
    apply rank_le
    intro s hs
    let e := s.equivFin
    refine h s.card (fun i => ((e.symm i : T) : A)) (fun i => (hT _).1 (e.symm i : T).2) ?_
    intro n hn i
    have hl2 := hs.comp _ e.symm.injective
    rw [Fintype.linearIndependent_iff] at hl2
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hl2 (fun i => (n i : ZMod (m + 1))) ?_ i)
    apply Subtype.ext
    simpa [Int.cast_smul_eq_zsmul] using hn
  have hlt : Module.rank (ZMod (m + 1)) T < Cardinal.aleph0 :=
    lt_of_le_of_lt hr (Cardinal.natCast_lt_aleph0)
  have hMF : Module.Finite (ZMod (m + 1)) T := by
    let b := Module.Basis.ofVectorSpace (ZMod (m + 1)) T
    obtain ⟨fi⟩ := b.nonempty_fintype_index_of_rank_lt_aleph0 hlt
    have hfi : Finite (Module.Basis.ofVectorSpaceIndex (ZMod (m + 1)) T) := @Finite.of_fintype _ fi
    exact Module.Finite.of_basis (ι := Module.Basis.ofVectorSpaceIndex (ZMod (m + 1)) T) b
  have hfin : Finite T := Module.finite_of_finite (ZMod (m + 1)) (M := T)
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite T
  have hf : Module.finrank (ZMod (m + 1)) T ≤ d := Module.finrank_le_of_rank_le hr
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod (m + 1)), ZMod.card]
  exact Nat.pow_le_pow_right hq.pos hf

end G
end PadicSections

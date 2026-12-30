import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.PBasisGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace FrobeniusPowerClosure

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [ExpChar Ω p]

theorem map_cl {f : Ω →+* Ω} (s : Set Ω) : (Subfield.closure s).map f ≤ Subfield.closure (f '' s) :=
  Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 (fun y hy => Subfield.subset_closure ⟨y, hy, rfl⟩))

theorem mem_map_iterateFrobenius (B : Subfield Ω) (n : ℕ) (y : Ω) :
    y ∈ B.map (iterateFrobenius Ω p n) ↔ ∃ b ∈ B, b ^ p ^ n = y := by
  simp [iterateFrobenius_def]

theorem frob_inj {a b : Ω} (h : a ^ p = b ^ p) : a = b := by
  apply frobenius_inj Ω p
  rw [frobenius_def, frobenius_def, h]

theorem rc (σ : Ω ≃+* Ω) (A A' : Subfield Ω) (h1 : A.map σ.toRingHom = A')
    (h2 : A'.map σ.toRingHom = A) (t : Ω) (ht : t ∈ A) (htp : ∀ y ∈ A, y ^ p ≠ t)
    (hspan : ∀ a ∈ A, ∃ b : Fin p → Ω, (∀ i, b i ∈ A) ∧ a = ∑ i, b i ^ p * t ^ (i : ℕ)) :
    ∀ e : ℕ, (∀ a ∈ A', a ^ p ^ e ∈ A) → A' = A := by
  have mσ : ∀ a ∈ A, σ a ∈ A' := fun a ha => h1 ▸ ⟨a, ha, rfl⟩
  have mσ' : ∀ a ∈ A', σ a ∈ A := fun a ha => h2 ▸ ⟨a, ha, rfl⟩
  have sA : ∀ y ∈ A', ∃ b ∈ A, σ b = y := fun y hy => by
    rw [← h1] at hy; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨b, hb, rfl⟩
  have sA' : ∀ y ∈ A, ∃ b ∈ A', σ b = y := fun y hy => by
    rw [← h2] at hy; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨b, hb, rfl⟩
  intro e
  induction e with
  | zero =>
    intro h
    have hle : A' ≤ A := fun a ha => by simpa using h a ha
    apply le_antisymm hle
    intro y hy
    obtain ⟨b, hb, rfl⟩ := sA' y hy
    exact mσ b (hle hb)
  | succ e ih =>
    intro h
    by_cases hc : ∀ a ∈ A', a ^ p ^ e ∈ A
    · exact ih hc
    exfalso
    push Not at hc
    obtain ⟨x₀, hx₀, hx₀A⟩ := hc
    set A'' := A'.map (iterateFrobenius Ω p (e + 1)) with hA''
    have hx : x₀ ^ p ^ (e + 1) ∈ A'' := (mem_map_iterateFrobenius p A' (e + 1) _).2 ⟨x₀, hx₀, rfl⟩
    have hxA : x₀ ^ p ^ (e + 1) ∈ A := h x₀ hx₀
    have hxn : ∀ y ∈ A, y ^ p ≠ x₀ ^ p ^ (e + 1) := by
      intro y hy hyx
      apply hx₀A
      have : y = x₀ ^ p ^ e := frob_inj p (by rw [hyx, pow_succ, pow_mul])
      rw [← this]; exact hy
    have hgen := PBasisGenerator.gen_x p A t hspan ht _ hxA hxn
    have hA''p : ∀ y ∈ A'', y ^ p ∈ A'' := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := (mem_map_iterateFrobenius p A' (e + 1) y).1 hy
      refine (mem_map_iterateFrobenius p A' (e + 1) _).2 ⟨a ^ p, pow_mem ha p, ?_⟩
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hpw : ∀ b ∈ A, b ^ p ^ (2 * (e + 1)) ∈ A'' := by
      intro b hb
      obtain ⟨a', ha', rfl⟩ := sA' b hb
      refine (mem_map_iterateFrobenius p A' (e + 1) _).2 ⟨σ (a' ^ p ^ (e + 1)), mσ _ (h a' ha'), ?_⟩
      rw [map_pow, ← pow_mul, ← pow_add]
      congr 1
      ring
    have iter : ∀ n : ℕ, A ≤ Subfield.closure ((A'' : Set Ω) ∪ {y | ∃ b ∈ A, b ^ p ^ n = y}) := by
      intro n
      induction n with
      | zero =>
        intro a ha
        exact Subfield.subset_closure (Or.inr ⟨a, ha, by simp⟩)
      | succ n ihn =>
        refine (le_of_eq hgen).trans ?_
        apply Subfield.closure_le.2
        rintro y (⟨a, ha, rfl⟩ | hy)
        · have ha' := ihn ha
          have hm := map_cl (f := frobenius Ω p) ((A'' : Set Ω) ∪ {y | ∃ b ∈ A, b ^ p ^ n = y})
            ⟨a, ha', rfl⟩
          refine Subfield.closure_mono ?_ hm
          rintro _ ⟨z, hz | ⟨b, hb, rfl⟩, rfl⟩
          · left; rw [frobenius_def]; exact hA''p z hz
          · right; refine ⟨b, hb, ?_⟩; rw [frobenius_def, ← pow_mul, pow_succ]
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact Subfield.subset_closure (Or.inl hx)
    have hAA : A ≤ A'' := by
      have := iter (2 * (e + 1))
      refine this.trans (Subfield.closure_le.2 ?_)
      rintro y (hy | ⟨b, hb, rfl⟩)
      · exact hy
      · exact hpw b hb
    obtain ⟨a, ha, hat⟩ := (mem_map_iterateFrobenius p A' (e + 1) t).1 (hAA ht)
    obtain ⟨b₀, hb₀, rfl⟩ := sA a ha
    have hb₀'' : b₀ ∈ A'' := hAA hb₀
    obtain ⟨c, hc, hcb⟩ := (mem_map_iterateFrobenius p A' (e + 1) b₀).1 hb₀''
    obtain ⟨d, hd, rfl⟩ := sA c hc
    have hz : σ (σ d) ∈ A := mσ' _ (mσ d hd)
    have ht' : t = (σ (σ d) ^ p ^ (2 * e + 1)) ^ p := by
      rw [← hat, ← hcb, map_pow, ← pow_mul, ← pow_mul]
      congr 1
      ring
    exact htp _ (pow_mem hz _) ht'.symm

end FrobeniusPowerClosure

end PadicSections.G.Mv

import Mathlib

namespace ArtinSoluble.CommonBasis

open Module

variable {κ A A' Ω : Type} [Field κ] [AddCommGroup A] [Module κ A] [AddCommGroup A'] [Module κ A']

theorem surjective_cons {n : ℕ} (f : Ω → A →ₗ[κ] κ) (q : Fin n → Ω) (w : Ω) (h : A)
    (hq : Function.Surjective (LinearMap.pi fun i => f (q i))) (h0 : ∀ i, f (q i) h = 0)
    (hw : f w h ≠ 0) :
    Function.Surjective (LinearMap.pi fun i => f ((Fin.cons w q : Fin (n+1) → Ω) i)) := by
  intro c
  obtain ⟨a, ha⟩ := hq (Fin.tail c)
  refine ⟨a + ((c 0 - f w a) / f w h) • h, funext fun i => Fin.cases ?_ (fun i => ?_) i⟩
  · simp [hw]
  · simpa [h0, Fin.tail] using congrFun ha i

theorem exists_ker [FiniteDimensional κ A] {n : ℕ} (f : Fin n → A →ₗ[κ] κ) (hn : n < finrank κ A) :
    ∃ h : A, h ≠ 0 ∧ ∀ i, f i h = 0 := by
  obtain ⟨h, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi f) (by simpa using hn))
  exact ⟨h, h2, fun i => congrFun (LinearMap.mem_ker.1 h1) i⟩

theorem exists_bijective [FiniteDimensional κ A] [FiniteDimensional κ A']
    (hd : finrank κ A ≤ finrank κ A') (f : Ω → A →ₗ[κ] κ) (f' : Ω → A' →ₗ[κ] κ)
    (apart : Ω → Ω → Prop) (hs : ∀ w z, apart w z → apart z w)
    (step : ∀ (n : ℕ) (q : Fin n → Ω) (h : A) (h' : A'), h ≠ 0 → h' ≠ 0 →
      ∃ w, (∀ i, apart w (q i)) ∧ f w h ≠ 0 ∧ f' w h' ≠ 0) :
    ∃ q : Fin (finrank κ A) → Ω, Pairwise (fun i j => apart (q i) (q j)) ∧
      Function.Bijective (LinearMap.pi fun i => f (q i)) ∧
      Function.Surjective (LinearMap.pi fun i => f' (q i)) := by
  have key : ∀ n ≤ finrank κ A, ∃ q : Fin n → Ω, Pairwise (fun i j => apart (q i) (q j)) ∧
      Function.Surjective (LinearMap.pi fun i => f (q i)) ∧
      Function.Surjective (LinearMap.pi fun i => f' (q i)) := by
    intro n
    induction n with
    | zero =>
      exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun _ => ⟨0, Subsingleton.elim _ _⟩,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨q, hq, h1, h2⟩ := ih (by omega)
      obtain ⟨h, hh, h0⟩ := exists_ker (fun i => f (q i)) hn
      obtain ⟨h', hh', h0'⟩ := exists_ker (fun i => f' (q i)) (hn.trans hd)
      obtain ⟨w, hw, a, a'⟩ := step n q h h' hh hh'
      refine ⟨Fin.cons w q, ?_, surjective_cons f q w h h1 h0 a, surjective_cons f' q w h' h2 h0' a'⟩
      intro i j hij
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd rfl hij
      · simpa using hw _
      · simpa using hs _ _ (hw _)
      · simpa using hq (fun e => hij (congrArg _ e))
  obtain ⟨q, hq, h1, h2⟩ := key _ le_rfl
  exact ⟨q, hq, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 h1, h1⟩, h2⟩

end ArtinSoluble.CommonBasis

import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

theorem Finsupp.ncard_weight_le_mul_le {σ : Type*} [Finite σ] {w : σ → ℕ}
    (hw : ∀ v, w v ≠ 0) {e : ℕ}
    (he : 0 < e) (s : ℕ) : {β : σ →₀ ℕ | weight w β ≤ e * s}.ncard ≤
      e ^ Nat.card σ * {β : σ →₀ ℕ | weight w β ≤ s}.ncard := by
  have := Fintype.ofFinite σ
  set A := {β : σ →₀ ℕ | weight w β ≤ e * s}
  set B := {β : σ →₀ ℕ | weight w β ≤ s}
  have : Finite B := finite_of_nat_weight_le w hw s
  have quotient_mem (a : A) : equivFunOnFinite.symm (a.1 · / e) ∈ B := by
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ a.2) he
    simp only [weight_eq_sum, Finset.mul_sum, smul_eq_mul, ← mul_assoc]
    gcongr with v
    exact Nat.mul_div_le (a.1 v) e
  let f (a : A) : (σ → Fin e) × B := (fun v ↦ ⟨a.1 v % e, Nat.mod_lt _ he⟩, ⟨_, quotient_mem a⟩)
  have injective : f.Injective := fun a b eq ↦ by
    obtain ⟨mod_eq, div_eq⟩ : (∀ v, a.1 v % e = b.1 v % e) ∧ ∀ v, a.1 v / e = b.1 v / e := by
      simpa [f, funext_iff] using eq
    ext v
    exact Nat.ext_div_mod (div_eq v) (mod_eq v)
  simpa [Nat.card_pi] using Nat.card_le_card_of_injective f injective

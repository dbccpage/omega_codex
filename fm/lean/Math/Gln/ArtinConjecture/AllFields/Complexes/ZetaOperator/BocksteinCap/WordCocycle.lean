import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.Bockstein
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
noncomputable section
namespace ArtinAllFields.Zeta.BocksteinCap
open Ch ArtinAllFields.Cx AmalgamFibre
open ArtinSoluble.Z.K (cob_cons cob_mul)
variable {q r : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K}

abbrev len (i : CyclicPatchedModules.Cap r) : ℕ := if i = none then 2 else 1

theorem deg_eq (η : List (CyclicPatchedModules.Cap r)) : CyclicPatchedModules.deg η = ((η.map len).sum : ℕ) := by
  induction η <;> simp_all [CyclicPatchedModules.deg, CyclicPatchedModules.capDeg]

theorem wordCo_cons (i : CyclicPatchedModules.Cap r) (η s) : wordCo S σ τ (i :: η) s = wordCo S σ τ [i] (s.take (len i + 1)) * wordCo S σ τ η (s.drop (len i)) := by
  cases i <;> rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩ <;> simp [wordCo, len]

theorem wordCo_letter (i : CyclicPatchedModules.Cap r) (s : List (GeneralLinearOver K 1)) (h : s.length = len i + 1) :
    wordCo S σ τ [i] s = letter (s.map fun u => τ (i.getD σ) (toH S u)) := by
  cases i
  · obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.1 h
    simp [wordCo, letter]
  · obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 h
    simp [wordCo, letter]

theorem wordCo_mul (γ : GeneralLinearOver K 1) (η : List (CyclicPatchedModules.Cap r)) (s) : wordCo S σ τ η (List.map (γ * ·) s) = wordCo S σ τ η s := by
  induction η generalizing s with
  | nil => rcases s with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> simp [wordCo]
  | cons i η ih =>
    rw [wordCo_cons, wordCo_cons i η, ← List.map_drop, ih]
    congr 1
    cases i <;> rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩ <;> simp [wordCo, len]

theorem wordCo_nil (η : List (CyclicPatchedModules.Cap r)) : wordCo S σ τ η [] = 0 := by simp [wordCo]

theorem wordCo_closed (c : IsCyc R q) (η : List (CyclicPatchedModules.Cap r)) (s) : cob (fun s => (wordCo S σ τ η s : R)) s = 0 := by
  have := neZero c
  have q0 : (q : R) = 0 := by obtain ⟨p, -, h, e, rfl⟩ := c; simp [h]
  have key (u v w : Multiplicative (ZMod q)) : letter [u, w] = letter [u, v] + letter [v, w] + q * letter [u, v, w] := by
    simp only [letter, val_div u v w]; push_cast; rw [Int.emod_def]; ring
  induction η generalizing s with
  | nil => rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩ <;> simp [wordCo, cob_cons]
  | cons i η ih =>
    cases i with
    | some a =>
      obtain ⟨l, e, cl⟩ : ∃ l : _ → _ → R, (∀ u v s, wordCo S σ τ (some a :: η) (u :: v :: s) = l u v * wordCo S σ τ η (v :: s)) ∧
          ∀ u v w, l u w = l u v + l v w := ⟨fun u v => letter [τ a (toH S u), τ a (toH S v)], by simp [wordCo, letter],
        fun u v w => by beta_reduce; rw [key _ (τ a (toH S v))]; simp [q0]⟩
      rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩
      iterate 3 simp [wordCo, cob_cons]
      have := ih (v :: w :: s)
      simp only [cob_cons, e, cob_mul, cl u v w] at this ⊢
      linear_combination -l u v * this
    | none =>
      obtain ⟨l, e, cl⟩ : ∃ l : _ → _ → _ → ℤ, (∀ u v w s, wordCo S σ τ (none :: η) (u :: v :: w :: s) = l u v w * wordCo S σ τ η (w :: s)) ∧
          ∀ u v w x, l v w x = l u w x - l u v x + l u v w := by
        have cl (u v w x : Multiplicative (ZMod q)) : letter [v, w, x] = letter [u, w, x] - letter [u, v, x] + letter [u, v, w] :=
          mul_left_cancel₀ (NeZero.ne (q : ℤ)) (by linear_combination key u w x - key u v x + key u v w - key v w x)
        exact ⟨fun u v w => letter [τ σ (toH S u), τ σ (toH S v), τ σ (toH S w)], by simp [wordCo, letter], fun _ _ _ _ => cl ..⟩
      rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, s⟩⟩⟩⟩
      iterate 4 simp [wordCo, cob_cons]
      have := ih (w :: x :: s)
      simp only [cob_cons, e, Int.cast_mul, cob_mul, cl u v w x, Int.cast_add, Int.cast_sub] at this ⊢
      linear_combination (l u v w : R) * this

end ArtinAllFields.Zeta.BocksteinCap

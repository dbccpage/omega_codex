import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DigitExtraction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits

noncomputable section

namespace PadicSections
namespace G
namespace OverwriteAveraging

open Finset

def overwriteOn {α β : Type} [DecidableEq α] (R : Finset α) (h : α → β) (σ : {a // a ∈ R} → β) : α → β :=
  fun a => if ha : a ∈ R then σ ⟨a, ha⟩ else h a

theorem avg {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (R : Finset α) (F : (α → β) → ℝ) :
    ∑ σ : {a // a ∈ R} → β, ∑ h : α → β, F (overwriteOn R h σ) =
      (Fintype.card ({a // a ∈ R} → β) : ℝ) * ∑ h : α → β, F h := by
  set e := Equiv.piEquivPiSubtypeProd (fun a => a ∈ R) (fun _ => β)
  have hu : ∀ h σ, overwriteOn R h σ = e.symm (σ, (e h).2) := by
    intro h σ; funext a
    simp only [overwriteOn, e, Equiv.piEquivPiSubtypeProd_symm_apply, Equiv.piEquivPiSubtypeProd_apply]
  have hs : ∀ G : (α → β) → ℝ, ∑ h : α → β, G h =
      ∑ s : {a // a ∈ R} → β, ∑ u : {a // ¬ a ∈ R} → β, G (e.symm (s, u)) := by
    intro G
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun h => by simp)
  simp_rw [hu]
  have h2 : ∀ σ : {a // a ∈ R} → β, ∑ h : α → β, F (e.symm (σ, (e h).2)) =
      (Fintype.card ({a // a ∈ R} → β) : ℝ) * ∑ u : {a // ¬ a ∈ R} → β, F (e.symm (σ, u)) := by
    intro σ
    rw [hs (fun h => F (e.symm (σ, (e h).2)))]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [h2]
  rw [← Finset.mul_sum, hs F]

end OverwriteAveraging
end G
end PadicSections

namespace PadicSections
namespace G
namespace OverwriteAveraging

open Finset

theorem prod_sum_ite (N : ℕ) {γ : Type} [Fintype γ] [DecidableEq γ] (τ0 : γ) (a : ℝ) :
    ∑ σ : Fin N → γ, ∏ c, (if σ c = τ0 then 1 - a else 1) = ((Fintype.card γ : ℝ) - a) ^ N := by
  rw [← Fintype.prod_sum (fun (_ : Fin N) (τ : γ) => if τ = τ0 then 1 - a else 1)]
  rw [Finset.prod_const, card_univ, Fintype.card_fin]
  congr 1
  have : ∀ τ : γ, (if τ = τ0 then 1 - a else 1) = 1 - (if τ = τ0 then a else 0) := by
    intro τ; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

def finExtendByZero₂ {N : ℕ} (τ : Fin N → ℕ) : ℕ → ℕ := fun x => if h : x < N then τ ⟨x, h⟩ else 0

theorem finExtendByZero_lt {N Q : ℕ} (τ : Fin N → ℕ) (hτ : ∀ c, τ c < Q) (hQ : 1 ≤ Q) (x : ℕ) : finExtendByZero₂ τ x < Q := by
  unfold finExtendByZero₂; split_ifs
  · exact hτ _
  · omega

theorem fin_sum_eq (Q N : ℕ) (τ : Fin N → ℕ) :
    ∑ c : Fin N, τ c * Q ^ (c : ℕ) = ∑ x ∈ range N, finExtendByZero₂ τ x * Q ^ x := by
  rw [Finset.sum_range (fun x => finExtendByZero₂ τ x * Q ^ x)]
  apply Finset.sum_congr rfl; intro c _; simp [finExtendByZero₂]

theorem fin_digit (Q N : ℕ) (hQ : 1 ≤ Q) (τ : Fin N → ℕ) (hτ : ∀ c, τ c < Q) (c0 : Fin N) :
    (∑ c : Fin N, τ c * Q ^ (c : ℕ)) / Q ^ (c0 : ℕ) % Q = τ c0 := by
  rw [fin_sum_eq]
  have := DigitExtraction.digit Q hQ (finExtendByZero₂ τ) (finExtendByZero_lt τ hτ hQ) c0 N c0.2
  rw [this]; simp [finExtendByZero₂]

theorem fin_lt (Q N : ℕ) (hQ : 1 ≤ Q) (τ : Fin N → ℕ) (hτ : ∀ c, τ c < Q) :
    ∑ c : Fin N, τ c * Q ^ (c : ℕ) < Q ^ N := by
  rw [fin_sum_eq]
  have := DigitExtraction.sum_le Q hQ (finExtendByZero₂ τ) (finExtendByZero_lt τ hτ hQ) N
  have : 1 ≤ Q ^ N := Nat.one_le_pow _ _ hQ
  omega

theorem fin_expand (Q N u : ℕ) (hQ : 1 ≤ Q) (hu : u < Q ^ N) :
    ∑ c : Fin N, (u / Q ^ (c : ℕ) % Q) * Q ^ (c : ℕ) = u := by
  rw [Finset.sum_range (fun x => (u / Q ^ x % Q) * Q ^ x) |>.symm]
  exact (DigitBoxExpansion.low_expand Q hQ N u hu).symm

end OverwriteAveraging
end G
end PadicSections

namespace PadicSections
namespace G
namespace OverwriteAveraging

open Finset

theorem count (Q N t : ℕ) (hQ : 1 ≤ Q) (W : Fin t → ℕ) (hW : ∀ r, W r < Q) (S : Finset (Fin N)) :
    ((Fintype.piFinset fun _ : Fin t => range (Q ^ N)).filter
      (fun e => ∀ c : Fin N, c ∈ S → ¬ ∀ r, e r / Q ^ (c : ℕ) % Q = W r)).card =
      ∏ c : Fin N, (if c ∈ S then Q ^ t - 1 else Q ^ t) := by
  classical
  set T := Fintype.piFinset fun c : Fin N =>
    if c ∈ S then (Fintype.piFinset fun _ : Fin t => range Q).erase W else Fintype.piFinset fun _ : Fin t => range Q
  have hWm : W ∈ Fintype.piFinset fun _ : Fin t => range Q := by
    rw [Fintype.mem_piFinset]; intro r; exact mem_range.2 (hW r)
  have hT : T.card = ∏ c : Fin N, (if c ∈ S then Q ^ t - 1 else Q ^ t) := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl; intro c _
    split_ifs
    · rw [card_erase_of_mem hWm, Fintype.card_piFinset]; simp
    · rw [Fintype.card_piFinset]; simp
  rw [← hT]
  apply Finset.card_bij' (fun (e : Fin t → ℕ) _ => fun (c : Fin N) (r : Fin t) => e r / Q ^ (c : ℕ) % Q)
    (fun (τ : Fin N → Fin t → ℕ) _ => fun (r : Fin t) => ∑ c : Fin N, τ c r * Q ^ (c : ℕ))
  · intro e he
    rw [mem_filter] at he
    rw [Fintype.mem_piFinset]; intro c
    have hd : (fun r => e r / Q ^ (c : ℕ) % Q) ∈ Fintype.piFinset fun _ : Fin t => range Q := by
      rw [Fintype.mem_piFinset]; intro r; exact mem_range.2 (Nat.mod_lt _ (by omega))
    split_ifs with hc
    · rw [mem_erase]; refine ⟨?_, hd⟩
      intro hEq; apply he.2 c hc; intro r; exact congrFun hEq r
    · exact hd
  · intro τ hτ
    rw [Fintype.mem_piFinset] at hτ
    have hτ' : ∀ c r, τ c r < Q := by
      intro c r
      have := hτ c
      split_ifs at this
      · rw [mem_erase, Fintype.mem_piFinset] at this; exact mem_range.1 (this.2 r)
      · rw [Fintype.mem_piFinset] at this; exact mem_range.1 (this r)
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun r => mem_range.2 (fin_lt Q N hQ (fun c => τ c r) (fun c => hτ' c r)), ?_⟩
    intro c hc hall
    have := hτ c
    rw [if_pos hc, mem_erase] at this
    apply this.1
    funext r
    rw [← hall r, fin_digit Q N hQ (fun c => τ c r) (fun c => hτ' c r)]
  · intro e he
    rw [mem_filter, Fintype.mem_piFinset] at he
    funext r
    exact fin_expand Q N (e r) hQ (mem_range.1 (he.1 r))
  · intro τ hτ
    rw [Fintype.mem_piFinset] at hτ
    have hτ' : ∀ c r, τ c r < Q := by
      intro c r
      have := hτ c
      split_ifs at this
      · rw [mem_erase, Fintype.mem_piFinset] at this; exact mem_range.1 (this.2 r)
      · rw [Fintype.mem_piFinset] at this; exact mem_range.1 (this r)
    funext c r
    exact fin_digit Q N hQ (fun c => τ c r) (fun c => hτ' c r) c

end OverwriteAveraging
end G
end PadicSections

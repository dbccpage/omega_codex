import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Group

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_listings_eq_prod_factorial {m : ℕ} (ms : ι → ℕ) (h : Fin m → ι)
    (hms : ∀ j, ms j = Fintype.card {a // h a = j}) :
    Fintype.card {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} = ∏ j, (ms j).factorial := by
  let σ₀ : Fin m ≃ (Σ j, Fin (ms j)) :=
    (Equiv.sigmaFiberEquiv h).symm.trans (Equiv.sigmaCongrRight fun j => Fintype.equivFinOfCardEq (hms j).symm)
  have h0 : ∀ a, (σ₀ a).1 = h a := fun a => rfl
  have e : {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} ≃ {τ : Equiv.Perm (Fin m) // h ∘ τ = h} :=
    { toFun := fun σ => ⟨σ.1.trans σ₀.symm, by
        funext a
        have := congrFun σ.2 a
        simp only [Function.comp_apply, Equiv.trans_apply] at this ⊢
        rw [← h0 (σ₀.symm (σ.1 a)), Equiv.apply_symm_apply, this]⟩
      invFun := fun τ => ⟨τ.1.trans σ₀, by
        funext a
        have := congrFun τ.2 a
        simp only [Function.comp_apply, Equiv.trans_apply] at this ⊢
        rw [h0, this]⟩
      left_inv := fun σ => Subtype.ext (Equiv.ext fun a => by simp)
      right_inv := fun τ => Subtype.ext (Equiv.ext fun a => by simp) }
  rw [Fintype.card_congr e]
  convert DomMulAct.stabilizer_card h using 1
  exact Finset.prod_congr rfl fun j _ => by rw [hms j]

theorem card_listings_eq_zero {m : ℕ} (ms : ι → ℕ) (h : Fin m → ι)
    (hms : ¬ ∀ j, ms j = Fintype.card {a // h a = j}) :
    Fintype.card {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ⟩ => hms fun j => ?_⟩
  have e : {a // h a = j} ≃ Fin (ms j) :=
    (σ.subtypeEquiv (p := fun a => h a = j) (q := fun x => x.1 = j) fun a => by simp [← hσ]).trans
      (Equiv.sigmaSubtype j)
  have := Fintype.card_congr e
  rw [Fintype.card_fin] at this
  exact this.symm

theorem sum_inv_prod_factorial_mul_card_eq_one {m : ℕ} (P : Finset (ι → ℕ)) (h : Fin m → ι)
    (hP : (fun j => Fintype.card {a // h a = j}) ∈ P) :
    ∑ ms ∈ P, (∏ j, ((ms j).factorial : ℂ))⁻¹ *
      (Fintype.card {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} : ℂ) = 1 := by
  rw [Finset.sum_eq_single (fun j => Fintype.card {a // h a = j})]
  · rw [card_listings_eq_prod_factorial _ h fun j => rfl]
    push_cast
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (Nat.factorial_pos _).ne')
  · intro ms _ hne
    rw [card_listings_eq_zero ms h fun hh => hne (funext hh)]
    simp
  · intro hn
    exact absurd hP hn

theorem sum_fib {m : ℕ} (ms : ι → ℕ) (f : (Fin m → ι) → ℂ) :
    ∑ h : Fin m → ι, (Fintype.card {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} : ℂ) * f h =
      ∑ σ : Fin m ≃ (Σ j, Fin (ms j)), f (Sigma.fst ∘ σ) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Fin m ≃ (Σ j, Fin (ms j)) => Sigma.fst ∘ ⇑σ)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.card_subtype, Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]),
    Finset.sum_const, nsmul_eq_mul]
end gen

section fin
variable {k : ℕ} (V : ∀ m, (Fin m → Fin k) → ℂ)
  (hinv : ∀ m (h : Fin m → Fin k) (σ : Equiv.Perm (Fin m)), V m (h ∘ σ) = V m h)
include hinv

theorem inv_equiv {m m' : ℕ} (e : Fin m ≃ Fin m') (h : Fin m' → Fin k) : V m (h ∘ e) = V m' h := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  exact hinv m h e

theorem sum_sigma (m : ℕ) (ms : Fin k → ℕ) :
    ∑ σ : Fin m ≃ (Σ j, Fin (ms j)), V m (Sigma.fst ∘ σ) =
      if ∑ j, ms j = m then (m.factorial : ℂ) * V (∑ j, ms j) (fun a => (finSigmaFinEquiv.symm a).1) else 0 := by
  split_ifs with hm
  · have key : ∀ σ : Fin m ≃ (Σ j, Fin (ms j)),
        V m (Sigma.fst ∘ σ) = V (∑ j, ms j) (fun a => (finSigmaFinEquiv.symm a).1) := by
      intro σ
      rw [← inv_equiv V hinv (σ.trans finSigmaFinEquiv)]
      congr 1
      funext a
      simp
    rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv ((finCongr hm.symm).trans finSigmaFinEquiv.symm), Fintype.card_fin, nsmul_eq_mul]
  · have : IsEmpty (Fin m ≃ (Σ j, Fin (ms j))) := ⟨fun σ => hm (by
      have := Fintype.card_congr σ
      simp only [Fintype.card_fin, Fintype.card_sigma] at this
      omega)⟩
    simp

theorem comb (R : ℕ) (hz : ∀ m (h : Fin m → Fin k), R < m → V m h = 0) :
    ∑ ms ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (R + 1)),
      (∏ j, ((ms j).factorial : ℂ))⁻¹ * V (∑ j, ms j) (fun a => (finSigmaFinEquiv.symm a).1) =
    ∑ m ∈ Finset.range (R + 1), ((m.factorial : ℂ))⁻¹ * ∑ h : Fin m → Fin k, V m h := by
  set P := Fintype.piFinset (fun _ : Fin k => Finset.range (R + 1)) with hPdef
  have step : ∀ m ∈ Finset.range (R + 1), ((m.factorial : ℂ))⁻¹ * ∑ h : Fin m → Fin k, V m h =
      ∑ ms ∈ P, if ∑ j, ms j = m then
        (∏ j, ((ms j).factorial : ℂ))⁻¹ * V (∑ j, ms j) (fun a => (finSigmaFinEquiv.symm a).1) else 0 := by
    intro m hm
    have hmR : m ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have e1 : ∑ h : Fin m → Fin k, V m h = ∑ ms ∈ P, (∏ j, ((ms j).factorial : ℂ))⁻¹ *
        ∑ σ : Fin m ≃ (Σ j, Fin (ms j)), V m (Sigma.fst ∘ σ) := by
      calc ∑ h : Fin m → Fin k, V m h
          = ∑ h : Fin m → Fin k, ∑ ms ∈ P, (∏ j, ((ms j).factorial : ℂ))⁻¹ *
              ((Fintype.card {σ : Fin m ≃ (Σ j, Fin (ms j)) // Sigma.fst ∘ σ = h} : ℂ) * V m h) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul, sum_inv_prod_factorial_mul_card_eq_one P h ?_, one_mul]
            simp only [hPdef, Fintype.mem_piFinset, Finset.mem_range]
            intro j
            have := Fintype.card_subtype_le (fun a : Fin m => h a = j)
            simp only [Fintype.card_fin] at this
            omega
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ms _ => ?_
            rw [← Finset.mul_sum, sum_fib]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ms _ => ?_
    rw [sum_sigma V hinv m ms]
    split_ifs with h
    · subst h
      have hf : ((∑ j, ms j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [mul_left_comm, inv_mul_cancel_left₀ hf]
    · simp
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ms _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hz _ _ (by simpa using h), mul_zero]
end fin
end ArtinGaloisProofs.A6Group

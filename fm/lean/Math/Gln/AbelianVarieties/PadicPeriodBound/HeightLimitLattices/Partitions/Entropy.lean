import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitConeStatements
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.Entropy

open Fintype Finset
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Classical
variable {W Ω Γ : Type} [Fintype W] [Fintype Ω]

theorem Unif.card_eq [Fintype Γ] {f : W → Γ} (h : Unif f) (a : Γ) :
    card W = card Γ * (univ.filter fun ω => f ω = a).card := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _),
    Finset.sum_congr rfl fun b _ => h b a]
  simp

theorem Unif.fib_eq [Fintype Γ] {f f' : W → Γ} (h : Unif f) (h' : Unif f') (a : Γ) :
    (univ.filter fun ω => f ω = a).card = (univ.filter fun ω => f' ω = a).card :=
  Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.2 ⟨a⟩) ((h.card_eq a).symm.trans (h'.card_eq a))

theorem Unif.compP {r : W → Ω} {f : Ω → Γ} (h : Unif r) (h' : Unif f) : Unif fun w => f (r w) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨o⟩⟩
  · have : IsEmpty W := ⟨fun w => hΩ.elim (r w)⟩
    intro a b; simp [Finset.univ_eq_empty]
  have key : ∀ a, (univ.filter fun w => f (r w) = a).card =
      (univ.filter fun ω => f ω = a).card * (univ.filter fun w => r w = o).card := fun a => by
    rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := univ.filter fun ω => f ω = a)
      (fun w hw => by simpa using hw), ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [← h ω o]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact ⟨fun x => x.2, fun x => ⟨by rw [x, hω], x⟩⟩
  intro a b
  rw [key, key, h' a b]

theorem unif_equiv (e : W ≃ Γ) : Unif e := fun a b => by
  have : ∀ a, (univ.filter fun ω => e ω = a).card = 1 := fun a =>
    Finset.card_eq_one.2 ⟨e.symm a, by ext w; simp [Equiv.eq_symm_apply]⟩
  rw [this, this]

theorem unif_hom [AddCommGroup W] [AddCommGroup Γ] {f : W → Γ} (hf : ∀ x y, f (x + y) = f x + f y)
    (hs : Function.Surjective f) : Unif f := fun a b => by
  obtain ⟨d, hd⟩ := hs (b - a)
  refine Finset.card_bijective (· + d) (Equiv.addRight d).bijective fun w => ?_
  simp only [mem_filter, mem_univ, true_and, hf, hd]
  constructor
  · rintro rfl; abel
  · intro h
    have : f w = b - (b - a) := eq_sub_of_add_eq h
    rw [this]; abel

theorem Unif.H_eq [Fintype Γ] [Nonempty W] {f : W → Γ} (h : Unif f) : FiniteEntropy₂.H f = Real.log (card Γ) := by
  refine FiniteEntropy₂.H_of_unif fun a => ?_
  have h1 : (card W : ℝ) = card Γ * (univ.filter fun ω => f ω = a).card := by exact_mod_cast h.card_eq a
  have h2 : (card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : (card Γ : ℝ) ≠ 0 := fun e => h2 (by rw [h1, e, zero_mul])
  unfold FiniteEntropy₂.pr
  rw [div_eq_div_iff h2 h3, one_mul, mul_comm]
  convert h1.symm

theorem Det.H_le {m : ℕ} {Y Y' : Setoid Ω} (h : Det m Y Y') :
    FiniteEntropy₂.H (Quotient.mk (Y ⊓ Y')) ≤ FiniteEntropy₂.H (Quotient.mk Y) + Real.log m := by
  choose s hs hx using h
  have emb : ∀ ω, Nonempty (s ω ↪ Fin m) := fun ω =>
    Function.Embedding.nonempty_of_card_le (by simpa using hs ω)
  have e := fun ω => (emb ω).some
  have pick : ∀ (q : Quotient Y) (ω : Ω), Quotient.mk Y ω = q → ∃ x : s q.out, Y' x ω := fun q ω hq => by
    obtain ⟨x, hx, hx'⟩ := hx q.out ω (Quotient.exact (q.out_eq.trans hq.symm))
    exact ⟨⟨x, hx⟩, hx'⟩
  choose x hx using pick
  let Z : Ω → Fin m := fun ω => e _ (x _ ω rfl)
  have hZ : ∀ q ω (hq : Quotient.mk Y ω = q), Z ω = e _ (x q ω hq) := by rintro _ ω rfl; rfl
  calc FiniteEntropy₂.H (Quotient.mk (Y ⊓ Y')) ≤ FiniteEntropy₂.H fun ω => (Quotient.mk Y ω, Z ω) := by
        refine FiniteEntropy₂.H_le_of_fun fun ω ω' hh => ?_
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hh
        dsimp only at h1 h2
        rw [hZ _ ω h1, hZ _ ω' rfl] at h2
        have h3 := (e _).injective h2
        refine Quotient.sound ⟨Quotient.exact h1, Y'.trans' (Y'.symm' (hx _ ω h1)) ?_⟩
        rw [h3]; exact hx _ ω' rfl
    _ ≤ _ := (FiniteEntropy₂.H_pair_le _ _).trans (by simpa using FiniteEntropy₂.H_le_log_card Z)

end HeightLimitLattices

import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.ParsevalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate ArtinGalois.BalanceStatements
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma span_coeffs {Y : Type*} {d : ℕ} (e : Fin d → Y → ℂ) (P : Fin d → Prop) {f : Y → ℂ}
    (hf : f ∈ Submodule.span ℂ (e '' {a | P a})) : ∃ β : Fin d → ℂ, (∀ a, β a ≠ 0 → P a) ∧ f = ∑ a, β a • e a := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    refine ⟨fun b => if b = a then 1 else 0, fun b hb => ?_, ?_⟩
    · by_cases h : b = a
      · rw [h]; exact ha
      · simp [h] at hb
    · simp
  | zero => exact ⟨0, fun a h => absurd rfl h, by simp⟩
  | add f f' _ _ h1 h2 =>
    obtain ⟨β, hβ, rfl⟩ := h1
    obtain ⟨β', hβ', rfl⟩ := h2
    refine ⟨β + β', fun a ha => ?_, by simp [add_smul, Finset.sum_add_distrib]⟩
    by_cases h : β a = 0
    · exact hβ' a (by simpa [h] using ha)
    · exact hβ a h
  | smul t f _ h =>
    obtain ⟨β, hβ, rfl⟩ := h
    refine ⟨t • β, fun a ha => hβ a (by intro h0; simp [h0] at ha), ?_⟩
    simp [Finset.smul_sum, smul_smul]

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]

lemma rep (q : V → ℕ) (hq : ∀ v, 2 ≤ q v) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)) (d : V → ℕ)
    (e : ∀ v, Fin (d v) → G v → ℂ) (j : ∀ v, Fin (d v) → ℕ) (L : ℕ)
    (hspan : ∀ v, ∀ k ≤ L, E v k = Submodule.span ℂ (e v '' {a | j v a ≤ k})) (l : ℝ) (hlL : l ≤ L)
    {F : (∀ v, G v) → ℂ} (hF : F ∈ BoundedLengthSpan q E l) :
    ∃ c : (∀ v, Fin (d v)) → ℂ, (∀ a, c a ≠ 0 → ((∏ v, q v ^ j v (a v) : ℕ) : ℝ) ≤ l) ∧
      ∀ x, F x = ∑ a, c a * ∏ v, e v (a v) (x v) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨jj, f, hf, hl, rfl⟩ := hF
    have hjL : ∀ v, jj v ≤ L := fun v => by
      have h1 : q v ^ jj v ≤ ∏ w, q w ^ jj w :=
        Finset.single_le_prod' (fun w _ => Nat.one_le_pow _ _ (by linarith [hq w])) (Finset.mem_univ v)
      have h2 : 2 ^ jj v ≤ q v ^ jj v := Nat.pow_le_pow_left (hq v) _
      have h3 : jj v < 2 ^ jj v := Nat.lt_two_pow_self
      have h4 : ((jj v : ℕ) : ℝ) < L := by
        calc ((jj v : ℕ) : ℝ) < ((2 ^ jj v : ℕ) : ℝ) := by exact_mod_cast h3
          _ ≤ ((∏ w, q w ^ jj w : ℕ) : ℝ) := by exact_mod_cast h2.trans h1
          _ ≤ l := hl
          _ ≤ L := hlL
      exact_mod_cast h4.le
    have hco : ∀ v, ∃ β : Fin (d v) → ℂ, (∀ a, β a ≠ 0 → j v a ≤ jj v) ∧ f v = ∑ a, β a • e v a := fun v =>
      span_coeffs (e v) (fun a => j v a ≤ jj v) (by rw [← hspan v (jj v) (hjL v)]; exact hf v)
    choose β hβ hfβ using hco
    refine ⟨fun a => ∏ v, β v (a v), fun a ha => ?_, fun x => ?_⟩
    · have hne : ∀ v, β v (a v) ≠ 0 := fun v h0 => ha (Finset.prod_eq_zero (Finset.mem_univ v) h0)
      refine le_trans ?_ hl
      exact_mod_cast Finset.prod_le_prod' fun v _ =>
        Nat.pow_le_pow_right (by linarith [hq v]) (hβ v (a v) (hne v))
    · show ∏ v, f v (x v) = _
      have : ∀ v, f v (x v) = ∑ a, β v a * e v a (x v) := fun v => by
        rw [hfβ v]; simp [Finset.sum_apply]
      simp only [this]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_mul_distrib]
  | zero => exact ⟨0, fun a h => absurd rfl h, fun x => by simp⟩
  | add F F' _ _ h1 h2 =>
    obtain ⟨c, hc, hFc⟩ := h1
    obtain ⟨c', hc', hFc'⟩ := h2
    refine ⟨c + c', fun a ha => ?_, fun x => ?_⟩
    · by_cases h : c a = 0
      · exact hc' a (by simpa [h] using ha)
      · exact hc a h
    · simp only [Pi.add_apply, hFc, hFc', add_mul, Finset.sum_add_distrib]
  | smul t F _ h =>
    obtain ⟨c, hc, hFc⟩ := h
    refine ⟨t • c, fun a ha => hc a (by intro h0; simp [h0] at ha), fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hFc, Finset.mul_sum, mul_assoc]
end ArtinGaloisProofs.FourthMomentBound

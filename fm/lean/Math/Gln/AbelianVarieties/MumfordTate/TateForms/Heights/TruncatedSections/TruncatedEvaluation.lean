import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.Terms

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

def truncatedSectionSeries {n m₀ r : ℕ} {ι : Type} [Fintype ι] {A : Type} [CommRing A] (c0 : Fin r → A) (ui : A)
    (gc : (Fin n ⊕ Fin m₀ ⊕ Fin r × ι) → A) (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ) :
    MvPolynomial (Fin n) A :=
  ∑ i, C (c0 i * ui) * aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial (Fin n) A)) X) (sectionPolynomial M Q i)

theorem coeff_truncated_eq_sum_factorial_div {n m₀ r : ℕ} {ι : Type} [Fintype ι] {A : Type} [CommRing A] (c0 : Fin r → A) (ui : A)
    (gc : (Fin n ⊕ Fin m₀ ⊕ Fin r × ι) → A) (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ)
    {β : Fin n →₀ ℕ} (hβ : β.degree < M) :
    (truncatedSectionSeries c0 ui gc M Q).coeff β = ∑ i, c0 i * ui * ∑ t, ((M.factorial / ∏ j, (β j).factorial : ℕ) : A) *
      aeval (fun j => gc (.inr (.inl j))) (Q β t) * gc (.inr (.inr (i, t))) := by
  unfold truncatedSectionSeries
  rw [coeff_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_aeval_sectionPolynomial gc M Q i hβ]

theorem aeval_aeval_sumElim_C_X {V I R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A] (gc : V → R') (ξ : I → A)
    (P : MvPolynomial (V ⊕ I) ℤ) :
    aeval ξ (aeval (Sum.elim (fun γ => (C (gc γ) : MvPolynomial I R')) X) P) =
      aeval (Sum.elim (fun γ => algebraMap R' A (gc γ)) ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => rcases v with v | v <;> simp [hp]

theorem aeval_intCast_polynomial_eq {V R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A] (f : V → A) (P : MvPolynomial V ℤ) :
    aeval f (zi R' P) = aeval f P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [zi]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp [zi] at hp ⊢; rw [hp]

theorem sectionPolynomial_truncated_eval {n m₀ r : ℕ} {ι : Type} [Fintype ι] {Ax' : Type} {d m : ℕ} (eax : Ax' ≃ Fin m)
    {R' : Type} [CommRing R'] (x : Fin n → R') (i₀ : Fin n) (c0 : Fin r → R') (ui : R')
    (gc : (Fin n ⊕ Fin m₀ ⊕ Fin r × ι) → R') (M : ℕ) (Q : (Fin n →₀ ℕ) → ι → MvPolynomial (Fin m₀) ℤ)
    (w : Fin m → MvPolynomial (Fin n) R') (Fp : Fin r → MvPolynomial (Unit ⊕ Fin n ⊕ Ax') ℤ)
    (Sp : Fin r → Fin d → MvPolynomial (Fin n ⊕ Ax') ℤ)
    (hpres : ∀ i (A : Type) [CommRing A] [Algebra R' A] (𝔪 : Ideal A) (ξ : Fin n → A) (o : Ax' → A),
      (∀ a, o a - aeval ξ (w (eax a)) ∈ 𝔪) →
      aeval (Sum.elim (fun _ => algebraMap R' A (x i₀)) (Sum.elim (fun j => algebraMap R' A (x j) + ξ j) o)) (Fp i) -
        algebraMap R' A ui * aeval (Sum.elim (fun γ => algebraMap R' A (gc γ)) ξ) (sectionPolynomial M Q i) ∈ 𝔪 ^ d)
    (hsplit : ∀ i (A : Type) [CommRing A] (𝔪 : Ideal A) (t : A) (xv : Fin n ⊕ Ax' → A), xv (.inl i₀) - t ∈ 𝔪 →
      aeval (Sum.elim (fun _ => t) xv) (Fp i) - ∑ j : Fin d, t ^ (j : ℕ) * aeval xv (Sp i j) ∈ 𝔪 ^ d) :
    Shows d x w {i₀} (∑ a : Fin d × Fin r, (c0 a.2 * x i₀ ^ (a.1 : ℕ)) • zi R' (rename (Sum.map id eax) (Sp a.2 a.1)))
      (truncatedSectionSeries c0 ui gc M Q) := by
  intro A _ _ 𝔪 ξ o hξ ho
  have hξ0 : ξ i₀ ∈ 𝔪 := hξ i₀ rfl
  have hP := fun i => hpres i A 𝔪 ξ (fun a => o (eax a)) (fun a => ho (eax a))
  have hS := fun i => hsplit i A 𝔪 (algebraMap R' A (x i₀))
    (Sum.elim (fun j => algebraMap R' A (x j) + ξ j) fun a => o (eax a)) (by simpa using hξ0)
  have ec : (fun v => Sum.elim (fun i => algebraMap R' A (x i) + ξ i) o (Sum.map id eax v)) =
      Sum.elim (fun j => algebraMap R' A (x j) + ξ j) fun a => o (eax a) := by
    funext v; rcases v with v | v <;> rfl
  have eL : aeval (Sum.elim (fun i => algebraMap R' A (x i) + ξ i) o)
      (∑ a : Fin d × Fin r, (c0 a.2 * x i₀ ^ (a.1 : ℕ)) • zi R' (rename (Sum.map id eax) (Sp a.2 a.1))) =
      ∑ i, algebraMap R' A (c0 i) * ∑ j : Fin d, algebraMap R' A (x i₀) ^ (j : ℕ) *
        aeval (Sum.elim (fun j => algebraMap R' A (x j) + ξ j) fun a => o (eax a)) (Sp i j) := by
    rw [map_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, aeval_intCast_polynomial_eq, aeval_rename, Function.comp_def, ec, Algebra.smul_def, map_mul, map_pow, mul_assoc]
  have eR : aeval ξ (truncatedSectionSeries c0 ui gc M Q) = ∑ i, algebraMap R' A (c0 i) *
      (algebraMap R' A ui * aeval (Sum.elim (fun γ => algebraMap R' A (gc γ)) ξ) (sectionPolynomial M Q i)) := by
    unfold truncatedSectionSeries
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_aeval_sumElim_C_X, map_mul, mul_assoc]
  rw [eL, eR, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  have := Ideal.sub_mem _ (hP i) (hS i)
  convert this using 1
  ring

theorem aeval_cen_eq_cen_algebraMap {Γ I R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A] {B : ℕ} (κ : ℕ) (g g' : Γ → R')
    (u : R') (ξ : I → A) (a : Ax Γ I B) :
    aeval ξ (cen κ (fun γ => (C (g γ) : MvPolynomial I R')) (fun γ => C (g' γ)) (C u) X a) =
      cen κ (fun γ => algebraMap R' A (g γ)) (fun γ => algebraMap R' A (g' γ)) (algebraMap R' A u) ξ a := by
  rcases a with ((⟨γ, b⟩ | _) | ⟨o, e⟩)
  · cases b <;> simp [cen]
  · simp [cen]
  · rcases o with _ | (γ | i) <;> simp [cen, map_ofNat]

def bivariateEval₂ {E : Type} [CommRing E] (P : Polynomial (MvPolynomial Unit ℤ)) (t x : E) : E :=
  P.eval₂ (aeval fun _ : Unit => t).toRingHom x

theorem map_bivariateEval {E A : Type} [CommRing E] [CommRing A] (f : E →+* A) (P : Polynomial (MvPolynomial Unit ℤ))
    (t x : E) : f (bivariateEval₂ P t x) = bivariateEval₂ P (f t) (f x) := ringHom_map_eval_aeval_unit f P t x

end MumfordTateTateForms.LU.S

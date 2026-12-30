import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CauchyPowerSeries

open Finset Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniversalPieriPolynomial
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

variable {N : ℕ}

theorem exists_universal_mvPolynomial_coeff (l : Fin N → ℕ) : ∃ P : MvPolynomial (Fin N) ℂ, ∀ (E : ℂ[X]) (s : (Fin N → ℕ) → ℂ), Gen E s →
    s l = s 0 * MvPolynomial.eval (fun j : Fin N => E.coeff (j.val + 1)) P := by
  induction hd : ∑ j, l j using Nat.strong_induction_on generalizing l with | _ d ih =>
  induction hc : (univ.filter fun j => l j = 0).card using Nat.strong_induction_on generalizing l with | _ c ih2 =>
  by_cases an : Antitone l
  swap; · exact ⟨0, fun E s h => by rw [h.zero l an]; simp⟩
  by_cases l0 : l = 0
  · exact ⟨1, fun E s h => by rw [l0]; simp⟩
  let J := univ.filter fun j => l j ≠ 0
  have e : (fun j => l j - 1) + id1 J = l := funext fun j => by
    simp only [Pi.add_apply, id1, J, mem_filter, mem_univ, true_and]; split_ifs <;> omega
  have sm : ∀ I : Finset (Fin N), ∑ j, ((fun j => l j - 1) + id1 I) j = ∑ j, (l j - 1) + I.card := fun I => by
    simp only [Pi.add_apply, sum_add_distrib, sum_id1]
  have s1 := sm J
  rw [e, hd] at s1
  have J0 : 0 < J.card := card_pos.2 ((Function.ne_iff.1 l0).imp fun j hj => by simpa [J] using hj)
  have JN : J.card ≤ N := by simpa using card_le_univ J
  obtain ⟨P0, hP0⟩ := ih _ (by omega : ∑ j, (l j - 1) < d) _ rfl
  have hI : ∀ I ∈ (powersetCard J.card univ).erase J, ∃ P : MvPolynomial (Fin N) ℂ, ∀ (E : ℂ[X]) (s : (Fin N → ℕ) → ℂ), Gen E s →
      s ((fun j => l j - 1) + id1 I) = s 0 * MvPolynomial.eval (fun j : Fin N => E.coeff (j.val + 1)) P := by
    intro I hI'
    obtain ⟨n, hI⟩ := mem_erase.1 hI'
    have cI : I.card = J.card := (mem_powersetCard.1 hI).2
    by_cases a2 : Antitone ((fun j => l j - 1) + id1 I)
    swap; · exact ⟨0, fun E s h => by rw [h.zero _ a2]; simp⟩
    obtain ⟨j, j1, j2⟩ := not_subset.1 fun x => n (eq_of_subset_of_card_le x cI.ge)
    have j3 : l j = 0 := by simpa [J] using j2
    refine ih2 _ (hc ▸ card_lt_card ⟨fun x hx => ?_, fun x => by simpa [j3, id1, j1] using @x j⟩) _ (by rw [sm, cI, s1]) rfl
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases le_total x j with b | b
    · have := a2 b
      rw [hx] at this
      simp [id1, j1] at this
    · have := an b
      omega
  choose! Q hQ using hI
  refine ⟨P0 * MvPolynomial.X ⟨J.card - 1, by omega⟩ - ∑ I ∈ (powersetCard J.card univ).erase J, Q I, fun E s h => ?_⟩
  have r := congrArg (coeff · J.card) (h.rule (fun j => l j - 1) fun a b hab => Nat.sub_le_sub_right (an hab) 1)
  simp only [coeff_generatingPoly, coeff_C_mul] at r
  rw [← add_sum_erase _ _ (show J ∈ powersetCard J.card univ by simp), e] at r
  rw [eq_sub_of_add_eq r, hP0 E s h, sum_congr rfl fun I hI => hQ I hI E s h]
  simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_X, Nat.sub_add_cancel J0, mul_sub, mul_sum, mul_assoc]

theorem shift {n : ℕ} {a : Multiset ℂ} {s : (Fin n → ℤ) → ℂ} (p : Pieri a s) (M : ℕ) (l : Fin n → ℤ) (an : Antitone l) :
    s (l + fun _ => (M : ℤ)) = a.prod ^ M * s l := by
  induction M with
  | zero => simp; exact congrArg s (add_zero l)
  | succ M ih =>
    have r := p.rule (l + fun _ => (M : ℤ)) (an.add antitone_const) n le_rfl
    rw [show powersetCard n (univ : Finset (Fin n)) = {univ} by simpa using powersetCard_self (univ : Finset (Fin n)),
      sum_singleton, show a.esymm n = a.prod by rw [← p.card, Multiset.esymm, Multiset.powersetCard_self]; simp, ih] at r
    rw [pow_succ', mul_assoc, ← r]
    exact congrArg s (funext fun j => by simp [add_assoc])

theorem main : PieriSolutionUniversalPolynomial := by
  intro n μ
  by_cases an : Antitone μ
  swap; · exact ⟨0, fun a s p => by rw [p.zero μ an]; simp⟩
  set M : ℕ := ∑ j, (μ j).natAbs with hM
  obtain ⟨P, hP⟩ := exists_universal_mvPolynomial_coeff fun j => (μ j + (M : ℤ)).toNat
  refine ⟨MvPolynomial.X (Fin.last n) ^ M * MvPolynomial.rename Fin.castSucc P, fun a s p => ?_⟩
  have h := hP _ _ (generated_pad_of_pieri le_rfl p)
  rw [pad_apply_zero, pd, if_pos fun j d => absurd j.2 d.not_gt] at h
  have e : (fun i : Fin n => (((μ (i.castLE le_rfl) + (M : ℤ)).toNat : ℕ) : ℤ)) = μ + fun _ => (M : ℤ) := funext fun j => by
    have := single_le_sum (f := fun j => (μ j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    show ((μ j + (M : ℤ)).toNat : ℤ) = μ j + (M : ℤ)
    exact Int.toNat_of_nonneg (by omega)
  rw [e, shift p M μ an] at h
  have hp := p.ne
  rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename, if_neg (by simp)]
  have e2 : ((fun j : Fin (n + 1) => if j.val < n then a.esymm (j.val + 1) else a.prod⁻¹) ∘ Fin.castSucc) =
      fun j : Fin n => (LinearFactorProduct₂ a).coeff (j.val + 1) := funext fun j => by simp [coeff_EE_eq_esymm]
  rw [e2]
  have : s μ = (a.prod⁻¹) ^ M * (a.prod ^ M * s μ) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, one_mul]
  rw [this, h]; ring

end GeneralLinearForms.Proofs₂.UniversalPieriPolynomial

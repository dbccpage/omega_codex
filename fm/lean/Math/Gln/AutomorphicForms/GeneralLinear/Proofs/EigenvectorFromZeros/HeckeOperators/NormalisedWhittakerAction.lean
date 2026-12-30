import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.WhittakerCosetSum

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeWhittakerAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

abbrev ModulusExponent₂ (l : Fin n → ℤ) : ℤ := ∑ i, ((n : ℤ) - 2 * i.val) * l i

theorem rho_one : twoRhoPairing (fun _ : Fin n => (1 : ℤ)) = 0 := by
  have := comb (Finset.univ : Finset (Fin n))
  simpa using this.symm

theorem rho_c (I : Finset (Fin n)) : twoRhoPairing (one Iᶜ) = -twoRhoPairing (one I) := by
  have h : one Iᶜ + one I = fun _ => 1 := by
    funext j
    by_cases h : j ∈ I <;> simp [one, h]
  have := twoRho_add₅ (one Iᶜ) (one I)
  rw [h, rho_one] at this
  linarith

theorem e_one (I : Finset (Fin n)) : ModulusExponent₂ (one I) = twoRhoPairing (one I) + I.card := by
  have : (I.card : ℤ) = ∑ j, one I j := by simp [one]
  rw [this, twoRhoPairing, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem e_sub (l : Fin n → ℤ) (I : Finset (Fin n)) : ModulusExponent₂ (fun j => l j - if j ∈ I then 1 else 0) = ModulusExponent₂ l - ModulusExponent₂ (one I) := by
  rw [ModulusExponent₂, ModulusExponent₂, ModulusExponent₂, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem expo {Q : ℂ} (hQ0 : Q ≠ 0) {i : ℕ} (hi : i ≤ n) (I : Finset (Fin n)) (hI : I.card = i) (l : Fin n → ℤ) :
    (Q ^ (i + i * (n - i)))⁻¹ * (Q ^ 2) ^ CosetExponent Iᶜ * Q ^ ModulusExponent₂ l = Q ^ ModulusExponent₂ (fun j => l j - if j ∈ I then 1 else 0) := by
  have c := comb Iᶜ
  rw [rho_c, Finset.card_compl, Fintype.card_fin, hI] at c
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add₀ hQ0, ← _root_.zpow_add₀ hQ0, e_sub, e_one, hI]
  congr 1
  push_cast [Nat.cast_sub hi] at c ⊢
  linarith

variable (ψ : AddChar (v.adicCompletion k) ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ)

theorem loc (hq : 0 < q v) (hcos : St_cos) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hψ1 : ∀ x ∈ v.adicCompletionIntegers k, ψ x = 1)
    (hW : ∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) (hK : ∀ x ∈ KO v n, ∀ g, W (g * x) = W g) (i : ℕ) (hi : i ≤ n)
    (l : Fin n → ℤ) (hl : Antitone l) :
    ((√(q v) ^ (i + i * (n - i)) : ℝ) : ℂ)⁻¹ *
      (∑ᶠ h ∈ MulAction.orbit (KO v n) (((blockScalarDiagonal i ϖ)⁻¹ : GL (Fin n) _) : _ ⧸ KO v n), W (T ϖ l * h.out)) * (√(q v) : ℂ) ^ ModulusExponent₂ l =
      ∑ I ∈ Finset.powersetCard i Finset.univ, W (T ϖ fun j => l j - if j ∈ I then 1 else 0) *
        (√(q v) : ℂ) ^ ModulusExponent₂ (fun j => l j - if j ∈ I then 1 else 0) := by
  have hQ0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hQ2 : ((√(q v) : ℝ) : ℂ) ^ 2 = ((q v : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  rw [hk2 ψ W hcos hϖ hψ1 hW hK i hi l hl, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← expo hQ0 hi I (Finset.mem_powersetCard.1 hI).2 l, hQ2, Complex.ofReal_pow]
  ring

end GeneralLinearForms.Proofs₂.HeckeWhittakerAction

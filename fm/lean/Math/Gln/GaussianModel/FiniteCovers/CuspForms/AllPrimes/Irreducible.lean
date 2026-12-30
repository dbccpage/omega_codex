import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.FiniteExtensionFactoring
import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Gln.GaussianModel.Foundations.ArtinReciprocity.Main
import Gln.GaussianModel.RankTwo.Automorphic.Main

namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField Matrix Module ComplexConjugate Automorphic Primes
open Filter (cofinite)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {f : Eigenform F} {ρ : Gal(L/F) →* GL (Fin 2) ℂ}

theorem exists_hecke (χ : Gal(L/F) →* ℂˣ) : ∃ ψ : Hecke F, ∀ᶠ v : Place F in cofinite,
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] g, IsFrob Q (pnorm v) g → ψ.χ v.asIdeal = χ g := by
  let K := IntermediateField.fixedField χ.ker
  let e := IsGalois.normalAutEquivQuotient χ.ker
  let θ : Gal(K/F) →* ℂ := (Units.coeHom ℂ).comp ((QuotientGroup.kerLift χ).comp e.symm)
  have := isCyclic_of_injective_ringHom θ (Units.val_injective.comp ((QuotientGroup.kerLift_injective χ).comp e.symm.injective))
  obtain ⟨ψ, -, -, h⟩ := GaussianFoundations.Artin.Reciprocity.exists_hecke F K θ
  refine ⟨ψ, (eventually_not_dvd ψ.ne_bot).mono fun v n Q _ _ g k => ?_⟩
  replace h := h (Q.under _) (e g) (.of_liesOver_isMaximal _ v.asIdeal)
  rw [GaussianFoundations.Artin.frob_iff, ← (Q.under (𝓞 K)).over_def v.asIdeal] at h
  simpa [θ] using h (isCoprime_place.2 n) (k.restrict K)

theorem irreducible (h : ∀ᶠ v in cofinite, Fits f ρ v) : Statement.IsIrreducible ρ := fun V stable => by
  by_contra! n
  obtain ⟨x, m, z⟩ := V.ne_bot_iff.1 n.1
  obtain rfl : ℂ ∙ x = V := Submodule.eq_of_le_of_finrank_le (by simpa) (by
    rw [finrank_span_singleton z]; exact Nat.le_of_lt_succ ((Submodule.finrank_lt n.2).trans_eq (by simp)))
  choose a e using fun g => Submodule.mem_span_singleton.1 (stable g x m)
  let b : Gal(L/F) →* ℂ := ⟨⟨a, smul_left_injective ℂ z (by simp only [e, map_one, Units.val_one, one_mulVec, one_smul])⟩, fun g h => smul_left_injective ℂ z <| by
    simp only [e (g * h), map_mul, Units.val_mul, ← mulVec_mulVec, ← e g, ← e h, mulVec_smul, smul_smul, mul_comm]⟩
  have unit (b : Gal(L/F) →* ℂ) (g) : ‖b g‖ = 1 := (b.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one
  obtain ⟨χ, size⟩ : ∃ χ : Gal(L/F) →* ℂˣ, ∀ g, ‖(ρ g).1.trace‖ = ‖1 + (χ g).1‖ := ⟨GeneralLinearGroup.det.comp ρ / b.toHomUnits ^ 2, fun g => by
    have root : (ρ g).1.charpoly.eval (b g) = 0 := by
      rw [eval_charpoly]; exact exists_mulVec_eq_zero_iff.1 ⟨x, z, by ext; simp [sub_mulVec, ← e, mulVec_diagonal, b, -mulVec_fin_two]⟩
    have ne : b g ≠ 0 := (b.toHomUnits g).ne_zero
    rw [← one_mul ‖1 + _‖, ← unit b g, ← norm_mul]
    congr 1; simp [charpoly_fin_two] at root ⊢; field_simp; linear_combination -root⟩
  obtain ⟨ψ, k⟩ := exists_hecke χ
  have r := (residue_hecke ψ 0).add (mean_one 0)
  have := (residue_congr ((mean_eigenvalue f 0).add ((r.add (Residue.star (t := 0) (by rw [neg_zero]; exact r))).mul (-1))) (g' := 0)
    (degOne_le ((h.and k).mono fun v ⟨h, k⟩ => ?_)) rfl).nonneg (by simp)
  · simp only [↓reduceIte] at this; split_ifs at this <;> norm_num at this
  obtain ⟨Q, _, _⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  obtain ⟨g, frob⟩ := exists_frob Q v.asIdeal
  have u : (χ g).1 * conj (χ g).1 = 1 := by simp [Complex.mul_conj', show ‖(χ g).1‖ = 1 from unit ((Units.coeHom ℂ).comp χ) g]
  simp only [← ((h Q g).2 frob).1, k Q g frob, size, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one, Pi.zero_apply]
  linear_combination u

end FiniteCoverTheory.Forms.AllPrimesCuspForms

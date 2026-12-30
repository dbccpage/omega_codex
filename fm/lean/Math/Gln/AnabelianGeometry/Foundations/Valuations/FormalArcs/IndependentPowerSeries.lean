import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.UncountableIndependence

variable (F : Type) [Field F] [Finite F]

omit [Finite F] in
theorem uncountable_zero : ¬ ({a : PowerSeries F | PowerSeries.constantCoeff a = 0}).Countable := by
  intro hc
  let φ : (ℕ → Bool) → PowerSeries F := fun f =>
    PowerSeries.mk fun i => if i = 0 then 0 else if f (i - 1) then 1 else 0
  have hφ : Function.Injective φ := by
    intro f g h
    funext j
    have := congrArg (PowerSeries.coeff (j + 1)) h
    simp only [φ, PowerSeries.coeff_mk, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    cases hf : f j <;> cases hg : g j <;> simp_all
  have hr : Set.range φ ⊆ {a : PowerSeries F | PowerSeries.constantCoeff a = 0} := by
    rintro _ ⟨f, rfl⟩
    show PowerSeries.constantCoeff (φ f) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [φ]
  have h1 := hc.mono hr
  have : Countable (Set.range φ) := h1.to_subtype
  have h3 : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := Set.rangeFactorization φ)
      (fun a b h => hφ (congrArg Subtype.val h))
  have h4 := Cardinal.mk_le_aleph0 (α := ℕ → Bool)
  rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat] at h4
  exact absurd h4 (not_le.2 (Cardinal.cantor _))

theorem exists_indep : ∀ n : ℕ, ∃ s : Fin n → PowerSeries F,
    (∀ i, PowerSeries.constantCoeff (s i) = 0) ∧ AlgebraicIndependent F s
  | 0 => ⟨Fin.elim0, fun i => i.elim0, algebraicIndependent_empty_type⟩
  | n + 1 => by
    obtain ⟨s, hs0, hs⟩ := exists_indep n
    let R := Algebra.adjoin F (Set.range s)
    have hc : Countable (MvPolynomial (Fin n) F) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have hR : (R : Set (PowerSeries F)) = Set.range (MvPolynomial.aeval (R := F) s) := by
      simp only [R, Algebra.adjoin_range_eq_range_aeval]; rfl
    have hRc : Countable R := by
      have := Set.countable_range (MvPolynomial.aeval (R := F) s)
      rw [← hR] at this
      exact this.to_subtype
    have hT : {a : PowerSeries F | IsAlgebraic R a}.Countable := Algebraic.countable R (PowerSeries F)
    obtain ⟨a, ha0, ha⟩ : ∃ a : PowerSeries F, PowerSeries.constantCoeff a = 0 ∧
        ¬ IsAlgebraic R a := by
      by_contra h
      push Not at h
      exact uncountable_zero F (hT.mono fun a ha => h a ha)
    refine ⟨Fin.cons a s, fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using ha0
      | succ i => simpa using hs0 i
    · have : AlgebraicIndependent F (fun o : Option (Fin n) => o.elim a s) :=
        (AlgebraicIndependent.option_iff (R := F) (x := s) (a := a)).2 ⟨hs, ha⟩
      refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 this
      funext i
      cases i using Fin.cases <;> simp

end PadicSections.G.FunctionFieldLanglands.UncountableIndependence

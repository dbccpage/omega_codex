import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.AnnihilatorBasis

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e d0 h0 : ℕ}

def formThroughSection (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)) (j : Fin (d0 + 1)) : padicRationalSpace p h0 →+ ℂ_[p] :=
  (c (ι j)).comp s.toAddMonoidHom

def formCombination (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (μ : Fin (d + 1) ⊕ Fin e → ℂ_[p]) : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
  ∑ t, μ t • combinedFormFamily c up t

def combinationThroughSection (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)) (μ : Fin (d + 1) ⊕ Fin e → ℂ_[p]) :
    padicRationalSpace p h0 →+ ℂ_[p] :=
  (formCombination c up μ).comp s.toAddMonoidHom

variable {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem formCombination_coe (μ : Fin (d + 1) ⊕ Fin e → ℂ_[p]) :
    ⇑(formCombination c up μ) = ∑ t, μ t • ⇑(combinedFormFamily c up t) := by
  funext a
  simp [formCombination, Finset.sum_apply]

theorem formCombination_cont (hc : ∀ t, Continuous (combinedFormFamily c up t)) (μ : Fin (d + 1) ⊕ Fin e → ℂ_[p]) :
    Continuous (formCombination c up μ) := by
  rw [formCombination_coe]
  have : (∑ t, μ t • ⇑(combinedFormFamily c up t)) = fun a => ∑ t, μ t * combinedFormFamily c up t a := by
    funext a; simp [Finset.sum_apply]
  rw [this]
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (hc t)

theorem apply_section_quotient_eq {A : Submodule ℚ_[p] (padicRationalSpace p (d + 1 + e))}
    (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p h0) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hs : ∀ b, q (s b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ A) (g : padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
    (hg : ∀ a ∈ A, g a = 0) (a : padicRationalSpace p (d + 1 + e)) : g (s (q a)) = g a := by
  have hA : a - s (q a) ∈ A := (hker _).1 (by rw [map_sub, hs, sub_self])
  have := hg _ hA
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

theorem formThroughSection_q (hc : ∀ j, Continuous (c j)) (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p h0) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hs : ∀ b, q (s b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ commonKernelOfForms c hc ι) (j : Fin (d0 + 1))
    (a : padicRationalSpace p (d + 1 + e)) : c (ι j) a = formThroughSection c ι s j (q a) :=
  (apply_section_quotient_eq q s hs hker (c (ι j)) (fun _ ha => ha j) a).symm

theorem combinationThroughSection_q {A : Submodule ℚ_[p] (padicRationalSpace p (d + 1 + e))}
    (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p h0) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hs : ∀ b, q (s b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ A) (μ : Fin (d + 1) ⊕ Fin e → ℂ_[p])
    (hμ : ∀ a ∈ A, formCombination c up μ a = 0) (a : padicRationalSpace p (d + 1 + e)) :
    combinationThroughSection c up s μ (q a) = formCombination c up μ a :=
  apply_section_quotient_eq q s hs hker _ hμ a

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂

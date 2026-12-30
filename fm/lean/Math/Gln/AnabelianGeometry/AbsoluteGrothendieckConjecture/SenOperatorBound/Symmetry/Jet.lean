import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.CubicFunction

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem magnus_one_eq_zero {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) :
    (∀ a, μ 1 [a] = 0) ∧ (∀ a c, μ 1 [a, c] = 0) ∧ ∀ a c d, μ 1 [a, c, d] = 0 := by
  have h1 : ∀ a, μ 1 [a] = 0 := fun a => by
    have := magnus_mul_length_one p hμ 1 1 a; rw [one_mul] at this
    linear_combination -this
  have h2 : ∀ a c, μ 1 [a, c] = 0 := fun a c => by
    have := magnus_mul_length_two p hμ 1 1 a c; simp only [one_mul, h1, zero_mul, add_zero] at this
    linear_combination -this
  refine ⟨h1, h2, fun a c d => ?_⟩
  have := magnus_mul_length_three p hμ 1 1 a c d
  simp only [one_mul, h1, h2, zero_mul, add_zero] at this
  linear_combination -this

theorem magnusCubicFunction_isJetFunctional_and_kills {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {R : ℕ} {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]}
    (hμ : IsMagnusSeries₂ p b μ)
    (hd : Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F))
    (φ φ' ψ : Fin R → ℂ_[p])
    (h1 : (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ (⊤ : Subgroup F) 0))
    (h2 : (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ' v) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ (⊤ : Subgroup F) 0)) :
    IsJetFunctional p ⊤ 3 (magnusCubicFunction p μ φ φ' ψ) ∧ KillsWeightOneIdeal p ρ ⊤ (magnusCubicFunction p μ φ φ' ψ) := by
  have hc : ∀ w, Continuous fun x : F => padicIntToComplexPadic p (μ x w) := fun w =>
    (rankOneBaseCp p).ι_cont.comp (hμ.1 w)
  have hG : ∀ z y, magnusCubicFunction p μ φ φ' ψ (z * y) - magnusCubicFunction p μ φ φ' ψ z =
      magnusCubicFunction p μ φ φ' ψ y + magnusBilinearForm p μ φ' ψ y * magnusLinearForm p μ φ z + magnusBilinearForm p μ φ ψ y * magnusLinearForm p μ φ' z +
        magnusLinearForm p μ ψ y * (magnusLinearForm p μ φ z * magnusLinearForm p μ φ' z) := by
    intro z y; rw [f_formula p hμ hd]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => continuous_const.mul (((hc _).add (hc _)).add ?_)
    by_cases h : a = c
    · simp only [h, if_true]; exact hc _
    · simp only [h, if_false]; exact continuous_const
  · obtain ⟨m1, m2, m3⟩ := magnus_one_eq_zero p hμ
    simp [magnusCubicFunction, m2, m3]
  · intro u _ v _ w _ y
    rw [hG, hG]
    simp only [magnusLinearForm_mul p hμ]
    ring
  · intro l _ hl y
    have e : (fun z => magnusCubicFunction p μ φ φ' ψ (z * y) - magnusCubicFunction p μ φ φ' ψ z) = fun z =>
        magnusCubicFunction p μ φ φ' ψ y + magnusBilinearForm p μ φ' ψ y * magnusLinearForm p μ φ z + magnusBilinearForm p μ φ ψ y * magnusLinearForm p μ φ' z +
          magnusLinearForm p μ ψ y * (magnusLinearForm p μ φ z * magnusLinearForm p μ φ' z) := by
      funext z; exact hG z y
    rw [e]
    exact dif_quadratic_hom_eq_zero_of_length_three _ _ (magnusLinearForm_mul p hμ φ) (magnusLinearForm_mul p hμ φ') _ _ _ _ l hl
  · intro y
    set S := Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ (⊤ : Subgroup F) 0)
    have k1 : (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) ∈ S := Algebra.span_le_adjoin _ _ h1
    have k2 : (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ' v) ∈ S := Algebra.span_le_adjoin _ _ h2
    have e : (fun v : (⊤ : Subgroup F) => magnusCubicFunction p μ φ φ' ψ (v * y) - magnusCubicFunction p μ φ φ' ψ v) =
        algebraMap ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p]) (magnusCubicFunction p μ φ φ' ψ y) +
          magnusBilinearForm p μ φ' ψ y • (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) +
          magnusBilinearForm p μ φ ψ y • (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ' v) +
          magnusLinearForm p μ ψ y • ((fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ v) *
            (fun v : (⊤ : Subgroup F) => magnusLinearForm p μ φ' v)) := by
      funext v
      rw [hG]
      simp
    rw [e]
    exact S.add_mem (S.add_mem (S.add_mem (S.algebraMap_mem _) (S.smul_mem k1 _))
      (S.smul_mem k2 _)) (S.smul_mem (S.mul_mem k1 k2) _)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors

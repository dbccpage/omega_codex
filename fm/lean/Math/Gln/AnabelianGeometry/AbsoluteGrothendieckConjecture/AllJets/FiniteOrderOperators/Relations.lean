import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.OperatorOnDifferences

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

variable {k n a b : ℕ} {g : ℕ} {α β : Fin g → V} {γ : Fin g × Bool → V} {O : Module.End ℂ_[p] (F → ℂ_[p])}
  {Λ : Fin g × Bool → Fin g × Bool → (Fin g × Bool → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

variable (ρ γ O Λ b) in
def IsCommutatorValueFamily : Prop := ∀ (i j : Fin g × Bool) (k n : ℕ), ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b),
  Λ i j (differencesAlongGenerators γ f) = O f (cm (γ i : F) (γ j)) ∧
    ∀ w : V, Λ i j (fun r => leftTranslate w (differencesAlongGenerators γ f r)) = O f (w * cm (γ i : F) (γ j) * (w : F)⁻¹)

variable (γ Λ) in
def curlFunctional (r s i j : Fin g × Bool) : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := Λ i j ∘ₗ LinearMap.pi fun t => curlComponent γ r s t

theorem curlFunctional_apply (r s i j : Fin g × Bool) (ψ : V → ℂ_[p]) :
    curlFunctional γ Λ r s i j ψ = Λ i j fun t => curlComponent γ r s t ψ := rfl

theorem curlComponent_apply (r s t : Fin g × Bool) (ψ : V → ℂ_[p]) :
    curlComponent γ r s t ψ = (if t = r then relatorCoordinate γ s ψ else 0) - if t = s then relatorCoordinate γ r ψ else 0 := by
  unfold curlComponent
  split_ifs <;> rfl

theorem exists_curlComponent_eq_differences (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r)
    {ψ : V → ℂ_[p]} (h : ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b)) (r s : Fin g × Bool) :
    ∃ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b), (fun t => curlComponent γ r s t ψ) = differencesAlongGenerators γ f ∧
      ∀ C : ℝ, 0 ≤ C → (∀ w, ‖ψ w‖ ≤ C) → ∀ y : F, ‖f y‖ ≤ C := by
  obtain ⟨f, h1, h2, h3⟩ := exists_differencesAlongGenerators_eq hC hV hG hγ _ (fun t => operatorM_mem_piecewisePolynomial γ r s t h) (sum_operatorR_operatorM_eq_zero γ r s h)
  refine ⟨f, h1, h2.symm, fun C hC0 hb => h3 C hC0 fun t w => ?_⟩
  have hs : ∀ x y : ℂ_[p], ‖x‖ ≤ C → ‖y‖ ≤ C → ‖x - y‖ ≤ C := fun x y hx hy => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have hR : ∀ s, ‖relatorCoordinate γ s ψ w‖ ≤ C := fun s => by
    unfold relatorCoordinate
    split_ifs
    · exact hs _ _ (hb _) (hb _)
    · exact (norm_neg _).trans_le (hs _ _ (hb _) (hb _))
  unfold curlComponent
  refine hs _ _ ?_ ?_ <;> split_ifs <;> first | exact hR _ | simpa using hC0

theorem curlFunctional_hasOrder (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r)
    (hO : IsFiniteOrderOperator p ρ V a b O) (hΛ : IsCommutatorValueFamily ρ b γ O Λ) : FunctionalFamilyHasOrder ρ (curlFunctional γ Λ) a b := fun n => by
  obtain ⟨C, h⟩ := hO.bd n
  refine ⟨C, fun k ψ hψ B hB hb r s i j => ?_⟩
  obtain ⟨f, h1, h2, h3⟩ := exists_curlComponent_eq_differences hC hV hG hγ hψ r s
  rw [curlFunctional_apply, h2, (hΛ i j k n f h1).1]
  exact h k f h1 B (h3 B hB hb) _ (commutator_mem_abelianisationKernel p (γ i).2 (γ j).2)

theorem vn_functional_of_van (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r)
    (hΛ : IsCommutatorValueFamily ρ b γ O Λ) (hv : Van p ρ V n b O) : FunctionalFamilyVanishesToOrder ρ (curlFunctional γ Λ) n b := fun k ψ hψ r s i j => by
  obtain ⟨f, h1, h2, -⟩ := exists_curlComponent_eq_differences hC hV hG hγ hψ r s
  rw [curlFunctional_apply, h2, (hΛ i j k n f h1).1]
  exact hv k f h1 _ (commutator_mem_abelianisationKernel p (γ i).2 (γ j).2)

theorem curlFunctional_relations (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r)
    (hO : IsFiniteOrderOperator p ρ V a b O) (hΛ : IsCommutatorValueFamily ρ b γ O Λ) : CommutatorFunctionalRelations γ (allPiecewisePolynomials ρ V b) (curlFunctional γ Λ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ψ _ r s i j
    rw [curlFunctional_apply, curlFunctional_apply, ← map_neg]
    congr 1
    funext t
    simp only [curlComponent, Pi.neg_apply, LinearMap.sub_apply, neg_sub]
  · rintro ψ ⟨k, n, hψ⟩ r s i j
    obtain ⟨f, h1, h2, -⟩ := exists_curlComponent_eq_differences hC hV hG hγ hψ r s
    rw [curlFunctional_apply, curlFunctional_apply, h2, (hΛ i j k n f h1).1, (hΛ j i k n f h1).1]
    simpa using finiteOrderOperator_commutator_swap hO h1 (γ i).2 (γ j).2 V.one_mem
  · rintro ψ ⟨k, n, hψ⟩ r s t i j
    simp only [curlFunctional_apply, ← map_add]
    rw [← map_zero (Λ i j)]
    congr 1
    funext u
    simp only [curlComponent_apply, Pi.add_apply, Pi.zero_apply]
    rw [operatorR_comm_piecewisePolynomial γ s t hψ, operatorR_comm_piecewisePolynomial γ r t hψ, operatorR_comm_piecewisePolynomial γ s r hψ]
    abel
  · rintro ψ ⟨k, n, hψ⟩ r s i j l
    obtain ⟨f, h1, h2, -⟩ := exists_curlComponent_eq_differences hC hV hG hγ hψ r s
    have h3 : ∀ i j l, curlFunctional γ Λ r s i j (generatorDifference γ l ψ) =
        O f (γ l * cm (γ i : F) (γ j) * (γ l : F)⁻¹) - O f (cm (γ i : F) (γ j)) := fun i j l => by
      rw [← (hΛ i j k n f h1).1, ← (hΛ i j k n f h1).2, ← h2, generatorDifference, LinearMap.sub_apply, map_sub, ← leftTranslate_eq_rightTranslationEnd hψ]
      simp only [curlFunctional_apply, curlComponent_leftTranslate]
      rfl
    rw [h3, h3, h3]
    exact finiteOrderOperator_commutator_jacobi hO h1 (γ i).2 (γ j).2 (γ l).2
  · rintro ψ ⟨k, n, hψ⟩ s i j
    have hχ := operatorR_mem_piecewisePolynomial γ s hψ
    obtain ⟨f, h1, h2, -⟩ := exists_differencesAlongGenerators_eq hC hV hG hγ _ (fun t => operatorD_mem_piecewisePolynomial γ t hχ) (sum_relatorCoordinate_generatorDifference γ hχ)
    have h3 : ∑ r, (fun t => curlComponent γ r s t (generatorDifference γ r ψ)) = differencesAlongGenerators γ f := by
      rw [h2]
      funext t
      simp only [curlComponent_apply, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        operatorR_operatorD_comm_piecewisePolynomial γ s t hψ]
      split_ifs
      · rw [sum_relatorCoordinate_generatorDifference γ hψ, sub_zero]
      · simp
    simp only [curlFunctional_apply, ← map_sum]
    rw [h3, (hΛ i j k n f h1).1]
    refine hO.loc n k f h1 (fun z hz => ?_) _ (commutator_mem_abelianisationKernel p (γ i).2 (γ j).2)
    have h4 := eq_zero_of_invariant_generators hV hG hγ (fun v => f v - (relatorCoordinate γ s ψ v - relatorCoordinate γ s ψ 1))
      ((h1.1.comp continuous_subtype_val).sub ((continuous_of_mem_piecewisePolynomials (isOpen_level_subgroup hC hV.2.1 k) hχ).sub continuous_const))
      (by simp [h1.2.1]) (fun w m hm => by
        rw [piecewisePolynomials_eq_of_hom_eq hχ (u := w * m) (v := w) fun φ hφ => by rw [hφ.1.2, hφ.2 _ hm, add_zero]]
        exact congrArg (· - _) (h1.2.2.1 w m hm))
      (fun w r => by
        have : f (w * γ r) - f w = relatorCoordinate γ s ψ (w * γ r) - relatorCoordinate γ s ψ w := congrFun (congrFun h2 r) w
        show f (w * γ r) - _ = _
        linear_combination this) ⟨z, hz.1⟩
    rwa [piecewisePolynomials_eq_of_hom_eq hχ (u := ⟨z, hz.1⟩) (v := 1) fun φ hφ => by rw [hz.2 φ hφ, padicHom_map_one₂ p hφ], sub_self,
      sub_zero] at h4

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights

open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem exists_character_of_generator_values {F : Type} [Group F] [TopologicalSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) (n : ℕ) (α β : Fin g → ℂ_[p]) (hα : ∀ i, α i ^ (p ^ n) = 1)
    (hβ : ∀ i, β i ^ (p ^ n) = 1) :
    ∃ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsLocallyConstant ψ ∧ (∀ v, ψ v ^ (p ^ n) = 1) ∧
      (∀ i, (ψ (a i) : ℂ_[p]) = α i) ∧ ∀ i, (ψ (b i) : ℂ_[p]) = β i := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hP : IsPGroup p (rootsOfUnity (p ^ n) ℂ_[p]) := fun x =>
    ⟨n, Subtype.ext ((mem_rootsOfUnity _ _).1 x.2)⟩
  have hrel : (List.ofFn fun i => rootsOfUnity.mkOfPowEq (α i) (hα i) *
      rootsOfUnity.mkOfPowEq (β i) (hβ i) * (rootsOfUnity.mkOfPowEq (α i) (hα i))⁻¹ *
      (rootsOfUnity.mkOfPowEq (β i) (hβ i))⁻¹).prod = 1 := by
    have h1 : ∀ x y : rootsOfUnity (p ^ n) ℂ_[p], x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by
      rw [mul_comm x y]; simp
    simp only [h1, List.ofFn_const, List.prod_replicate, one_pow]
  obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (rootsOfUnity (p ^ n) ℂ_[p]) hP _ _ hrel
  refine ⟨(rootsOfUnity (p ^ n) ℂ_[p]).subtype.comp t,
    show IsLocallyConstant (⇑(rootsOfUnity (p ^ n) ℂ_[p]).subtype ∘ ⇑t) from htl.comp _,
    fun v => ?_, fun i => ?_,
    fun i => ?_⟩
  · exact (mem_rootsOfUnity _ _).1 (t v).2
  · simp only [MonoidHom.comp_apply, hta i, Subgroup.coe_subtype, rootsOfUnity.coe_mkOfPowEq]
  · simp only [MonoidHom.comp_apply, htb i, Subgroup.coe_subtype, rootsOfUnity.coe_mkOfPowEq]

theorem free_of_eq {Ph : Type} [Group Ph] [TopologicalSpace Ph] (W W1 : Subgroup Ph)
    (h : W = W1) (d : ℕ) (a : Fin d → W) (hF : FreeSys p W d a) :
    IsFreeProPBasis p W1 d (fun j => ⟨(a j : Ph), h ▸ (a j).2⟩) := by
  subst h
  exact hF

theorem natDegree_weightPolynomial_le (S : Finset ℤ) : (AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS S).natDegree ≤ S.card + 1 := by
  unfold AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS
  refine natDegree_mul_le.trans ?_
  have h1 : (X - 1 : ℤ[X]).natDegree ≤ 1 := by
    rw [← C_1]
    exact (natDegree_X_sub_C 1).le
  have h2 : (∏ w ∈ S.erase 0, (X - C w) : ℤ[X]).natDegree ≤ S.card := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  omega

theorem weightPolynomial_eval_zero_ne_zero (S : Finset ℤ) : (AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS S).eval 0 ≠ 0 := by
  rw [AbsoluteGrothendieck.SenWeightsSurfaceGroups.fS, eval_mul, eval_prod]
  refine mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun w hw => ?_)
  simpa using (Finset.mem_erase.1 hw).1

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic

namespace AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorOnFunctions Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_split_matrix_ker_eq_of_saturated {R I : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype I] [DecidableEq I]
    (M : Submodule R (I → R)) (hM : ∀ (n : R) (x : I → R), n • x ∈ M → n = 0 ∨ x ∈ M) :
    ∃ (m : ℕ) (q : Matrix (Fin m) I R) (s : Matrix I (Fin m) R), q * s = 1 ∧ ∀ x, q *ᵥ x = 0 ↔ x ∈ M := by
  have : Module.IsTorsionFree R ((I → R) ⧸ M) := Module.IsTorsionFree.of_smul_eq_zero fun r y hy => by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hM r x hy
  obtain ⟨n, b⟩ : Σ n, Module.Basis (Fin n) R ((I → R) ⧸ M) := Module.basisOfFiniteTypeTorsionFree'
  let Q : (I → R) →ₗ[R] (Fin n → R) := b.equivFun.toLinearMap ∘ₗ M.mkQ
  have hQ : Function.Surjective Q := b.equivFun.surjective.comp M.mkQ_surjective
  obtain ⟨S, hS⟩ := Module.projective_lifting_property Q LinearMap.id hQ
  refine ⟨n, LinearMap.toMatrix' Q, LinearMap.toMatrix' S, ?_, fun x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec]
    show b.equivFun (M.mkQ x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

def padicIntDotProduct {I : Type} [Fintype I] (e : I → ℂ_[p]) (x : I → ℤ_[p]) : ℂ_[p] := ∑ i, e i * padicIntToComplexPadic p (x i)

theorem integralCombination_mulVec {I J : Type} [Fintype I] [Fintype J] (e : I → ℂ_[p]) (A : Matrix I J ℤ_[p]) (x : J → ℤ_[p]) :
    padicIntDotProduct e (A *ᵥ x) = padicIntDotProduct (fun j => ∑ i, e i * padicIntToComplexPadic p (A i j)) x := by
  simp only [padicIntDotProduct, mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem integralCombination_sub {I : Type} [Fintype I] (e : I → ℂ_[p]) (x x' : I → ℤ_[p]) :
    padicIntDotProduct e (x - x') = padicIntDotProduct e x - padicIntDotProduct e x' := by
  simp only [padicIntDotProduct, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem integralCombination_smul {I : Type} [Fintype I] (e : I → ℂ_[p]) (n : ℤ_[p]) (x : I → ℤ_[p]) :
    padicIntDotProduct e (n • x) = padicIntToComplexPadic p n * padicIntDotProduct e x := by
  simp only [padicIntDotProduct, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem finiteFunction_of_comp_surjective {X X' : Type} (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → X' → X') (π : X' → X)
    (hπ : Function.Surjective π) (he : ∀ σ y, π (a' σ y) = a σ (π y)) {f : X → ℂ_[p]}
    (hf : (fun y => f (π y)) ∈ Fn p a') : f ∈ Fn p a := by
  obtain ⟨I, _, _, H, ν, B, d, ⟨hHo, ⟨hB1, hB2⟩, hν⟩, hd⟩ := hf
  have hνB : ∀ σ ∈ H, ∀ y, ν (a' σ y) = B σ *ᵥ ν y := fun σ hσ y => funext fun i => hν σ hσ y i
  let E : Set (I → ℂ_[p]) := {e | ∀ y y', π y = π y' → padicIntDotProduct e (ν y) = padicIntDotProduct e (ν y')}
  let M : Submodule ℤ_[p] (I → ℤ_[p]) :=
    { carrier := {x | ∀ e ∈ E, padicIntDotProduct e x = 0}
      add_mem' := fun {x x'} hx hx' e he => by
        have h1 := integralCombination_sub e (x + x') x'
        rw [add_sub_cancel_right, hx e he, hx' e he, sub_zero] at h1
        exact h1.symm
      zero_mem' := fun e _ => by simp [padicIntDotProduct]
      smul_mem' := fun n x hx e he => by rw [integralCombination_smul, hx e he, mul_zero] }
  obtain ⟨m, q, s, hqs, hq⟩ := exists_split_matrix_ker_eq_of_saturated M fun n x hx => by
    by_cases hn : n = 0
    · exact Or.inl hn
    refine Or.inr fun e he => (mul_eq_zero.1 ((integralCombination_smul e n x).symm.trans (hx e he))).resolve_left fun h0 => hn ?_
    exact SenOperatorExistence.padicIntToComplexPadic_injective₂ p (h0.trans (map_zero _).symm)
  have hsq : ∀ x, x - s *ᵥ (q *ᵥ x) ∈ M := fun x => (hq _).1 (by
    rw [mulVec_sub, mulVec_mulVec, hqs, one_mulVec, sub_self])
  have hBM : ∀ σ ∈ H, ∀ x ∈ M, B σ *ᵥ x ∈ M := fun σ hσ x hx e heE => by
    rw [integralCombination_mulVec]
    refine hx _ fun y y' hy => ?_
    rw [← integralCombination_mulVec, ← integralCombination_mulVec, ← hνB σ hσ, ← hνB σ hσ]
    exact heE _ _ (by rw [he, he, hy])
  have hkey : ∀ σ ∈ H, ∀ x, q *ᵥ (B σ *ᵥ x) = (q * B σ * s) *ᵥ (q *ᵥ x) := fun σ hσ x => by
    have h1 := (hq _).2 (hBM σ hσ _ (hsq x))
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h1
    rw [h1, ← mulVec_mulVec, ← mulVec_mulVec]
  have hpr : ∀ y y', π y = π y' → q *ᵥ ν y = q *ᵥ ν y' := fun y y' hy => by
    rw [← sub_eq_zero, ← mulVec_sub, hq]
    intro e heE
    rw [integralCombination_sub, heE y y' hy, sub_self]
  let t : X → X' := Function.surjInv hπ
  have ht : ∀ z, π (t z) = z := Function.surjInv_eq hπ
  refine ⟨Fin m, inferInstance, inferInstance, H, fun z => q *ᵥ ν (t z), fun σ => q * B σ * s,
    fun j => ∑ i, d i * padicIntToComplexPadic p (s i j), ⟨hHo, ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩, fun σ hσ z l => ?_⟩, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    have h1 := hkey σ hσ (B τ *ᵥ (s *ᵥ Pi.single i 1))
    simp only [mulVec_mulVec] at h1
    simp only [hB1 σ hσ τ hτ, Matrix.mul_assoc] at h1 ⊢
    exact h1
  · filter_upwards [hB2 k] with σ hσ hH i j
    have e1 : (q * B σ * s) i j - (1 : Matrix (Fin m) (Fin m) ℤ_[p]) i j = (q * (B σ - 1) * s : Matrix (Fin m) (Fin m) ℤ_[p]) i j := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hqs, Matrix.sub_apply]
    show _ ∣ (q * B σ * s) i j - _
    rw [e1, Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun l' _ => Dvd.dvd.mul_left (hσ hH l' l) _
  · have h1 : q *ᵥ ν (t (a σ z)) = (q * B σ * s) *ᵥ (q *ᵥ ν (t z)) := by
      rw [← hkey σ hσ, ← hνB σ hσ]
      exact hpr _ _ (by rw [he, ht, ht])
    exact congrFun h1 l
  · have hdE : d ∈ E := fun y y' hy => by
      have h1 := congrFun hd y
      have h2 := congrFun hd y'
      simp only [hy] at h1
      exact h1.symm.trans h2
    funext z
    have h1 := hsq (ν (t z)) d hdE
    rw [integralCombination_sub, sub_eq_zero, integralCombination_mulVec] at h1
    have h2 := congrFun hd (t z)
    simp only [ht] at h2
    exact h2.trans h1
end
end AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe

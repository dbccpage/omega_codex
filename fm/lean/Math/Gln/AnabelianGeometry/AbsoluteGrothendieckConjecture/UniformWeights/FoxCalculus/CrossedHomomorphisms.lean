import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import Mathlib.RingTheory.Finiteness.Cardinality

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Type} [Group Γ] {g : ℕ}

def surfaceGeneratorList (A B : Fin g → Γ) (i : Fin (g + g)) : Γ := Sum.elim A B (finSumFinEquiv.symm i)

def relatorFoxDeriv (A B : Fin g → Γ) (i : Fin (g + g)) : MonoidAlgebra (ZMod p) Γ :=
  Sum.elim (relatorFoxDerivFst p A B) (relatorFoxDerivSnd p A B) (finSumFinEquiv.symm i)

theorem sum_fin_add_self_eq_sum_inl_add_inr {X : Type} [AddCommMonoid X] (f : Fin (g + g) → X) :
    ∑ i, f i = ∑ j, (f (finSumFinEquiv (.inl j)) + f (finSumFinEquiv (.inr j))) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Finset.sum_add_distrib]

theorem sum_foxRho_eq_sum_add {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (r : Representation (ZMod p) Γ M) (A B : Fin g → Γ) (m : Fin (g + g) → M) :
    ∑ i, r.asAlgebraHom (relatorFoxDeriv p A B i) (m i) =
      ∑ j, (r.asAlgebraHom (relatorFoxDerivFst p A B j) (m (finSumFinEquiv (.inl j))) +
        r.asAlgebraHom (relatorFoxDerivSnd p A B j) (m (finSumFinEquiv (.inr j)))) := by
  rw [sum_fin_add_self_eq_sum_inl_add_inr]
  simp only [relatorFoxDeriv, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem surfaceGenerator_inl (A B : Fin g → Γ) (j : Fin g) : surfaceGeneratorList A B (finSumFinEquiv (.inl j)) = A j := by
  simp only [surfaceGeneratorList, Equiv.symm_apply_apply, Sum.elim_inl]

theorem surfaceGenerator_inr (A B : Fin g → Γ) (j : Fin g) : surfaceGeneratorList A B (finSumFinEquiv (.inr j)) = B j := by
  simp only [surfaceGeneratorList, Equiv.symm_apply_apply, Sum.elim_inr]
end

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem prod_commutators_eq_one_of_surfSys {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b) :
    (List.ofFn (generatorCommutator₃ (fun j => (a j : Γ)) (fun j => (b j : Γ)))).prod = 1 := by
  have h := congrArg (⊤ : Subgroup Γ).subtype hS.2.1
  rw [← prod_commutator_map (⊤ : Subgroup Γ).subtype a b, map_one] at h
  exact h

theorem crossedHom_fox_relation_eq_zero {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b)
    {M : Type} [AddCommGroup M] [Module (ZMod p) M] (r : Representation (ZMod p) Γ M)
    (c : Γ → M) (hc : ∀ y z, c (y * z) = c y + r y (c z)) :
    ∑ i, r.asAlgebraHom (relatorFoxDeriv p (fun j => (a j : Γ)) (fun j => (b j : Γ)) i)
      (c (surfaceGeneratorList (fun j => (a j : Γ)) (fun j => (b j : Γ)) i)) = 0 := by
  rw [sum_foxRho_eq_sum_add]
  simp only [surfaceGenerator_inl, surfaceGenerator_inr]
  have h2 := prod_commutator_map (crossedHomSection r c hc) (fun j => (a j : Γ)) (fun j => (b j : Γ))
  have hw := prod_commutators_eq_one_of_surfSys p hS
  have e : (List.ofFn fun i => (a i : Γ) * (b i : Γ) * (a i : Γ)⁻¹ * (b i : Γ)⁻¹).prod =
    (List.ofFn (generatorCommutator₃ (fun j => (a j : Γ)) (fun j => (b j : Γ)))).prod := rfl
  rw [e, hw, map_one] at h2
  have h3 := semidirectPair_prod_commutators p (fun j => (a j : Γ)) (fun j => (b j : Γ)) r (fun j => c (a j)) (fun j => c (b j))
  have h4 := congrArg semidirectPair.m (h3.symm.trans h2)
  exact h4
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation

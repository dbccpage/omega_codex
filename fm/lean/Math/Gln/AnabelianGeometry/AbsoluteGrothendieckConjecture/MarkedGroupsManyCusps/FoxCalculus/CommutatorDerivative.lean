import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.ModuleStructure
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

theorem galoisSubst_zero (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    galoisSubst p a σ 0 = 0 := by
  rw [galoisSubst_ringHom]; exact map_zero _

theorem galoisSubst_neg (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p (g * 2 + m)) : galoisSubst p a σ (-f) = -galoisSubst p a σ f := by
  rw [galoisSubst_ringHom]; exact map_neg _ f

theorem foxMatrix_mulVec_cusp_eigenvector (hMk : Marked p ρ x) (σ : H0) (c : Fin m) :
    fU p hg hK σ *ᵥ (fun j => galoisSubst p (fa p hg hK) σ
      ((((1 + X (cu g c) : padicIntMvPowerSeries p (g * 2 + m))) • Pi.single (cu g c) 1 :
        Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) j)) =
      fun i => inertiaCyclotomicCharVal p σ • ((((1 + X (cu g c) : padicIntMvPowerSeries p (g * 2 + m))) • Pi.single (cu g c) 1 :
        Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) i) := by
  have hs : galoisSubst p (fa p hg hK) σ (1 + X (cu g c)) =
      fQ p g m (-cuspCocycle p hg hK σ c) * (1 + X (cu g c)) := by
    have hX : galoisSubst p (fa p hg hK) σ (X (cu g c)) = galoisSubstSeries p (fa p hg hK) σ (cu g c) := by
      unfold galoisSubst
      exact subst_X (galoisSubstSeries_hasSubst _ _) _
    rw [show galoisSubst p (fa p hg hK) σ (1 + X (cu g c)) =
        galoisSubst p (fa p hg hK) σ 1 + galoisSubst p (fa p hg hK) σ (X (cu g c)) by
      rw [galoisSubst_ringHom]; exact map_add _ _ _,
      show galoisSubst p (fa p hg hK) σ 1 = 1 by rw [galoisSubst_ringHom]; exact map_one _, hX]
    unfold galoisSubstSeries
    rw [Fin.prod_univ_add]
    simp only [fa, cu, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]
    rw [Finset.prod_eq_single c (fun c' _ hc' => by rw [if_neg (Ne.symm hc')]; exact binomialPower_zero (p := p) _)
      (by simp), if_pos rfl]
    have h1 := binomialPower_natCast p (Fin.natAdd (g * 2) c : Fin (g * 2 + m)) 1
    simp only [Nat.cast_one, pow_one] at h1
    rw [h1, fQ]
    simp only [Pi.neg_apply]
    ring
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (cu g c)]
  · rw [foxMatrix_cusp_column p hg hK hMk σ c, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hs,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [Pi.single_eq_same, mul_one, smul_mul_assoc, ← mul_assoc, ← fQ_add_eq_mul, add_neg_cancel, fQ_zero_eq_one,
        one_mul]
    · rw [Pi.single_eq_of_ne h, mul_zero, smul_zero, zero_mul]
  · intro j _ hj
    rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, galoisSubst_zero, mul_zero]
  · simp

theorem k0_X_ab (j : Fin (g * 2)) : k0 p g m (X (ab m j)) = X (ab m j) := by
  ext M
  rw [k0_coeff, coeff_X]
  split_ifs with h1 <;> try rfl
  rename_i h2
  exact absurd (fun c => by rw [h2, Finsupp.single_apply, if_neg (handle_index_ne_cusp_index j c)]) h1

theorem fθk_ab (j : Fin (g * 2)) : fθk p hg (bs α β x (ab m j)) = 1 + X (ab m j) := by
  rw [fθk_apply, binomialAbelianization_gen, ← cuspVariablesZeroHom_apply, map_add, map_one, cuspVariablesZeroHom_apply, k0_X_ab]

theorem fθk_one_list (L : List (⊤ : Subgroup V)) (hL : ∀ c ∈ L, fθk p hg c = 1) :
    fθk p hg L.prod = 1 := by
  rw [map_list_prod]
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  exact hL c hc

theorem fDk_list (L : List (⊤ : Subgroup V)) (hL : ∀ c ∈ L, fθk p hg c = 1) (i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg L.prod i = (L.map fun c => foxDerivativeCuspZero p hg c i).sum := by
  induction L with
  | nil => simp [fDk_one]
  | cons c L ih =>
    rw [List.prod_cons, fDk_crossed, hL c (by simp), one_mul,
      ih fun c' h => hL c' (by simp [h]), List.map_cons, List.sum_cons]

theorem fθk_comm (a b : (⊤ : Subgroup V)) : fθk p hg (a * b * a⁻¹ * b⁻¹) = 1 := by
  have ha := fθk_inv p hg a
  have hb := fθk_inv p hg b
  simp only [map_mul]
  linear_combination (fθk p hg b * fθk p hg b⁻¹) * ha + hb

theorem fDk_comm (a b : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg (a * b * a⁻¹ * b⁻¹) i =
      (1 - fθk p hg b) * foxDerivativeCuspZero p hg a i + (fθk p hg a - 1) * foxDerivativeCuspZero p hg b i := by
  simp only [foxDerivativeCuspZero, foxDerivative_commutator₃ hg, fθk_apply, ← cuspVariablesZeroHom_apply, map_add, map_mul, map_sub, map_one]

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus

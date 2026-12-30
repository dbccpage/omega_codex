import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {R R' : Type} [CommRing R] [CommRing R']
section
variable {L C : Type} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] (h h' : Aff L C R)
theorem big_mul : big (h * h') = big h * big h' := by simp [big, ← mul_kronecker_mul]
theorem big_one : big (1 : Aff L C R) = 1 := one_kronecker_one
theorem big_b : (fun e : L × C => (h * h').b e.1 e.2) = big h *ᵥ (fun e => h'.b e.1 e.2) + fun e => h.b e.1 e.2 := by
  ext e; simp [big, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type (f := fun y : L × C => _), one_apply]
theorem big_map (f : R →+* R') : big (Aff.map f h) = (big h).map f := by
  ext y z; simp [big, Aff.map, one_apply, apply_ite f]
end
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} (v : Win c.F) (j : ℕ)
theorem affM_mul (g g' : ℕ → c.LevelAffineMap j R) : affM v j (g * g') = affM v j g' * affM v j g := by
  simp only [affM, ← substMatrix_comp (weightPreserving_affine _ _), aff_comp, Pi.mul_apply, big_mul, ← big_b]; rfl
theorem affM_congr {g g' : ℕ → c.LevelAffineMap j R} (h : ∀ r < 2 * k, g r = g' r) : affM v j g = affM v j g' :=
  congrArg (matP _ _) (algHom_ext fun y => by simp only [aff, aeval_X, h _ y.2.2])
theorem affM_one : affM v j (1 : ℕ → c.LevelAffineMap j R) = 1 :=
  (congrArg (matP _ _) (algHom_ext fun y => by simp [aff, big_one, one_apply, apply_ite C])).trans substMatrix_id
theorem affM_map (f : R →+* R') (g : ℕ → c.LevelAffineMap j R) : (affM v j g).map f = affM v j fun r => Aff.map f (g r) :=
  substMatrix_map₂ fun p => by simp only [aff_map, big_map]; rfl
theorem affM_unit {g : ℕ → c.LevelAffineMap j R} (h : IsUnit g) : IsUnit (affM v j g) := let ⟨u, e⟩ := h
  .of_mul_eq_one (affM v j u.inv) (by rw [← affM_mul, ← e, u.inv_val, affM_one])
theorem tauM_mul (h h' : c.LevelAffineMap j (Wt v j R)) : tauM v j (h * h') = tauM v j h' * tauM v j h := by
  simp only [tauM, ← substMatrix_comp (weightPreserving_wittAffine _ _), tau_comp, big_mul, big_b]
theorem tauM_one : tauM v j (1 : c.LevelAffineMap j (Wt v j R)) = 1 := (congrArg (matP _ _) (by rw [big_one]; exact tau_one)).trans substMatrix_id
theorem tauM_map (f : R →+* R') (h : c.LevelAffineMap j (Wt v j R)) : (tauM v j h).map f = tauM v j (Aff.map (WittVector.map f) h) :=
  substMatrix_map₂ fun p => by simp only [tau_map, big_map]; rfl
theorem tauM_congr {h h' : c.LevelAffineMap j (Wt v j R)} (a : ∀ y z, h.a y z - h'.a y z ∈ VI _ R (2 * k)) (b : ∀ y z, h.b y z - h'.b y z ∈ VI _ R (2 * k)) :
    tauM v j h = tauM v j h' := congrArg (matP _ _) (tau_congr (fun y z => by
  simp only [big, kroneckerMap_apply, ← sub_mul]; exact Ideal.mul_mem_right _ _ (a _ _)) fun _ => b _ _)
theorem gamM_map (f : R →+* R') : (gamM v j R).map f = gamM v j R' := substMatrix_map₂ ((ghostStatement_holds _ R).2.2.1 R' f)
theorem tauM_gamM (h : c.LevelAffineMap j (Wt v j R)) : tauM v j h * gamM v j R = gamM v j R * affM v j fun r => Aff.map (WittVector.ghostComponent r) h := by
  simp only [tauM, gamM, affM, ← substMatrix_comp weightPreserving_gamma, ← substMatrix_comp (weightPreserving_affine _ _), tau_gam, big_map]; rfl
theorem jet_map (f : R →+* R') : (jet v j R).map f = jet v j R' := by
  ext d e; simp [jet, ← coeff_map, tau_map]
theorem evM_map (f : R →+* R') : (evM v j R).map f = evM v j R' := by ext d e; simp [evM]
end Rc

end TranscendenceDegreeOne.E

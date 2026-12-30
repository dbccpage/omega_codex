import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem inertia_smul_add₃ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y
theorem inertia_smul_mul₅ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y
theorem inertia_smul_zero₄ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
theorem inertia_smul_sub₄ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y
variable {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])

theorem fibreAction_add (σ : padicInertiaSubgroup p) (x y : Fin R → ℂ_[p]) :
    fib p U ζ σ (x + y) = fib p U ζ σ x + fib p U ζ σ y := by
  unfold fib
  rw [← Matrix.mulVec_add]
  congr 1
  funext r
  simp [inertia_smul_add₃]

theorem fibreAction_smul (σ : padicInertiaSubgroup p) (a : ℂ_[p]) (x : Fin R → ℂ_[p]) :
    fib p U ζ σ (a • x) = (σ • a) • fib p U ζ σ x := by
  unfold fib
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp [inertia_smul_mul₅]

theorem fibreAction_zero (σ : padicInertiaSubgroup p) : fib p U ζ σ 0 = 0 := by
  unfold fib
  have e : (fun r : Fin R => σ • (0 : Fin R → ℂ_[p]) r) = 0 := funext fun r => inertia_smul_zero₄ σ
  rw [e]
  exact Matrix.mulVec_zero _

theorem fibreAction_sum_smul (σ : padicInertiaSubgroup p) {ι : Type} (s : Finset ι) (c : ι → ℂ_[p]) (x : ι → Fin R → ℂ_[p]) :
    fib p U ζ σ (∑ i ∈ s, c i • x i) = ∑ i ∈ s, (σ • c i) • fib p U ζ σ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fibreAction_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fibreAction_add, fibreAction_smul, ih]

theorem mulVec_cols {m : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p]) (a : Fin m → ℂ_[p]) :
    E.mulVec a = ∑ j, a j • fun r => E r j := by
  funext r
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem fib_E {m : ℕ} (σ : padicInertiaSubgroup p) (E : Matrix (Fin R) (Fin m) ℂ_[p]) (cc : Matrix (Fin m) (Fin m) ℂ_[p])
    (hcol : ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc) r j) (a : Fin m → ℂ_[p]) :
    fib p U ζ σ (E.mulVec a) = E.mulVec (cc.mulVec fun j => σ • a j) := by
  rw [mulVec_cols, fibreAction_sum_smul]
  simp_rw [hcol]
  rw [Matrix.mulVec_mulVec, mulVec_cols]

variable (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ)

theorem equivFun_fib_eq_chi_pow_mul_smul (H0 : Subgroup (padicInertiaSubgroup p))
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0)
    (x : Fin R → ℂ_[p]) :
    v.equivFun (fib p U ζ σ x) = fun l => chi p (σ : padicAbsGaloisGroup p) ^ w l * σ • v.equivFun x l := by
  conv_lhs => rw [← v.sum_equivFun x]
  rw [fibreAction_sum_smul]
  simp_rw [hv _ σ hσ, smul_smul]
  have e : ∑ l, (σ • v.equivFun x l * chi p (σ : padicAbsGaloisGroup p) ^ w l) • v l =
      v.equivFun.symm (fun l => σ • v.equivFun x l * chi p (σ : padicAbsGaloisGroup p) ^ w l) :=
    (v.equivFun_symm_apply _).symm
  rw [e, LinearEquiv.apply_symm_apply]
  funext l
  ring

theorem equivFun_mulVec_eigenbasis (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (x : Fin R → ℂ_[p]) : v.equivFun (Tz.mulVec x) = fun l => (w l : ℂ_[p]) * v.equivFun x l := by
  conv_lhs => rw [← v.sum_equivFun x]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hT, smul_smul]
  have e : ∑ l, (v.equivFun x l * (w l : ℂ_[p])) • v l =
      v.equivFun.symm (fun l => v.equivFun x l * (w l : ℂ_[p])) := (v.equivFun_symm_apply _).symm
  rw [e, LinearEquiv.apply_symm_apply]
  funext l
  ring

theorem weight_eq_zero_of_mem_ker (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (x : Fin R → ℂ_[p]) (hx : Tz.mulVec x = 0) (l : Fin R) (hl : v.equivFun x l ≠ 0) : w l = 0 := by
  have e := congrFun (equivFun_mulVec_eigenbasis v w Tz hT x) l
  rw [hx, map_zero, Pi.zero_apply] at e
  rcases mul_eq_zero.1 e.symm with h0 | h0
  · exact_mod_cast h0
  · exact absurd h0 hl

theorem equivFun_fib_of_weight_zero (H0 : Subgroup (padicInertiaSubgroup p))
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0)
    (x : Fin R → ℂ_[p]) (hx : ∀ l, v.equivFun x l ≠ 0 → w l = 0) :
    v.equivFun (fib p U ζ σ x) = fun l => σ • v.equivFun x l := by
  rw [equivFun_fib_eq_chi_pow_mul_smul U ζ v w H0 hv σ hσ x]
  funext l
  by_cases hc : v.equivFun x l = 0
  · simp [hc, inertia_smul_zero₄]
  · rw [hx l hc, pow_zero, one_mul]

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂

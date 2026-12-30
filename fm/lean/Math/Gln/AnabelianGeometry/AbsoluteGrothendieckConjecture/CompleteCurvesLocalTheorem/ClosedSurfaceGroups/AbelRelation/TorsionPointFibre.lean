import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.WeightZeroCountOnCover
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CrossedHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.SenTraceWeight
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.TransportRankOne.Cof MvPowerSeries
open AbsoluteGrothendieck.TransportRankOne (evZ iA IsPrimePowerTorsionPoint fib)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {V : Subgroup F} {h R : ℕ}
  {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}

theorem torsion_fibre_crossedHom_cocycles (hF : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) {n : ℕ} {ζ : Fin h → ℂ_[p]}
    (hn : ∀ i, ζ i ^ p ^ n = 1) (E : padicIntMvPowerSeries p h →+* ℂ_[p]) (hE : ∀ f, E f = DeterminantFactorization.ev p ζ f) {ψ : V →* ℂ_[p]ˣ}
    (hψ : ∀ y : V, (ψ y : ℂ_[p]) = E (th p (ab y))) (lam : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    (fun y : V => lam fun r => E (D y r)) ∈ crossedHomSubmodule p V ψ := by
  refine ⟨lam.continuous_of_finiteDimensional.comp (continuous_pi fun r => ?_), fun y y' => ?_⟩
  · simp only [hE]
    exact ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) h).2.2 n ζ hn).2.2.2.2.2 V Set.univ (fun v => D v r)
      (fun I => (continuous_coeff_of_locallyConstant_mod_pow (fun v : V => D v r) (fun k => hF.2.2.2.1 k r) I).continuousOn) |> continuousOn_univ.1
  · show lam _ = lam _ + (ψ y : ℂ_[p]) • lam _
    rw [← map_smul, ← map_add]
    congr 1
    funext r
    rw [Subgroup.coe_mul, hF.1 _ y.2 _ y'.2, hψ]
    exact (map_add E _ _).trans (congrArg _ (map_mul E _ _))

theorem torsion_fibre_crossedHom_coboundaries (hF : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (E : padicIntMvPowerSeries p h →+* ℂ_[p]) (r : Fin R) :
    (fun r' => E (D (b r) r')) = Pi.single r 1 := by
  funext r'
  rw [hF.2.1 r, fin_castAdd_zero_eq, Pi.single_apply, Pi.single_apply, apply_ite E, map_one, map_zero]

theorem crossedHom_eq_zero_of_basis (hP : ProP p F) (hV : IsOpen (V : Set F)) (hb : IsFreeProPBasis p V R b) {ψ : V →* ℂ_[p]ˣ}
    {φ : V → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p V ψ) (h0 : ∀ r, φ (b r) = 0) : φ = 0 := by
  let K : Subgroup V :=
    { carrier := {v | φ v = 0}
      one_mem' := CrossedProductTowers.WeightsAtCusps.crossedHom_apply_one₂ hφ
      mul_mem' := fun {v w} hv hw => by
        show φ (v * w) = 0
        rw [hφ.2, show φ v = 0 from hv, show φ w = 0 from hw, mul_zero, add_zero]
      inv_mem' := fun {v} hv => by
        have h := hφ.2 v⁻¹ v
        rw [inv_mul_cancel, CrossedProductTowers.WeightsAtCusps.crossedHom_apply_one₂ hφ, show φ v = 0 from hv, mul_zero, add_zero] at h
        exact h.symm }
  exact funext (AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p hP hV hb K (isClosed_eq hφ.1 continuous_const) h0)

theorem exists_pPowerOrderChar_of_torsion_point (hab : ∀ i, IsHom p V fun y => ab y i) {n : ℕ} {ζ : Fin h → ℂ_[p]}
    (hn : ∀ i, ζ i ^ p ^ n = 1) (E : padicIntMvPowerSeries p h →+* ℂ_[p]) (hE : ∀ f, E f = DeterminantFactorization.ev p ζ f) :
    (∀ a, E (th p a) ^ p ^ n = 1) ∧
      ∃ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ ∧ ∀ y : V, (ψ y : ℂ_[p]) = E (th p (ab y)) := by
  have h1 : ∀ a, E (th p a) = ∏ i, ζ i ^ (PadicInt.toZModPow n (a i)).val := fun a =>
    (hE _).trans (((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) h).2.2 n ζ hn).2.1 a)
  have h2 : ∀ a, E (th p a) ^ p ^ n = 1 := fun a => by
    rw [h1, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
  let f : V →* ℂ_[p] :=
    { toFun := fun y => E (th p (ab y))
      map_one' := by
        have := abelianCoords_mul hab V.one_mem V.one_mem
        rw [mul_one, left_eq_add] at this
        rw [Subgroup.coe_one, this, binomialMonomial_zero, map_one]
      map_mul' := fun y y' => by rw [Subgroup.coe_mul, abelianCoords_mul hab y.2 y'.2, binomialMonomial_add, map_mul] }
  refine ⟨h2, f.toHomUnits, ⟨IsLocallyConstant.desc _ Units.val ?_ Units.val_injective, n, fun y =>
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h2 _)⟩, fun _ => rfl⟩
  rw [show Units.val ∘ f.toHomUnits = _ from funext fun y => h1 (ab y)]
  exact (isLocallyConstant_toZModPow_of_isHom hab n).comp fun a => ∏ i, ζ i ^ (a i).val
end

theorem eq_zero_of_smul_eq_chi_mul_rootOfUnity₂ (hp : 3 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {N : ℕ} (hN : N ≠ 0)
    {x : ℂ_[p]} (hx : ∀ σ ∈ H, ∃ u : ℂ_[p], u ^ N = 1 ∧ σ • x = L0.chi p (σ : padicAbsGaloisGroup p) * u * x) : x = 0 := by
  refine pow_eq_zero_iff hN |>.1 (TransportRankOne.TorsionPointFibre₂.tate_eq_zero_of_weight_ne_zero p hp hH (k := -(N : ℤ)) (by omega) fun σ hσ => ?_)
  obtain ⟨u, h1, h2⟩ := hx σ hσ
  rw [show σ • x ^ N = (σ • x) ^ N from map_pow (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x N, h2, mul_pow,
    mul_pow, h1, mul_one, TransportRankOne.TorsionPointFibre₂.chi_pow_eq_cyclotomicCharPow, ← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃

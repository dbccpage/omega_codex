import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.TiltCocycles

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch
  AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Move

variable {I J : Type} [Finite I] [Finite J] (f : I ≃ J)

theorem tendsto_cofinite_zero_of_finite {K : Type} [Finite K] (v : K → ℂ_[p]) : tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem vnorm_comp_equiv_symm (v : I → ℂ_[p]) : vectorSupNorm p (v ∘ f.symm) = vectorSupNorm p v := by
  unfold vectorSupNorm
  exact f.symm.iSup_comp (g := fun i => ‖v i‖)

theorem g1_rho (V : baseGaloisGroup p → I → I → ℂ_[p]) (V' : baseGaloisGroup p → J → J → ℂ_[p])
    (hV : ∀ σ i i', V' σ (f i) (f i') = V σ i i') (σ : baseGaloisGroup p) (v : I → ℂ_[p]) :
    semilinearMatrixAction p V' σ (v ∘ f.symm) = semilinearMatrixAction p V σ v ∘ f.symm := by
  funext j
  obtain ⟨i, rfl⟩ := f.surjective j
  simp only [semilinearMatrixAction, Function.comp, Equiv.symm_apply_apply]
  rw [← f.tsum_eq]
  exact tsum_congr fun i' => by rw [hV, Equiv.symm_apply_apply]

theorem g1_app (A : I → I → ℂ_[p]) (A' : J → J → ℂ_[p]) (hA : ∀ i i', A' (f i) (f i') = A i i')
    (v : I → ℂ_[p]) : infiniteMatrixMulVec p A' (v ∘ f.symm) = infiniteMatrixMulVec p A v ∘ f.symm := by
  funext j
  obtain ⟨i, rfl⟩ := f.surjective j
  simp only [infiniteMatrixMulVec, Function.comp, Equiv.symm_apply_apply]
  rw [← f.tsum_eq]
  exact tsum_congr fun i' => by rw [hA, Equiv.symm_apply_apply]

theorem g1_diff (H : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (V' : baseGaloisGroup p → J → J → ℂ_[p]) (hV : ∀ σ i i', V' σ (f i) (f i') = V σ i i')
    (x y : I → ℂ_[p]) :
    hasSenDerivAt p H V' (x ∘ f.symm) (y ∘ f.symm) ↔ hasSenDerivAt p H V x y := by
  have hinj : Function.Injective fun u : I → ℂ_[p] => u ∘ f.symm :=
    f.symm.surjective.injective_comp_right
  have hn : ∀ σ : baseGaloisGroup p, vectorSupNorm p (fun j => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p V' σ (x ∘ f.symm) j - (x ∘ f.symm) j) - (y ∘ f.symm) j) =
      vectorSupNorm p (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ x i - x i) - y i) := by
    intro σ
    rw [g1_rho p f V V' hV σ x, ← vnorm_comp_equiv_symm p f]
    rfl
  unfold hasSenDerivAt
  simp only [hn]
  constructor
  · rintro ⟨-, Hv, h1, h2, h3, h4⟩
    refine ⟨tendsto_cofinite_zero_of_finite p y, Hv, h1, h2, fun σ hσ hχ => hinj ?_, h4⟩
    show semilinearMatrixAction p V σ x ∘ f.symm = x ∘ f.symm
    rw [← g1_rho p f V V' hV σ x]
    exact h3 σ hσ hχ
  · rintro ⟨-, Hv, h1, h2, h3, h4⟩
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hv, h1, h2, fun σ hσ hχ => ?_, h4⟩
    rw [g1_rho p f V V' hV σ x, h3 σ hσ hχ]

theorem g1_deriv (H : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (V' : baseGaloisGroup p → J → J → ℂ_[p]) (Th' : J → J → ℂ_[p])
    (hV : ∀ σ i i', V' σ (f i) (f i') = V σ i i') (hD : isSenDerivMatrix p H V' Th') :
    isSenDerivMatrix p H V (fun i i' => Th' (f i) (f i')) := by
  have hinj : Function.Injective fun u : I → ℂ_[p] => u ∘ f.symm :=
    f.symm.surjective.injective_comp_right
  have happ := g1_app p f (fun i i' => Th' (f i) (f i')) Th' (fun _ _ => rfl)
  refine ⟨fun v w _ hvw => ?_, fun v _ ε hε => ?_⟩
  · have h1 := hD.1 (v ∘ f.symm) (w ∘ f.symm) (tendsto_cofinite_zero_of_finite p _)
      ((g1_diff p f H V V' hV v w).2 hvw)
    rw [happ v] at h1
    exact hinj h1
  · obtain ⟨k, a, u, hu, hlt⟩ := hD.2 (v ∘ f.symm) (tendsto_cofinite_zero_of_finite p _) ε hε
    refine ⟨k, a, fun l => u l ∘ f, fun l => ⟨tendsto_cofinite_zero_of_finite p _, ?_⟩, ?_⟩
    · obtain ⟨w, hw⟩ := (hu l).2
      refine ⟨w ∘ f, (g1_diff p f H V V' hV _ _).1 ?_⟩
      have e1 : (u l ∘ f) ∘ f.symm = u l := by funext j; simp
      have e2 : (w ∘ f) ∘ f.symm = w := by funext j; simp
      rw [e1, e2]
      exact hw
    · rw [← vnorm_comp_equiv_symm p f]
      convert hlt using 2
      funext j
      simp [Finset.sum_apply]

end Move

def repAsZeroVariableModule {I : Type} [Fintype I] (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) :
    padicInertiaSubgroup p → Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) (padicIntMvPowerSeries p 0) :=
  fun σ j j' => C (U σ ((Fintype.equivFin I).symm j) ((Fintype.equivFin I).symm j'))

theorem g1_subC (a : padicInertiaSubgroup p → Matrix (Fin 0) (Fin 0) ℤ_[p]) (σ : padicInertiaSubgroup p) (x : ℤ_[p]) :
    galoisSubst p a σ (C x) = C x := by
  rw [congrFun (galoisSubst_ringHom (p := p) a σ) (C x), c_eq_algebraMap]
  exact (substAlgHom (galoisSubstSeries_hasSubst a σ)).commutes x

theorem g1_mod {I : Type} [Fintype I] [DecidableEq I] (Hr : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (hHr : IsOpen (Hr : Set (padicInertiaSubgroup p))) (hU : isContinuousPadicRep p Hr U) :
    isSemilinearModuleData p Hr (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℤ_[p])) (repAsZeroVariableModule p U) := by
  set e := Fintype.equivFin I
  have hone : ∀ j j' : Fin (Fintype.card I), (1 : Matrix (Fin (Fintype.card I))
      (Fin (Fintype.card I)) (padicIntMvPowerSeries p 0)) j j' = C ((1 : Matrix I I ℤ_[p]) (e.symm j) (e.symm j')) := by
    intro j j'
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj; simp
    · rw [if_neg hjj, if_neg (fun h => hjj (e.symm.injective h)), map_zero]
  refine ⟨hHr, fun _ _ _ _ => Subsingleton.elim _ _,
    fun k => Filter.Eventually.of_forall fun _ _ i => i.elim0, fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · refine Matrix.ext fun j j' => ?_
    simp only [repAsZeroVariableModule, Matrix.mul_apply, Matrix.map_apply, g1_subC]
    rw [hU.1 σ hσ τ hτ, Matrix.mul_apply, map_sum]
    simp only [map_mul]
    exact (e.symm.sum_comp (fun k => C (U σ (e.symm j) k) * C (U τ k (e.symm j')))).symm
  · filter_upwards [hU.2 k] with σ hσ hσH j j'
    obtain ⟨m, hm⟩ := hσ hσH (e.symm j) (e.symm j')
    rw [hone, repAsZeroVariableModule, ← map_sub, hm, map_mul, map_pow]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ k)
    exact Ideal.subset_span (Set.mem_insert _ _)

theorem continuousRep_has_derivative : continuousRepHasDerivative p := by
  intro I _ _ Hr U hp2 hHr hU
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨-, C0, hC⟩ := existsBoundedActionDerivative_holds p hp3 Hr _ _ (g1_mod p Hr U hHr hU)
  obtain ⟨Th, -, -, hD⟩ := hC 0
  set f : I ≃ Fin (Fintype.card I) × (Fin 0 →₀ ℕ) :=
    (Fintype.equivFin I).trans (Equiv.prodUnique (Fin (Fintype.card I)) (Fin 0 →₀ ℕ)).symm
  refine ⟨_, g1_deriv p f Hr (repMatrixComplexPadic p U) _ Th (fun σ i i' => ?_) hD⟩
  have h2 : ∀ x : Fin (Fintype.card I) × (Fin 0 →₀ ℕ), x.2 = 0 := fun x => Subsingleton.elim _ _
  rw [show rescaledActionMatrix p (by omega) (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℤ_[p])) (repAsZeroVariableModule p U) 0 =
    untiltCocycleMatrix p (cpTiltData p (by omega)) (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℤ_[p]))
      (repAsZeroVariableModule p U) (epsilonSubOne p (by omega)) 0 from rfl, untiltCocycleMatrix_apply, h2, h2]
  simp [repAsZeroVariableModule, repMatrixComplexPadic, f]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

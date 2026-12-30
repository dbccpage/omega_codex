import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def restrictToOpenSubgroup (act : OpenInertiaAction p h) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    (hle : G ≤ act.G) : OpenInertiaAction p h where
  G := G
  G_open := hG
  hom := act.hom.comp (Subgroup.inclusion hle)

variable {act : OpenInertiaAction p h} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
  {hle : G ≤ act.G}

theorem restrictToOpenSubgroup_mem {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) : restrictToOpenSubgroup act G hG hle σ = act σ := by
  rw [OpenInertiaAction.fn_mem (restrictToOpenSubgroup act G hG hle) (show σ ∈ (restrictToOpenSubgroup act G hG hle).G from hσ),
    OpenInertiaAction.fn_mem act (hle hσ)]
  rfl

theorem restrictToOpenSubgroup_not {σ : padicInertiaSubgroup p} (hσ : σ ∉ G) : restrictToOpenSubgroup act G hG hle σ = 1 :=
  OpenInertiaAction.fn_not (restrictToOpenSubgroup act G hG hle) hσ

theorem restrictToOpenSubgroup_mat {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) :
    openActionMatrixEntry p (restrictToOpenSubgroup act G hG hle) σ = openActionMatrixEntry p act σ := by
  funext i j
  unfold openActionMatrixEntry
  rw [restrictToOpenSubgroup_mem hσ]

theorem restrictToOpenSubgroup_sub {σ : padicInertiaSubgroup p} (hσ : σ ∈ G) :
    openActionSubst p (restrictToOpenSubgroup act G hG hle) σ = openActionSubst p act σ := by
  funext f
  simp only [openActionSubst, restrictToOpenSubgroup_mat hσ]

theorem omv_restrictToOpenSubgroup {N : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h)) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ G) : auxiliaryActionDatum p (restrictToOpenSubgroup act G hG hle) U σ = auxiliaryActionDatum p act U σ := by
  funext x
  simp only [auxiliaryActionDatum, restrictToOpenSubgroup_sub hσ]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F} {ab : F → Fin h → ℤ_[p]}

theorem restrictToOpenSubgroup_pair (hP : Pair p ρ V act ab) : Pair p ρ V (restrictToOpenSubgroup act G hG hle) ab :=
  ⟨hle.trans hP.1, fun σ hσ u => hP.2.1 σ (hle hσ) u, hP.2.2.1, hP.2.2.2.1,
    fun σ hσ v hv i => by
      rw [restrictToOpenSubgroup_mem (show (σ : padicInertiaSubgroup p) ∈ G from hσ)]
      exact hP.2.2.2.2 σ (hle hσ) v hv i⟩

theorem isFoxDerivationMatrix_restrictToOpenSubgroup {W : Subgroup F} {R m : ℕ} {b : Fin R → V} {q : Fin m → F}
    {D : F → Fin (R + m) → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)}
    (hF : IsFoxDerivationMatrix p ρ V W act ab b q D U) : IsFoxDerivationMatrix p ρ V W (restrictToOpenSubgroup act G hG hle) ab b q D U :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun σ hσ y hy => by
    rw [omv_restrictToOpenSubgroup U (show (σ : padicInertiaSubgroup p) ∈ G from hσ)]
    exact hF.2.2.2.2 σ (hle hσ) y hy⟩
end

theorem restrictToOpenSubgroup_gal {R : ℕ} {H0 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hD : galoisOpenActionCocycleData p h R act H0 U) : galoisOpenActionCocycleData p h R (restrictToOpenSubgroup act G hG hle) (H0 ⊓ G) U := by
  refine ⟨⟨hD.1.1.inter hG, inf_le_right⟩, hD.2.1, fun σ hσ τ hτ => ?_, fun k => ?_,
    fun n z hz k => ?_⟩
  · rw [restrictToOpenSubgroup_sub hσ.2]
    exact hD.2.2.1 σ hσ.1 τ hτ.1
  · exact (hD.2.2.2.1 k).mono fun σ h1 hσ => h1 hσ.1
  · obtain ⟨Hz, hHz, hle', h1, N, K, c, m, w, hw0, hw1, hw2⟩ := hD.2.2.2.2 n z hz k
    refine ⟨Hz ⊓ G, hHz.inter hG, inf_le_inf_right _ hle', fun σ hσ => ?_, N, K, c, m, w, hw0,
      fun σ hσ l => ?_, hw2⟩
    · simp only [restrictToOpenSubgroup_mat hσ.2]
      exact h1 σ hσ.1
    · simp only [restrictToOpenSubgroup_sub hσ.2]
      exact hw1 σ hσ.1 l

end
end AbsoluteGrothendieck.W71.Ex

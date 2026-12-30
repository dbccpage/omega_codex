import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def openActionMatrix {h : ℕ} (act : OpenInertiaAction p h) : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p] := fun σ => openActionMatrixEntry p act σ

theorem openActionMatrix_apply {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (i j : Fin h) :
    openActionMatrix act σ i j = openActionMatrixEntry p act σ i j := rfl

theorem openActionSubst_eq_galoisSubst {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    openActionSubst p act σ = galoisSubst p (openActionMatrix act) σ := rfl

theorem linearEquiv_apply_eq_sum_single₃ {h : ℕ} (A : padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h) (x : padicRationalSpace p h) (j : Fin h) :
    A x j = ∑ i, x i * A (Pi.single i 1) j := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (x i) : padicRationalSpace p h) = x i • Pi.single i 1 by
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk], map_smul]
  simp

theorem coe_pi_single_one {h : ℕ} (i : Fin h) :
    (fun k => ((Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) k : ℚ_[p])) = Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem openAction_single_eq_coe (hP : Pair p ρ V act ab) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) {i : Fin h} {v : F}
    (hv : v ∈ V) (hab : ab v = Pi.single i 1) (j : Fin h) :
    act σ (Pi.single i 1) j = ((ab (ρ ⟨σ, hP.1 hσ⟩ v) j : ℤ_[p]) : ℚ_[p]) := by
  rw [hP.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ v hv j, hab, coe_pi_single_one]

theorem coe_openActionMatrixEntry_of_pair (hP : Pair p ρ V act ab) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (i j : Fin h) :
    ((openActionMatrixEntry p act σ i j : ℤ_[p]) : ℚ_[p]) = act σ (Pi.single i 1) j := by
  obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
  have e := openAction_single_eq_coe hP hσ hv hab j
  have hn : ‖act σ (Pi.single i 1) j‖ ≤ 1 := by rw [e]; exact (ab _ j).2
  have e2 : openActionMatrixEntry p act σ i j = ⟨_, hn⟩ := dif_pos hn
  rw [e2]

theorem mat_ab (hP : Pair p ρ V act ab) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) {i : Fin h} {v : F}
    (hv : v ∈ V) (hab : ab v = Pi.single i 1) (j : Fin h) :
    openActionMatrixEntry p act σ i j = ab (ρ ⟨σ, hP.1 hσ⟩ v) j :=
  Subtype.ext ((coe_openActionMatrixEntry_of_pair hP hσ i j).trans (openAction_single_eq_coe hP hσ hv hab j))

theorem abelianCoords_action_eq_sum (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {v : F}
    (hv : v ∈ V) (j : Fin h) : ab (ρ σ v) j = ∑ i, ab v i * openActionMatrixEntry p act σ i j := by
  apply Subtype.ext
  rw [hP.2.2.2.2 σ hσ v hv j, linearEquiv_apply_eq_sum_single₃ (h := h)]
  change _ = (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (∑ i, ab v i * openActionMatrixEntry p act σ i j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change _ = ((ab v i : ℤ_[p]) : ℚ_[p]) * ((openActionMatrixEntry p act σ i j : ℤ_[p]) : ℚ_[p])
  rw [coe_openActionMatrixEntry_of_pair hP hσ]

theorem binomialMonomial_action_eq_openActionSubst (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {v : F}
    (hv : v ∈ V) : th p (ab (ρ σ v)) = openActionSubst p act (σ : padicInertiaSubgroup p) (th p (ab v)) := by
  rw [openActionSubst_eq_galoisSubst, ← galoisSubstRingHom_apply]
  unfold th
  rw [map_prod]
  simp only [galoisSubstRingHom_apply, galoisSubst_binomialPower, openActionMatrix_apply]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [abelianCoords_action_eq_sum hP σ hσ hv, binomialPower_sum]

end
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

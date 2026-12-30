import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.WeightOneFormsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part01

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.WeightOneForms₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime)

def inertiaPartInfAtEveryPrime (H : Subgroup (padicAbsGaloisGroup p)) : Subgroup (padicInertiaSubgroup p) := (H ⊓ A.G1).comap (padicInertiaSubgroup p).subtype

theorem inertiaPartInf_open_atEveryPrime {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) :
    IsOpen (inertiaPartInfAtEveryPrime A H : Set (padicInertiaSubgroup p)) :=
  continuous_subtype_val.isOpen_preimage _ (hH.inter A.G1_open)

theorem inertiaPartInf_le_atEveryPrime (H : Subgroup (padicAbsGaloisGroup p)) : inertiaPartInfAtEveryPrime A H ≤ X.H0 :=
  fun σ hσ => (A.mem σ).2 (Subgroup.mem_inf.1 hσ).2

def isWeightEigenfunctionOnAtEveryPrime (V : Subgroup X.F) (ψ : V → ℂ_[p]) (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)) : Prop :=
  ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : A.ρ1 σ (u : X.F) ∈ V,
    ψ ⟨A.ρ1 σ (u : X.F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u

theorem eigen_of_mem_inertiaPartInf_atEveryPrime {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hψ : isWeightEigenfunctionOnAtEveryPrime A V ψ k H) (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ inertiaPartInfAtEveryPrime A H) (u : V) :
    ∃ hu : X.ρ τ (u : X.F) ∈ V, ψ ⟨X.ρ τ u, hu⟩ = cyclotomicCharPow p τ k * ((τ : padicInertiaSubgroup p) • ψ u) := by
  have hτ' := Subgroup.mem_inf.1 hτ
  have hr : A.ρ1 ⟨_, hτ'.2⟩ = X.ρ τ := A.res τ ⟨_, hτ'.2⟩ rfl
  obtain ⟨hu, he⟩ := hψ ⟨_, hτ'.2⟩ hτ'.1 u
  revert hu he
  rw [hr]
  intro hu he
  refine ⟨hu, ?_⟩
  rw [he, AbsoluteGrothendieck.W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  rfl

theorem mem_weightHoms_of_isWeightEigenfunctionOn_atEveryPrime {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψh : isContinuousHomToCp p V ψ) (hψ : isWeightEigenfunctionOnAtEveryPrime A V ψ k H) :
    ψ ∈ HomsOfWeight₂ p X.ρ V k := by
  refine ⟨inertiaPartInfAtEveryPrime A H, inertiaPartInf_open_atEveryPrime A hH, inertiaPartInf_le_atEveryPrime A H, hψh, fun σ hσ u h => ?_⟩
  obtain ⟨hu, he⟩ := eigen_of_mem_inertiaPartInf_atEveryPrime A hψ σ hσ u
  exact he

theorem hasWeight_of_isWeightEigenfunctionOn_atEveryPrime {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    {H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ inertiaPartInfAtEveryPrime A H) (hψ : isWeightEigenfunctionOnAtEveryPrime A V ψ k H) :
    AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ V) H' k ψ := by
  intro σ hσ y
  have hσ0 : σ ∈ X.H0 := inertiaPartInf_le_atEveryPrime A H (hle hσ)
  obtain ⟨hu, he⟩ := eigen_of_mem_inertiaPartInf_atEveryPrime A hψ ⟨σ, hσ0⟩ (hle hσ) y
  have hc : ∃ h0 : σ ∈ X.H0, X.ρ ⟨σ, h0⟩ (y : X.F) ∈ V := ⟨hσ0, hu⟩
  unfold acW
  rw [dif_pos hc]
  exact he

def openWeightOneFormsAtEveryPrime (M : ModAtEveryPrime X) : Set (Fin M.h → ℂ_[p]) :=
  {c' | M.ClosedFormHasWeight 1 c' ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
      form c' (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c' (M.ab v)}

theorem isOpen_and_exists_pair₂_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) ∧ ∃ act : OpenInertiaAction p M.h, Pair p X.ρ M.V act M.ab := by
  obtain ⟨hV, -, act, -, -, -, hP, -⟩ := AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.exists_pair_foxDerivationMatrix₂_atEveryPrime M
  exact ⟨hV, act, hP⟩

theorem eq_of_form_ab_eq₃_atEveryPrime (M : ModAtEveryPrime X) {c c' : Fin M.h → ℂ_[p]}
    (h : ∀ v : M.V, form c (M.ab v) = form c' (M.ab v)) : c = c' := by
  obtain ⟨-, act, hP⟩ := isOpen_and_exists_pair₂_atEveryPrime M
  funext j
  obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single j 1)
  have := h ⟨v, hv⟩
  change form c (M.ab v) = form c' (M.ab v) at this
  rwa [hab, AbsoluteGrothendieck.W71.Ex.form_single_one, AbsoluteGrothendieck.W71.Ex.form_single_one] at this

theorem exists_form_of_mem_weightHoms_one_atEveryPrime (M : ModAtEveryPrime X) (hF : M.IsFull) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    (hψ : ψ ∈ HomsOfWeight₂ p X.ρ M.V 1) : ∃ c' : Fin M.h → ℂ_[p], ∀ v : M.V, ψ v = form c' (M.ab v) := by
  obtain ⟨hV, act, hP⟩ := isOpen_and_exists_pair₂_atEveryPrime M
  obtain ⟨l, hl⟩ := HodgeTateAction.ht_factor hV hP.2.2.1 hP.2.2.2.1 hψh fun v hv => (hF v).1 hv ψ hψ
  exact ⟨l, fun v => by rw [hl v, form]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _⟩

theorem exists_mem_openWeightOneForms_atEveryPrime (M : ModAtEveryPrime X) (hF : M.IsFull) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψ : isWeightEigenfunctionOnAtEveryPrime A M.V ψ 1 H) :
    ∃ c' ∈ openWeightOneFormsAtEveryPrime A M, ∀ v : M.V, ψ v = form c' (M.ab v) := by
  have hw := mem_weightHoms_of_isWeightEigenfunctionOn_atEveryPrime A hH hψh hψ
  obtain ⟨c', hc'⟩ := exists_form_of_mem_weightHoms_one_atEveryPrime M hF hψh hw
  have he : ψ = fun v : M.V => form c' (M.ab v) := funext hc'
  refine ⟨c', ⟨show (fun v : M.V => form c' (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1 from he ▸ hw, H, hH, fun u hu v hv => ?_⟩, hc'⟩
  obtain ⟨hu', he'⟩ := hψ u hu ⟨v, hv⟩
  refine ⟨hu', ?_⟩
  rw [hc', hc', zpow_one] at he'
  exact he'

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.WeightOneForms₂

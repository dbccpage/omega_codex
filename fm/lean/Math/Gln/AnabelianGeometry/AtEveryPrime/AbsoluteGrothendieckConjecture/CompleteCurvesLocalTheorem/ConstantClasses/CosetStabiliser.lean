import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_module_subgroup₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) := by
  have hq : IsQuotientMap X.pr := (X.pr_cont.isClosedMap).isQuotientMap X.pr_cont X.pr_surjective₅
  rw [← hq.isOpen_preimage]
  convert M.up.ex.1 using 1
  ext y
  exact (M.hV y).symm

open Classical in
def cosetCocycle₃AtEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : padicInertiaSubgroup p → X.F := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem cosetCocycle_of_mem_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) {τ : padicInertiaSubgroup p} (h : τ ∈ X.H0) : cosetCocycle₃AtEveryPrime X v τ = v⁻¹ * X.ρ ⟨τ, h⟩ v := by
  simp [cosetCocycle₃AtEveryPrime, h]

theorem rho_one_apply₃_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) (h : (1 : padicInertiaSubgroup p) ∈ X.H0) : X.ρ ⟨1, h⟩ v = v := by
  rw [show (⟨1, h⟩ : X.H0) = 1 from rfl, map_one]
  rfl

theorem continuousOn_cosetCocycle_atEveryPrime (X : CtxAtEveryPrime p) (v : X.F) : ContinuousOn (cosetCocycle₃AtEveryPrime X v) X.H0 := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (cosetCocycle₃AtEveryPrime X v) = fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
    funext τ
    simp [Set.domRestrict, cosetCocycle₃AtEveryPrime]
  rw [he]
  exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))

def cosetStabilizerAtEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab) (v : X.F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | τ ∈ act.G ∧ ∃ h : τ ∈ X.H0, v⁻¹ * X.ρ ⟨τ, h⟩ v ∈ M.V}
  one_mem' := ⟨act.G.one_mem, X.H0.one_mem, by rw [rho_one_apply₃_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem⟩
  mul_mem' := by
    rintro σ τ ⟨hσG, hσ, hσV⟩ ⟨hτG, hτ, hτV⟩
    refine ⟨act.G.mul_mem hσG hτG, X.H0.mul_mem hσ hτ, ?_⟩
    have e : X.ρ ⟨σ * τ, X.H0.mul_mem hσ hτ⟩ = X.ρ ⟨σ, hσ⟩ * X.ρ ⟨τ, hτ⟩ := by
      rw [← map_mul]; rfl
    rw [e, MulAut.mul_apply]
    have h2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) ∈ M.V := (hP.2.1 ⟨σ, hσ⟩ hσG _).2 hτV
    have e2 : v⁻¹ * X.ρ ⟨σ, hσ⟩ (X.ρ ⟨τ, hτ⟩ v) =
        (v⁻¹ * X.ρ ⟨σ, hσ⟩ v) * X.ρ ⟨σ, hσ⟩ (v⁻¹ * X.ρ ⟨τ, hτ⟩ v) := by
      rw [map_mul, map_inv]; group
    rw [e2]
    exact M.V.mul_mem hσV h2
  inv_mem' := by
    rintro σ ⟨hσG, hσ, hσV⟩
    refine ⟨act.G.inv_mem hσG, X.H0.inv_mem hσ, ?_⟩
    have e : X.ρ ⟨σ⁻¹, X.H0.inv_mem hσ⟩ = (X.ρ ⟨σ, hσ⟩)⁻¹ := by rw [← map_inv]; rfl
    rw [e]
    refine (hP.2.1 ⟨σ, hσ⟩ hσG _).1 ?_
    have e2 : X.ρ ⟨σ, hσ⟩ (v⁻¹ * (X.ρ ⟨σ, hσ⟩)⁻¹ v) = (v⁻¹ * X.ρ ⟨σ, hσ⟩ v)⁻¹ := by
      rw [map_mul, map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]; group
    rw [e2]
    exact M.V.inv_mem hσV

theorem isOpen_cosetStabilizer_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab)
    (v : X.F) : IsOpen (cosetStabilizerAtEveryPrime X M act hP v : Set (padicInertiaSubgroup p)) := by
  have hS : IsOpen ((act.G : Set (padicInertiaSubgroup p)) ∩ ((X.H0 : Set (padicInertiaSubgroup p)) ∩ cosetCocycle₃AtEveryPrime X v ⁻¹' M.V)) :=
    act.G_open.inter ((continuousOn_cosetCocycle_atEveryPrime X v).isOpen_inter_preimage X.hyp.1.2.1 (isOpen_module_subgroup₂_atEveryPrime M))
  have h1 : cosetCocycle₃AtEveryPrime X v 1 ∈ M.V := by
    rw [cosetCocycle_of_mem_atEveryPrime X v X.H0.one_mem, rho_one_apply₃_atEveryPrime, inv_mul_cancel]; exact M.V.one_mem
  refine Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (hS.mem_nhds ⟨act.G.one_mem, X.H0.one_mem, h1⟩) ?_)
  rintro τ ⟨hG, h0, hu⟩
  exact ⟨hG, h0, by rwa [Set.mem_preimage, cosetCocycle_of_mem_atEveryPrime X v h0] at hu⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses

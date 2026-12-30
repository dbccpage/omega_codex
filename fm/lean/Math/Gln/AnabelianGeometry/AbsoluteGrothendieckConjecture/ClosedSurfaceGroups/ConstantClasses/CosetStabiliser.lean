import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_module_subgroup {X : Ctx p} (M : Mod X) : IsOpen (M.V : Set X.F) := by
  have hq : IsQuotientMap X.pr := (X.pr_cont.isClosedMap).isQuotientMap X.pr_cont X.pr_surjective₅
  rw [← hq.isOpen_preimage]
  convert M.up.ex.1 using 1
  ext y
  exact (M.hV y).symm

theorem hodgeTate_restrictToOpenSubgroup₂ {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c up} (h : openActionHodgeTateData p d e act c up)
    {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (hle : G ≤ act.G) :
    openActionHodgeTateData p d e (W71.Ex.restrictToOpenSubgroup act G hG hle) c up := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun σ a ha => ?_, fun a => ?_, h3, h4, h5, fun σ hσ j a => ?_, fun σ hσ j a => ?_, h8⟩
  · by_cases hσ : σ ∈ G
    · rw [W71.Ex.restrictToOpenSubgroup_mem hσ]; exact h1 σ a ha
    · rw [W71.Ex.restrictToOpenSubgroup_not hσ]; exact ha
  · have e : (fun σ : padicInertiaSubgroup p => W71.Ex.restrictToOpenSubgroup act G hG hle σ a) = fun σ => if σ ∈ G then act σ a else a := by
      funext σ
      split_ifs with hσ
      · rw [W71.Ex.restrictToOpenSubgroup_mem hσ]
      · rw [W71.Ex.restrictToOpenSubgroup_not hσ]; rfl
    rw [e]
    refine Continuous.if (fun σ hσ => ?_) (h2 a) continuous_const
    have hc : IsClopen (G : Set (padicInertiaSubgroup p)) := ⟨G.isClosed_of_isOpen hG, hG⟩
    exact absurd (hc.frontier_eq ▸ (show σ ∈ frontier (G : Set (padicInertiaSubgroup p)) from hσ)) (Set.notMem_empty σ)
  · rw [W71.Ex.restrictToOpenSubgroup_mem (show σ ∈ G from hσ)]; exact h6 σ (hle hσ) j a
  · rw [W71.Ex.restrictToOpenSubgroup_mem (show σ ∈ G from hσ)]; exact h7 σ (hle hσ) j a

theorem ab_mul_of_isHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, SecondMomentDistributions.IsHom p V fun y => ab y i) {u v : F} (hu : u ∈ V) (hv : v ∈ V) : ab (u * v) = ab u + ab v :=
  funext fun i => (hab i).2 u hu v hv

theorem ab_inv_of_isHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, SecondMomentDistributions.IsHom p V fun y => ab y i) {u : F} (hu : u ∈ V) : ab u⁻¹ = -ab u := by
  have h1 := ab_mul_of_isHom hab V.one_mem V.one_mem
  have h2 := ab_mul_of_isHom hab (V.inv_mem hu) hu
  rw [mul_one, left_eq_add] at h1
  rw [inv_mul_cancel, h1] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

open Classical in
def inertiaCoboundary (X : Ctx p) (v : X.F) : padicInertiaSubgroup p → X.F := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem inertiaCoboundary_of_mem (X : Ctx p) (v : X.F) {τ : padicInertiaSubgroup p} (h : τ ∈ X.H0) : inertiaCoboundary X v τ = v⁻¹ * X.ρ ⟨τ, h⟩ v := by
  simp [inertiaCoboundary, h]

theorem rho_one_apply (X : Ctx p) (v : X.F) (h : (1 : padicInertiaSubgroup p) ∈ X.H0) : X.ρ ⟨1, h⟩ v = v := by
  rw [show (⟨1, h⟩ : X.H0) = 1 from rfl, map_one]
  rfl

theorem continuousOn_inertiaCoboundary (X : Ctx p) (v : X.F) : ContinuousOn (inertiaCoboundary X v) X.H0 := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (inertiaCoboundary X v) = fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
    funext τ
    simp [Set.domRestrict, inertiaCoboundary]
  rw [he]
  exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))

def cosetStabiliser (X : Ctx p) (M : Mod X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab) (v : X.F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | τ ∈ act.G ∧ ∃ h : τ ∈ X.H0, v⁻¹ * X.ρ ⟨τ, h⟩ v ∈ M.V}
  one_mem' := ⟨act.G.one_mem, X.H0.one_mem, by rw [rho_one_apply, inv_mul_cancel]; exact M.V.one_mem⟩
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

theorem isOpen_cosetStabiliser (X : Ctx p) (M : Mod X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab)
    (v : X.F) : IsOpen (cosetStabiliser X M act hP v : Set (padicInertiaSubgroup p)) := by
  have hS : IsOpen ((act.G : Set (padicInertiaSubgroup p)) ∩ ((X.H0 : Set (padicInertiaSubgroup p)) ∩ inertiaCoboundary X v ⁻¹' M.V)) :=
    act.G_open.inter ((continuousOn_inertiaCoboundary X v).isOpen_inter_preimage X.hyp.1.2.1 (isOpen_module_subgroup M))
  have h1 : inertiaCoboundary X v 1 ∈ M.V := by
    rw [inertiaCoboundary_of_mem X v X.H0.one_mem, rho_one_apply, inv_mul_cancel]; exact M.V.one_mem
  refine Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (hS.mem_nhds ⟨act.G.one_mem, X.H0.one_mem, h1⟩) ?_)
  rintro τ ⟨hG, h0, hu⟩
  exact ⟨hG, h0, by rwa [Set.mem_preimage, inertiaCoboundary_of_mem X v h0] at hu⟩

theorem cosetStabiliser_le (X : Ctx p) (M : Mod X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab)
    (v : X.F) : cosetStabiliser X M act hP v ≤ X.H0 := fun τ h => h.2.1

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce

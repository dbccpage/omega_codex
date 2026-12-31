import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Restriction

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure GmDatAtEveryPrime where
  X : CtxAtEveryPrime p
  A : ArithAtEveryPrime X
  U : Subgroup X.F
  hU : IsOpen (U : Set X.F)
  y0 : X.F
  gU : ℕ
  m : ℕ
  αU : Fin gU → U
  βU : Fin gU → U
  y : Fin (m + 1) → U
  hM : MarkSys p αU βU y
  hCO : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x U y
  v : X.F
  hv : v ∈ U
  hlast : Cyc (y (Fin.last m) : X.F) = Cyc (v * y0 * v⁻¹)
  hy0 : y0 ∈ U
  hm : 3 ≤ m
  c0 : Fin X.n
  hAt0 : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)
  e1 : Fin m
  he1 : (y e1.castSucc : X.F) ∈ Cyc (X.x c0)
  H1 : Subgroup (padicInertiaSubgroup p)
  hH1 : H1 ≤ X.H0
  ρU : H1 →* MulAut U
  hρU : ∀ (σ : H1) (u : U), ((ρU σ u : U) : X.F) = X.ρ ⟨σ, hH1 σ.2⟩ u
  hMU : MarkedGaloisHypothesesAtEveryPrime p H1 U ρU αU βU y
  hWU : OnlyWeightsZeroOne p ρU
  G2 : Subgroup (padicAbsGaloisGroup p)
  galoisSubgroup_isOpen : IsOpen (G2 : Set (padicAbsGaloisGroup p))
  galoisSubgroup_le : G2 ≤ A.G1
  mem_inertiaSubgroup_of_mem : ∀ τ : padicInertiaSubgroup p, (τ : padicAbsGaloisGroup p) ∈ G2 → τ ∈ H1
  action_mem_openSubgroup : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G2 → ∀ u ∈ U, A.ρ1 σ u ∈ U
  ye : Fin (m + 1) → Multiplicative ℤ_[p] →* U
  continuous_family₂ : ∀ e, Continuous (ye e)
  cuspParam_one : ∀ e, ye e (Multiplicative.ofAdd 1) = y e
  hkeep : ∀ e (σ : A.G1), (σ : padicAbsGaloisGroup p) ∈ G2 → ∃ w ∈ U,
    A.ρ1 σ (y e) = w * (ye e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) : X.F) * w⁻¹

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.CrossedProductTowers.GM.GmDat
variable {p}
variable (D : GmDatAtEveryPrime p)

instance cappedData_compactSpace : CompactSpace D.U :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ D.hU).isCompact

def gm_S : Set (Fin (D.m + 1)) := (Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1)))ᶜ

def gm_K : Subgroup D.U := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N D.y D.gm_S

instance gm_iN : D.gm_K.Normal := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_normal _ _

abbrev gm_Q : Type := D.U ⧸ D.gm_K

instance gm_iT2 : T2Space D.gm_Q := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_t2 _ _

instance gm_iTD : TotallyDisconnectedSpace D.gm_Q := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.instTotallyDisconnectedCuspQuotient _ _

def cappedInertiaSubgroup₂ : Subgroup (padicInertiaSubgroup p) := D.G2.comap (padicInertiaSubgroup p).subtype

theorem cappedInertiaSubgroup_le₂ : D.cappedInertiaSubgroup₂ ≤ D.H1 := fun τ hτ => D.mem_inertiaSubgroup_of_mem τ hτ

theorem isOpen_cappedInertiaSubgroup₂ : IsOpen (D.cappedInertiaSubgroup₂ : Set (padicInertiaSubgroup p)) :=
  D.galoisSubgroup_isOpen.preimage continuous_subtype_val

def restrictedInertiaAction₂ : D.cappedInertiaSubgroup₂ →* MulAut D.U := D.ρU.comp (Subgroup.inclusion D.cappedInertiaSubgroup_le₂)

theorem restrictedInertiaAction_marked_hypotheses : MarkedGaloisHypothesesAtEveryPrime p D.cappedInertiaSubgroup₂ D.U D.restrictedInertiaAction₂ D.αU D.βU D.y := marked_hypotheses_restrict_open_subgroup_atEveryPrime D.cappedInertiaSubgroup_le₂ D.ρU D.isOpen_cappedInertiaSubgroup₂ D.hMU

def gm_ρY : D.cappedInertiaSubgroup₂ →* MulAut D.gm_Q :=
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho D.restrictedInertiaAction₂ D.restrictedInertiaAction_marked_hypotheses.1.2.2.2.2.1 D.y D.restrictedInertiaAction_marked_hypotheses.2.2 D.gm_S

def gm_inc : D.G2 →* D.A.G1 := Subgroup.inclusion D.galoisSubgroup_le

theorem capped_action_mem_openSubgroup (σ : D.G2) (u : D.X.F) (hu : u ∈ D.U) : D.A.ρ1.comp D.gm_inc σ u ∈ D.U :=
  D.action_mem_openSubgroup (D.gm_inc σ) σ.2 u hu

def gm_ρG : D.G2 →* MulAut D.U := restrictActionToStableSubgroup D.U (D.A.ρ1.comp D.gm_inc) D.capped_action_mem_openSubgroup

theorem gm_ρG_apply (σ : D.G2) (u : D.U) : ((D.gm_ρG σ u : D.U) : D.X.F) = D.A.ρ1 (D.gm_inc σ) u := rfl

theorem capped_action_mem_kernel (σ : D.G2) (z : D.U) (hz : z ∈ D.gm_K) : D.gm_ρG σ z ∈ D.gm_K := by
  rw [gm_K, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem] at hz ⊢
  intro W hWo hWn hWy
  have hc : Continuous (D.gm_ρG σ) := by
    have := restrictActionToStableSubgroup_cont D.U (D.A.ρ1.comp D.gm_inc) D.capped_action_mem_openSubgroup
      (D.A.cont.comp ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
        continuous_snd))
    exact this.comp (continuous_const.prodMk continuous_id)
  refine hz (W.comap (D.gm_ρG σ).toMonoidHom) (hWo.preimage hc) (hWn.comap _) fun b hb => ?_
  obtain ⟨w, hw, hwe⟩ := D.hkeep b (D.gm_inc σ) σ.2
  show D.gm_ρG σ (D.y b) ∈ W
  have h1 : D.gm_ρG σ (D.y b) = ⟨w, hw⟩ * D.ye b (Multiplicative.ofAdd
      ((padicCyclotomicChar ((D.gm_inc σ : D.A.G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * ⟨w, hw⟩⁻¹ := by
    apply Subtype.ext
    rw [gm_ρG_apply, hwe]
    rfl
  rw [h1]
  exact hWn.conj_mem _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_e_mem (D.ye b) (D.continuous_family₂ b) W (Subgroup.isClosed_of_isOpen _ hWo)
    (by rw [D.cuspParam_one]; exact hWy b hb) _) _

def gm_ρQ : D.G2 →* MulAut D.gm_Q := quotientGroupAction D.gm_K D.gm_ρG D.capped_action_mem_kernel

open Classical in
def cappedProjection : D.X.F → D.gm_Q := fun u => if h : u ∈ D.U then ((⟨u, h⟩ : D.U) : D.gm_Q) else 1

theorem cappedProjection_coe (u : D.U) : D.cappedProjection u = (u : D.gm_Q) := by
  classical
  simp only [cappedProjection, dif_pos u.2]

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.CrossedProductTowers.GM

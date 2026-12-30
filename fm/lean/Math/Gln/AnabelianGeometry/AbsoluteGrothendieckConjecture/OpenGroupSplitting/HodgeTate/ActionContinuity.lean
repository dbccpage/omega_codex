import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem ht_int (hP : Pair p ρ V act ab) (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h) (ha : ∀ i, ‖a i‖ ≤ 1)
    (j : Fin h) : ‖act σ a j‖ ≤ 1 := by
  by_cases hσ : σ ∈ act.G
  · rw [linearEquiv_apply_eq_sum_single₃ (act σ) a j]
    simp only [← coe_openActionMatrixEntry_of_pair hP hσ]
    have e : ∑ i, a i * ((openActionMatrixEntry p act σ i j : ℤ_[p]) : ℚ_[p]) =
        ((∑ i, (show ℤ_[p] from ⟨a i, ha i⟩) * openActionMatrixEntry p act σ i j : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_sum]; rfl
    rw [e, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _
  · rw [OpenInertiaAction.fn_not act hσ]
    simpa using ha j

theorem ht_cont (hP : Pair p ρ V act ab) (hA : isJointlyContinuousAction p H0 F ρ) (a : padicRationalSpace p h) :
    Continuous fun σ : padicInertiaSubgroup p => act σ a := by
  choose w hw hwab using fun i : Fin h => hP.2.2.2.1 (Pi.single i 1)
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  by_cases hσ : σ ∈ act.G
  · refine ContinuousOn.continuousAt ?_ (act.G_open.mem_nhds hσ)
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hm : ∀ (τ : act.G) i, ρ ⟨τ, hP.1 τ.2⟩ (w i) ∈ V :=
      fun τ i => (hP.2.1 ⟨τ, hP.1 τ.2⟩ τ.2 (w i)).2 (hw i)
    have e : (act.G : Set (padicInertiaSubgroup p)).domRestrict (fun σ : padicInertiaSubgroup p => act σ a) =
        fun τ : act.G => fun j => ∑ i, a i *
          ((ab ((⟨ρ ⟨τ, hP.1 τ.2⟩ (w i), hm τ i⟩ : V) : F) j : ℤ_[p]) : ℚ_[p]) := by
      funext τ j
      change act (τ : padicInertiaSubgroup p) a j = _
      rw [linearEquiv_apply_eq_sum_single₃ (act (τ : padicInertiaSubgroup p)) a j]
      exact Finset.sum_congr rfl fun i _ => by rw [openAction_single_eq_coe hP τ.2 (hw i) (hwab i) j]
    rw [e]
    refine continuous_pi fun j => continuous_finset_sum _ fun i _ => continuous_const.mul ?_
    have hc : Continuous fun τ : act.G => (⟨ρ ⟨τ, hP.1 τ.2⟩ (w i), hm τ i⟩ : V) :=
      (hA.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).subtype_mk _
    exact continuous_subtype_val.comp ((hP.2.2.1 j).1.restrict.comp hc)
  · have hGc : IsOpen ((act.G : Set (padicInertiaSubgroup p))ᶜ) :=
      (Subgroup.isClosed_of_isOpen act.G act.G_open).isOpen_compl
    refine (continuousAt_const (y := a)).congr ?_
    exact Filter.eventually_of_mem (hGc.mem_nhds hσ) fun τ hτ => by
      show a = act τ a
      rw [OpenInertiaAction.fn_not act hτ]; rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

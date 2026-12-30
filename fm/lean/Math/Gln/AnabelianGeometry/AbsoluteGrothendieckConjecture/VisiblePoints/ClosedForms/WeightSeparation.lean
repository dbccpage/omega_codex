import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.PointFormsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem form_mem_weight_zero_of_equivariant {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ : H0 →* MulAut F} {V : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
    (hP : Pair p ρ V act ab) (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f)
    (hfe : ∀ σ ∈ act.G, ∀ a, f (act σ a) = σ • f a) :
    (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) ∈ HomsOfWeight₂ p ρ V 0 := by
  have e : (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) =
      fun v : V => f (toV p (ab v)) :=
    funext fun v => by rw [AbsoluteGrothendieck.W71.Ex.apply_eq_linearForm_single f hf, AbsoluteGrothendieck.W71.Ex.linearForm_toV_eq_form]
  have e2 : (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) =
      ht_L p V ab (fun i => f (Pi.single i 1)) := funext fun v => by
    rw [ht_L_apply, form]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (rankOneBaseCp p).ι (ab (v : F) k) = GaussFieldAbelConverse.zc p (ab (v : F) k) from AbsoluteGrothendieck.FreeProPHodgeTateWeights.padicIntToCp_eq_algebraMap p _]
    ring
  refine ⟨act.G, act.G_open, hP.1, by rw [e2]; exact ht_L_hom hP.2.2.1 _, fun σ hσ u hu => ?_⟩
  rw [e]
  have ht : toV p (ab (ρ σ (u : F))) = act σ (toV p (ab u)) :=
    funext fun i => hP.2.2.2.2 σ hσ u u.2 i
  show f (toV p (ab (ρ σ (u : F)))) = _ * (_ • f (toV p (ab u)))
  rw [ht, hfe σ hσ, zpow_zero, Units.val_one, map_one, one_mul]

theorem toV_single_one₄ (i : Fin h) : toV p (Pi.single i (1 : ℤ_[p])) = Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [toV]
  · simp [toV, hk]

theorem form_single_one₃ (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  simp [form, Pi.single_apply]

theorem eq_zero_of_linearIndependent_rows {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Fin h → ℂ_[p]) (hA : LinearIndependent ℂ_[p] A)
    (hc : Fintype.card ι = h) (v : Fin h → ℂ_[p]) (hv : ∀ r, ∑ i, A r i * v i = 0) : v = 0 := by
  by_cases h0 : h = 0
  · subst h0; exact Subsingleton.elim _ _
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs : Submodule.span ℂ_[p] (Set.range A) = ⊤ :=
    hA.span_eq_top_of_card_eq_finrank (by rw [hc, Module.finrank_fin_fun])
  funext k
  have hk : (Pi.single k 1 : Fin h → ℂ_[p]) ∈ Submodule.span ℂ_[p] (Set.range A) := hs ▸ Submodule.mem_top
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hk
  have e1 : v k = ∑ i, (Pi.single k 1 : Fin h → ℂ_[p]) i * v i := by simp [Pi.single_apply]
  rw [e1, ← hμ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, hv r, mul_zero]

end
end AbsoluteGrothendieck.W80.Clo

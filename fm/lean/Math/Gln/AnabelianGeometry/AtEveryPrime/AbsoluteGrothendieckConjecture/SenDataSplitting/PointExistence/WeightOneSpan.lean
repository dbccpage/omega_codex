import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {V : Subgroup X.F} {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {ab : X.F → Fin (d + 1 + e) → ℤ_[p]}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem form_functionalCoords_mem_weight_one₃_atEveryPrime (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up) (j : Fin (d + 1)) :
    (fun v : V => form (functionalCoords c j) (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  have hfe : ∀ a, form (functionalCoords c j) a = c j (toV p a) := fun a =>
    (apply_toV_eq_form (c j) (hHT.2.2.1 j) a).symm
  have hab : ∀ i, Continuous fun v : V => ab v i := fun i =>
    (hP.2.2.1 i).1.comp_continuous continuous_subtype_val fun v => v.2
  rw [HomsOfWeight₂, Set.mem_setOf_eq]
  refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · simp_rw [hfe]
    exact (hHT.2.2.1 j).comp (continuous_pi fun i => continuous_subtype_val.comp (hab i))
  · simp only [hfe]
    rw [← map_add]
    congr 1
    funext i
    have h := (hP.2.2.1 i).2 u u.2 v v.2
    simp only at h
    simp [toV, h]
  · simp only [hfe]
    have ht : toV p (ab (X.ρ σ (u : X.F))) = act (σ : padicInertiaSubgroup p) (toV p (ab u)) :=
      funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    rw [ht, hHT.2.2.2.2.2.1 _ hσ j, zpow_one]

theorem mem_span_functionalCoords_of_weight_one₂_atEveryPrime (hp2 : 2 ≤ p) (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up)
    (c' : Fin (d + 1 + e) → ℂ_[p]) (hc' : (fun v : V => form c' (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1) :
    c' ∈ Submodule.span ℂ_[p] (Set.range (functionalCoords c)) := by
  rw [HomsOfWeight₂, Set.mem_setOf_eq] at hc'
  obtain ⟨H, hHo, hH0, -, hE⟩ := hc'
  let Φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
    AddMonoidHom.mk' (fun a => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i)
      (fun a b => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
  have hΦc : Continuous Φ := by
    show Continuous fun a : padicRationalSpace p (d + 1 + e) => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i
    exact continuous_finsetSum _ fun i _ =>
      (AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp (continuous_apply i)).mul continuous_const
  have hΦe : ∀ i, Φ (Pi.single i 1) = c' i := fun i => by simp [Φ, Pi.single_apply]
  have hΦf : ∀ b, Φ (toV p b) = form c' b := fun b => rfl
  set μ := (linearFormMatrixInv c up).mulVec (fun i => Φ (Pi.single i 1)) with hμ
  have hG : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter act.G_open
  have hup : ∀ l, μ (Fin.natAdd (d + 1) l) = 0 := fun l =>
    AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hp2 _ 1 _ hG one_ne_zero fun σ hσ => by
      have hσ' := Subgroup.mem_inf.mp hσ
      have hw : ∀ b, Φ (act σ (toV p b)) = cyclotomicCharPow p σ 1 * σ • Φ (toV p b) := by
        intro b
        obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
        have hm : X.ρ ⟨σ, hH0 hσ'.1⟩ v ∈ V := (hP.2.1 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v).2 hv
        have ht : toV p (ab (X.ρ ⟨σ, hH0 hσ'.1⟩ v)) = act σ (toV p (ab v)) :=
          funext fun i => hP.2.2.2.2 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v hv i
        rw [← ht, hΦf, hΦf]
        exact hE ⟨σ, hH0 hσ'.1⟩ hσ'.1 ⟨v, hv⟩ hm
      have h := weight_form_coeff_relation hHT Φ hΦc σ hσ'.2 _ hw (Fin.natAdd (d + 1) l)
      rw [← hμ, cyclotomicEigenvalue, Fin.append_right, mul_one] at h
      exact h.symm
  have hc : c' = ∑ j, μ (Fin.castAdd e j) • functionalCoords c j := by
    funext i
    rw [← hΦe i, ps_expand hHT Φ hΦc, ← hμ, Fin.sum_univ_add]
    simp only [hup, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, appendedLinearForms, Fin.append_left, functionalCoords]
  rw [hc]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end

end AbsoluteGrothendieck.W71.Ex

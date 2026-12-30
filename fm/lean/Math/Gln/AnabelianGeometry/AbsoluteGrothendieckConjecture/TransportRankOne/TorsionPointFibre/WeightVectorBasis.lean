import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.OrderZeroJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Radius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_fibre_basis_weight_vectors (hp : 3 ≤ p) {d e R : ℕ} (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (hB : Bare p d e R act c up U T)
    (ζ : Fin (d + 1 + e) → ℂ_[p]) (hζ : IsPrimePowerTorsionPoint p ζ) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ l, w l ≤ 1 ∧ (T.map (evZ p ζ)).mulVec (v l) = (w l : ℂ_[p]) • v l ∧
        ∀ σ ∈ H, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l := by
  classical
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨th, u, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨N, hN⟩ := hζ
  set z : Fin (d + 1 + e) → ℂ_[p] := fun i => ζ i - 1 with hzdef
  have hz : ∀ i, (1 + z i) ^ (p ^ N) = 1 := fun i => by simp [hzdef, hN i]
  have hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p N := fun i => AbsoluteGrothendieck.SenOperatorDepthTwo.E.norm_torsion_point_le_rho p (hz i)
  have hrad : torsionPointRadius p N ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ N
  obtain ⟨hr0, -⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hT0 := hSen.2.2.1 _ hrad
  obtain ⟨κ, hκ, ev, wt, Hz, hHz, hli, hw1, hThe, hMeig, hspe⟩ :=
    exists_jet_weight_vectors hp act c up hHT H0 H1 U T n1 c' hGal hSen th u hL N z hz N hzm 0
  let val : (Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p]) ≃ₗ[ℂ_[p]] (Fin R → ℂ_[p]) :=
    { toFun := fun y r => y (r, zeroMultiIndex _)
      invFun := fun x rK => x rK.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        funext rK
        rcases rK with ⟨r, K⟩
        rw [eq_zeroMultiIndex K]
      right_inv := fun x => rfl }
  set E' : κ → Fin R → ℂ_[p] := fun t => val (ev t) with hE'
  have hli' : LinearIndependent ℂ_[p] E' := hli.map' val.toLinearMap val.ker
  have hsp : ⊤ ≤ Submodule.span ℂ_[p] (Set.range E') := by
    rintro x -
    obtain ⟨a, ha⟩ := hspe (fun r => C (x r)) (fun r => MvPowerSeries.isRestricted_C _ _)
    have hx : val (jetCoeffsAt z 0 fun r => C (x r)) = x := by
      funext r
      exact taylorCoeffAt_C_zero₃ z (x r)
    rw [← hx, ha, map_sum]
    exact Submodule.sum_mem _ fun t _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let b := Module.Basis.mk hli' hsp
  have hcard : Fintype.card κ = R := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let eq := Fintype.equivFinOfCardEq hcard
  refine ⟨Hz, b.reindex eq, fun l => wt (eq.symm l), hHz, fun l => ⟨hw1 rfl _, ?_, ?_⟩⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    funext r
    have h := congrFun (hThe (eq.symm l)) (r, zeroMultiIndex _)
    rw [jetOperator_order_zero c th z T hr0 hzm hT0] at h
    simp_rw [taylorCoeffAt_zero₂] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, hE', evZ]
    exact h
  · intro σ hσ
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    funext r
    have h := congrFun (hMeig σ hσ (eq.symm l)) (r, zeroMultiIndex _)
    rw [twistedActionJetMap_order_zero] at h
    simp_rw [taylorCoeffAt_zero₂] at h
    simp only [fib, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, hE', evZ]
    exact h

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂

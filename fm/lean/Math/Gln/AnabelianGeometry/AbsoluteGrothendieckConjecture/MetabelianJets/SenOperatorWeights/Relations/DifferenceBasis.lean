import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.DifferencesGenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FoxFormula

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem existsUnique_coset_rep_cons {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} {R m : ℕ} {b : Fin R → W}
    {q : Fin m → G} (hB : Bas p W ⊤ b q) (y : G) : ∃! k, y * (Fin.cons (α := fun _ => G) 1 q k)⁻¹ ∈ W := by
  by_cases hy : y ∈ W
  · refine ⟨0, by simpa using hy, fun k hk => ?_⟩
    induction k using Fin.cases with
    | zero => rfl
    | succ k =>
      exact absurd (W.inv_mem_iff.mp ((W.mul_mem_cancel_left hy).mp (by simpa using hk))) (hB.2.2.1 k).2
  · obtain ⟨k, hk, hu⟩ := hB.2.2.2 y trivial hy
    refine ⟨k.succ, by simpa using hk, fun l hl => ?_⟩
    induction l using Fin.cases with
    | zero => exact absurd (by simpa using hl) hy
    | succ l => rw [hu l (by simpa using hl)]

theorem exists_linearMap_on_foxDerivation_differences (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h R m : ℕ}
    {a : X.Ph → Fin h → ℤ_[p]} {b : Fin R → V.comap X.pr} {q : Fin m → X.Ph}
    (hB : Bas p (V.comap X.pr) ⊤ b q) (hab : ∀ i, IsHom p (V.comap X.pr) fun y => a y i)
    (t : Fin (m + 1) → Fin X.g × Fin 2 → padicIntMvPowerSeries p h) :
    ∃ lam : (Fin (R + m) → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h, ∀ k j,
      lam (OpenGroupFoxCalculus.foxDerivation hB.2.1 a ⊤ q (Fin.cons (α := fun _ => X.Ph) 1 q k * X.gen j) -
        OpenGroupFoxCalculus.foxDerivation hB.2.1 a ⊤ q (Fin.cons (α := fun _ => X.Ph) 1 q k)) = t k j := by
  have hs := AbsoluteGrothendieck.W72.Th.th_onto X.lift.1 (isOpen_comap_pr X hV) (W := ⊤) isOpen_univ (b0 := SenOperatorDepthTwo.surfaceBasisTop X.gen) hB
    X.lift.2.1 hab
  have hm : m + 1 = V.index := card_eq_index_of_unique_coset_rep_comap_pr X V _ (existsUnique_coset_rep_cons hB)
  have hcard : Fintype.card (Fin (m + 1) × Fin (X.g * 2)) =
      Module.finrank (padicIntMvPowerSeries p h) (Fin (R + m) → padicIntMvPowerSeries p h) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, rank_of_isFreeProPBasis_comap_pr X hV hB.2.1, ← hm]
    obtain ⟨k, hk⟩ : ∃ k, X.g = k + 2 := ⟨X.g - 2, by have := two_le_genus_of_liftData X; omega⟩
    rw [hk, show 2 * (k + 2) - 2 = 2 * k + 2 by omega]
    ring
  let B := basisOfTopLeSpanOfCardEqFinrank _ hs.ge hcard
  refine ⟨B.constr (padicIntMvPowerSeries p h) fun u => t u.1 (finProdFinEquiv.symm u.2), fun k j => ?_⟩
  have e := B.constr_basis (padicIntMvPowerSeries p h) (fun u => t u.1 (finProdFinEquiv.symm u.2)) (k, finProdFinEquiv j)
  rw [coe_basisOfTopLeSpanOfCardEqFinrank] at e
  simpa only [SenOperatorDepthTwo.surfaceBasisTop, Equiv.symm_apply_apply] using e

theorem eq_univ_of_isClosed_of_mul_gen_mem (X : SurfaceGroupLiftData p) (K : Set X.Ph) (hK : IsClosed K) (h1 : 1 ∈ K)
    (h2 : ∀ v ∈ K, ∀ j, v * X.gen j ∈ K) : K = Set.univ := by
  have := AbsoluteGrothendieck.W72.Th.th_gen X.lift.1 (V := ⊤) isOpen_univ (b := SenOperatorDepthTwo.surfaceBasisTop X.gen) X.lift.2.1
    (Subtype.val ⁻¹' K) (hK.preimage continuous_subtype_val) h1 fun v hv r => h2 v hv _
  refine Set.eq_univ_of_forall fun y => ?_
  have hy : (⟨y, trivial⟩ : (⊤ : Subgroup X.Ph)) ∈ Subtype.val ⁻¹' K := this ▸ Set.mem_univ _
  exact hy

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel

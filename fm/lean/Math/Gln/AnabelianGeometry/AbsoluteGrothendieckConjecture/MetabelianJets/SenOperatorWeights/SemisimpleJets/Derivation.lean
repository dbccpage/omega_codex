import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.Span

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_surjective_ker_eq_and_dual_span {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : Submodule K V) :
    ∃ (d : ℕ) (L : V →ₗ[K] Fin d → K), Function.Surjective L ∧ (∀ y, L y = 0 ↔ y ∈ Q) ∧
      ∀ μ : V →ₗ[K] K, (∀ y ∈ Q, μ y = 0) → ∃ l : Fin d → K, ∀ y, μ y = ∑ i, l i * L y i := by
  classical
  let L := (Module.finBasis K (V ⧸ Q)).equivFun.toLinearMap.comp Q.mkQ
  have hL : ∀ y, L y = 0 ↔ y ∈ Q := fun y => by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  have hs : Function.Surjective L := (Module.finBasis K (V ⧸ Q)).equivFun.surjective.comp Q.mkQ_surjective
  refine ⟨_, L, hs, hL, fun μ hμ => ?_⟩
  obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  refine ⟨fun i => (μ.comp g) fun j => if i = j then 1 else 0, fun y => ?_⟩
  have h0 := hμ (y - g (L y)) ((hL _).1 (by
    rw [map_sub, ← LinearMap.comp_apply L g, hg, LinearMap.id_apply, sub_self]))
  rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply μ g, LinearMap.pi_apply_eq_sum_univ] at h0
  simpa only [smul_eq_mul, mul_comm] using h0

theorem pr_surfaceGroupLiftSection (X : SurfaceGroupLiftData p) (y : X.F) : X.pr (surfaceGroupLiftSection p X y) = y := by
  have h : ∃ z, X.pr z = y := X.lift.2.2.2.1 y
  rw [surfaceGroupLiftSection, dif_pos h]
  exact h.choose_spec

theorem surfaceGroupLiftSection_mem_comap {X : SurfaceGroupLiftData p} {V : Subgroup X.F} {y : X.F} (hy : y ∈ V) : surfaceGroupLiftSection p X y ∈ V.comap X.pr := by
  rwa [Subgroup.mem_comap, pr_surfaceGroupLiftSection]

variable {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)

theorem derivation_mul_cocycle : ∀ v ∈ M.V.comap X.pr, ∀ y ∈ M.V.comap X.pr,
    M.D (v * y) = M.D v + th p (M.ab (X.pr v)) • M.D y := M.foxDerivationMatrix.1

theorem derivation_sub_mem_relationSpanModOrder_of_pr_eq (j : ℕ) {z z' : X.Ph} (hz : z ∈ M.V.comap X.pr) (hz' : z' ∈ M.V.comap X.pr)
    (e : X.pr z = X.pr z') : translatedVector hζ (M.D z) - translatedVector hζ (M.D z') ∈ relationSpanModOrder p M.toDat ζ j := by
  have h1 := derivation_mul_cocycle M z' hz' (z'⁻¹ * z) (mul_mem (inv_mem hz') hz)
  have h2 := Rel.foxDerivation_ker_pr_mem_span_relations X M.V M.V_open M.pair M.foxDerivationMatrix M.cos (z'⁻¹ * z) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [mul_inv_cancel_left] at h1
  rw [h1, translatedVector_add, add_sub_cancel_left]
  refine translatedVector_mem_relationSpanModOrder M.toDat hζ j (Submodule.smul_mem _ _ ?_)
  rwa [funext M.ρ_eq]

theorem derivation_action_sub_mem_relationSpanModOrder (j : ℕ) {σ : padicInertiaSubgroup p} (hσ : σ ∈ M.act.G) (y : M.V) :
    translatedVector hζ (M.D (surfaceGroupLiftSection p X (acW p X.ρ M.V σ y : X.F))) -
      translatedVector hζ (auxiliaryActionDatum p M.act M.U σ (M.D (surfaceGroupLiftSection p X (y : X.F)))) ∈ relationSpanModOrder p M.toDat ζ j := by
  have h0 : σ ∈ X.H0 := M.pair.1 hσ
  have h1 : X.ρ ⟨σ, h0⟩ (y : X.F) ∈ M.V := (M.pair.2.1 ⟨σ, h0⟩ hσ y).2 y.2
  have h2 : X.pr (X.ρt ⟨σ, h0⟩ (surfaceGroupLiftSection p X y)) = X.ρ ⟨σ, h0⟩ y := by
    rw [X.lift.2.2.2.2.2.2.2.1, pr_surfaceGroupLiftSection]
  have h3 : M.D (X.ρt ⟨σ, h0⟩ (surfaceGroupLiftSection p X y)) = auxiliaryActionDatum p M.act M.U σ (M.D (surfaceGroupLiftSection p X (y : X.F))) :=
    M.foxDerivationMatrix.2.2.2.2 ⟨σ, h0⟩ hσ _ (surfaceGroupLiftSection_mem_comap y.2)
  rw [← h3, acW, dif_pos ⟨h0, h1⟩]
  exact derivation_sub_mem_relationSpanModOrder_of_pr_eq M hζ j (surfaceGroupLiftSection_mem_comap h1) (by rwa [Subgroup.mem_comap, h2]) (by rw [pr_surfaceGroupLiftSection, h2])

theorem jets_spanned_by_derivation_and_relations (k : ℕ) (G : Submodule ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p])) (hQ : relationJets M.toDat ζ k ≤ G)
    (hG : ∀ y : M.V, torsionPointJetMap M.R ζ k (translatedVector hζ (M.D (surfaceGroupLiftSection p X (y : X.F)))) ∈ G) (t : Fin M.R × multiIndexDegLe M.h k → ℂ_[p]) :
    t ∈ G := by
  classical
  obtain ⟨v, rfl⟩ := torsionPointJetMap_surjective hζ k t
  have h1 : ∀ z ∈ M.V.comap X.pr, torsionPointJetMap M.R ζ k (translatedVector hζ (M.D z)) ∈ G := fun z hz => by
    have := hQ ((torsionPointJetMap_mem_relationJets_iff M.toDat hζ k).2 (derivation_sub_mem_relationSpanModOrder_of_pr_eq M hζ (k + 1) hz (surfaceGroupLiftSection_mem_comap (V := M.V) hz) (pr_surfaceGroupLiftSection X _).symm))
    rw [map_sub] at this
    simpa using add_mem this (hG ⟨X.pr z, hz⟩)
  have e : v = ∑ r, v r • translatedVector hζ (Pi.single r 1) := funext fun s => by
    simp [translatedVector, Pi.single_apply, apply_ite (iwasawaShiftRingHom hζ)]
  rw [e, map_sum]
  refine sum_mem fun r _ => torsionPointJetMap_smul_translatedVector_mem hζ k G _ (fun a => ?_) _
  obtain ⟨y, hy, rfl⟩ := M.pair.2.2.2.1 a
  have h2 := derivation_mul_cocycle M _ (surfaceGroupLiftSection_mem_comap hy) _ (M.b r).2
  have h3 : M.D (M.b r) = Pi.single r 1 := M.foxDerivationMatrix.2.1 r
  have h4 := h1 _ (mul_mem (surfaceGroupLiftSection_mem_comap hy) (M.b r).2)
  rw [h2, h3, pr_surfaceGroupLiftSection, translatedVector_add, map_add] at h4
  simpa using sub_mem h4 (h1 _ (surfaceGroupLiftSection_mem_comap hy))

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ConjugationInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.WeightOneFormsBasis

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.Tra AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_iff_conj_mem_of_isModPowerKernel_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (hV : M.IsModPowerKernel k' M'.V) {g : X.F} (hg : g ∈ M.V) (w : X.F) :
    w ∈ M'.V ↔ g * w * g⁻¹ ∈ M'.V := by
  have key : ∀ g ∈ M.V, ∀ w ∈ M'.V, g * w * g⁻¹ ∈ M'.V := fun g hg w hw => by
    obtain ⟨h1, h2⟩ := (hV w).1 hw
    refine (hV _).2 ⟨mul_mem (mul_mem hg h1) (inv_mem hg), ?_⟩
    rw [latticeMap_mul₂_atEveryPrime M (mul_mem hg h1) (inv_mem hg), latticeMap_mul₂_atEveryPrime M hg h1, latticeMap_inv_atEveryPrime M hg, add_neg_cancel_comm]
    exact h2
  refine ⟨key g hg w, fun h => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ h
  rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at this

theorem conj_symmetry_preserves_proj_and_char_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (ψ : AddChar M'.B ℂ_[p])
    (hinv : ∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) (y : SymAtEveryPrime M' M') {g : X.F}
    (hg : g ∈ M.V) (hy : y.Conj g) (a : M'.B) : π (y.q a) = π a ∧ ψ (y.q a) = ψ a := by
  obtain ⟨w, hw, rfl⟩ := latticeMap_surjective_atEveryPrime M' a
  have h1 := ((hV w).1 hw).1
  rw [← y.hq w hw, hy.2 w hw, hinv g hg w hw, ← hπ _ ((mem_iff_conj_mem_of_isModPowerKernel_atEveryPrime hV hg w).1 hw), ← hπ w hw,
    latticeMap_mul₂_atEveryPrime M (mul_mem hg h1) (inv_mem hg), latticeMap_mul₂_atEveryPrime M hg h1, latticeMap_inv_atEveryPrime M hg, add_neg_cancel_comm]
  exact ⟨rfl, rfl⟩

theorem onZ_th_eq_expSeries_atEveryPrime (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (a : M'.B) :
    onZ z.G.io (fun a => z.β (π a)) (th p a) = es (z.β (π a)) :=
  (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.1 a

theorem hol_translateRestrictionHom_atEveryPrime (hFun : FunAuxiliaryStatement p) (hS : TorsionTranslationRingHom p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (π : M'.B →ₗ[ℤ_[p]] M.B) {ζ : Fin M'.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (f : padicIntMvPowerSeries p M'.h) :
    Hol (fun a => z.β (π a)) (translateRestrictionHom hS z.G.io (fun a => z.β (π a)) ζ hζ f) :=
  ((hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.2 _
      (((hS _).2.2.2.2.2 ζ hζ).1 _ ((hS _).1 f)).1).1

theorem exists_extended_forms_beta_eq_pullback_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    ∃ (z' : PtAtEveryPrime M') (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (act : _) (c : _) (up : _) (U : _),
      DataAtEveryPrime p M' act c up U ∧ (∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a)) ∧
      (∀ l a, c l (toV p a) = form (z'.c l) a) ∧
      beta p z.G.io (Function.extend ι z.G.θ 0) c = fun a => z.β (π a) := by
  obtain ⟨c', ι, hwt, hind, hcι⟩ := pt_forms_atEveryPrime hEx z k' π hV hπ
  let z' : PtAtEveryPrime M' := ⟨c', hwt, hind, (hEx.2.1 (M'.d + 1)).some⟩
  obtain ⟨act, c, up, U, h1, h2, h3, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').2
  have hι : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a) := fun j a => by
    show form (c' (ι j)) a = _
    rw [hcι, form_pullbackFormCoords]
  refine ⟨z', ι, act, c, up, U, ⟨h1, h2, h3⟩, hι, hc, funext fun a => ?_⟩
  rw [beta, sum_extend_mul₂]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, hι]

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂

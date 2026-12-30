import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.TwistingClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.CentralElements

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Pair

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_eq_zero_of_centralizes_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) {κ : X.F} (hκ : κ ∈ M.V)
    (hc : ∀ w ∈ M'.V, κ * w = w * κ) : M.ab κ = 0 := by
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M'.ex
  have h1 := latticeMap_pow_atEveryPrime M hκ (p ^ k')
  have hm : κ ^ p ^ k' ∈ M'.V := (hV _).2 ⟨pow_mem hκ _, fun i => by
    rw [h1, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _⟩
  have h2 := ab_eq_zero_of_central₃_atEveryPrime M' act hP U hFx ((hEx.2.2.2 X).2.2 M').1 hm fun w hw =>
    (Commute.pow_left (hc w hw) _).eq
  rw [hπ _ hm, h2, map_zero] at h1
  have hq : ((p ^ k' : ℕ) : ℤ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact (smul_eq_zero.1 h1.symm).resolve_left hq

theorem u_ab_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (y : SymAtEveryPrime M' M') {g : X.F} (hg : g ∈ M.V)
    (hy : y.Conj g) (τ τ1 : X.H0) (hu : y.u τ ∈ M'.V)
    (h1 : ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹)
    (h2 : ∀ v ∈ M'.V, X.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹))
    (hk : ∀ v, X.ρ τ v ∈ M'.V ↔ v ∈ M'.V) (hρ : X.ρ τ g ∈ M.V) :
    M.ab (y.u τ) = M.ab (X.ρ τ g) - M.ab g := by
  have e : τ1 = τ := Subtype.ext (Subtype.ext (by rw [h1, hy.1, one_mul, inv_one, mul_one]))
  rw [e] at h2
  have huV : y.u τ ∈ M.V := ((hV _).1 hu).1
  have hκ : (g * y.u τ)⁻¹ * X.ρ τ g ∈ M.V := mul_mem (inv_mem (mul_mem hg huV)) hρ
  have h3 := ab_eq_zero_of_centralizes_atEveryPrime hEx π hV hπ hκ fun w hw => by
    obtain ⟨v, rfl⟩ := (X.ρ τ).surjective w
    have hv := (hk v).1 hw
    have h4 := h2 v hv
    rw [hy.2 v hv, hy.2 _ (mul_mem (mul_mem hu hw) (inv_mem hu)), map_mul, map_mul, map_inv] at h4
    calc (g * y.u τ)⁻¹ * X.ρ τ g * X.ρ τ v
        = (g * y.u τ)⁻¹ * (X.ρ τ g * X.ρ τ v * (X.ρ τ g)⁻¹) * X.ρ τ g := by group
      _ = _ := by rw [h4]; group
  rw [latticeMap_mul₂_atEveryPrime M (inv_mem (mul_mem hg huV)) hρ, latticeMap_inv_atEveryPrime M (mul_mem hg huV), latticeMap_mul₂_atEveryPrime M hg huV] at h3
  linear_combination (exp := 1) -h3

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂

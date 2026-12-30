import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.SenMatrixFixed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Cocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.Recovery
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.CuspDerivativeWeight

namespace AbsoluteGrothendieck.W83.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MvPowerSeries Matrix Topology Filter Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem w1_cusp_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {y : X.F} (hy : y ∈ M.V) (hc : y ∈ Cusp X.x) :
    M.T.map (constantCoeff (σ := Fin M.h) (R := ℂ_[p])) *ᵥ w1_eps_atEveryPrime M y = w1_eps_atEveryPrime M y := by
  classical
  obtain ⟨c, t, hyc⟩ := hc
  have hVo := M.ex.1
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V hVo
  have hidx : M.V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hex : ∃ n : ℕ, 0 < n ∧ (t * X.x c * t⁻¹) ^ n ∈ M.V := by
    obtain ⟨n, h1, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx (t * X.x c * t⁻¹)
    exact ⟨n, h1, h2⟩
  obtain ⟨hn, hxn⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 0 < m → m < Nat.find hex → (t * X.x c * t⁻¹) ^ m ∉ M.V :=
    fun m h0 hm h => Nat.find_min hex hm ⟨h0, h⟩
  have hcy := OrthogonalProcyclicFiniteness₂.cyc_pow_eq_cyc_inf hVo hn hxn hmin
  generalize (t * X.x c * t⁻¹) ^ Nat.find hex = y0 at hxn hcy
  obtain ⟨-, -, act, cc, up, U, ⟨hG0, hkeep, -, -, -⟩, ⟨-, -, -, -, hD5⟩, hB⟩ := M.ex
  obtain ⟨e, H, hec, he1, hH, hHle, hcon, -⟩ := TowerFormsPoints.KY.weightOne_cocycle_at_cusp_atEveryPrime h.w X c t y0 M.V M.V act.G hcy hVo le_rfl
    hxn hVo act.G_open hG0 hkeep
  have hm : ∀ b, e (ofAdd b) ∈ M.V := fun b => by
    have h1 := CuspGroups₂.padicInt_hom_mem_cyc p e hec (ofAdd b)
    rw [he1, hcy] at h1
    exact h1.2
  have he := constant_term_padic_power_eq_smul_atEveryPrime M e hec (he1 ▸ hxn)
  rw [he1] at he
  have hv : ∀ σ ∈ H, (constantTermMatrix (U σ) *ᵥ fun r => σ • w1_eps_atEveryPrime M y0 r) =
      GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ (1 : ℕ) • w1_eps_atEveryPrime M y0 := by
    intro σ hσ
    have hσG := hHle hσ
    obtain ⟨c', hc'V, hcj⟩ := hcon ⟨σ, hG0 hσG⟩ hσ
    have e1 : w1_eps_atEveryPrime M (X.ρ ⟨σ, hG0 hσG⟩ y0) = constantTermMatrix (U σ) *ᵥ fun r => σ • w1_eps_atEveryPrime M y0 r := by
      funext r
      have h1 := congrFun (hD5 ⟨σ, hG0 hσG⟩ hσG y0 hxn) r
      show GaussFieldAbelConverse.zc p (constantCoeff (M.D (X.ρ ⟨σ, hG0 hσG⟩ y0) r)) = _
      rw [h1]
      simp only [w1_eps_atEveryPrime, inertia_smul_zc₂]
      exact constantCoeff_mulVec_substAction act σ (U σ) (M.D y0) r
    rw [← e1, hcj, w1_eps_mul_atEveryPrime M (M.V.mul_mem hc'V (hm _)) (M.V.inv_mem hc'V), w1_eps_mul_atEveryPrime M hc'V (hm _),
      he, pow_one]
    have h0 : w1_eps_atEveryPrime M c' + w1_eps_atEveryPrime M c'⁻¹ = 0 := by
      rw [← w1_eps_mul_atEveryPrime M hc'V (M.V.inv_mem hc'V), mul_inv_cancel, w1_eps_one_atEveryPrime]
    calc w1_eps_atEveryPrime M c' + GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) • w1_eps_atEveryPrime M y0 + w1_eps_atEveryPrime M c'⁻¹
        = (w1_eps_atEveryPrime M c' + w1_eps_atEveryPrime M c'⁻¹) + GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) • w1_eps_atEveryPrime M y0 := by abel
      _ = _ := by rw [h0, zero_add]
  have hT := senOperator_origin_on_eigenvector_atEveryPrime (two_le_prime_of_context_atEveryPrime₃ X) h.jet hB H hH (w1_eps_atEveryPrime M y0) 1 hv
  rw [Nat.cast_one, one_smul] at hT
  have hy1 : y ∈ Cyc (1 * e (ofAdd 1) * 1⁻¹) := by
    rw [one_mul, inv_one, mul_one, he1, hcy]
    exact ⟨hyc, hy⟩
  obtain ⟨a, ha⟩ := CuspWeights.cyc_range p e hec 1 y hy1
  rw [one_mul, inv_one, mul_one] at ha
  rw [ha, he, Matrix.mulVec_smul, hT]

end

end AbsoluteGrothendieck.W83.Du

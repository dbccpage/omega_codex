import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Chain
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements


namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def isLevelChain₃AtEveryPrime (X : CtxAtEveryPrime p) (M : ℕ → ModAtEveryPrime X) (k : ℕ → ℕ) : Prop :=
  ∀ j, (M j).IsFull ∧ (∃ z : PtAtEveryPrime (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V

theorem levelChain_add_le_atEveryPrime {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₃AtEveryPrime p X M k) (j m : ℕ) :
    (M (j + m)).V ≤ (M j).V := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact fun v hv => ih (((hM (j + m)).2.2.2 v).1 hv).1

theorem levelChain_pow_dvd_ab_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₃AtEveryPrime p X M k)
    (m : ℕ) : ∀ j, ∀ v ∈ (M (j + m)).V, ∀ i, (p : ℤ_[p]) ^ m ∣ (M j).ab v i := by
  induction m with
  | zero => intro j v _ i; simp
  | succ m ih =>
    intro j v hv i
    have hv' : v ∈ (M (j + 1 + m)).V := by rwa [show j + 1 + m = j + (m + 1) by omega]
    choose a ha using ih (j + 1) v hv'
    obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := (M (j + 1)).ex
    obtain ⟨w, hw, hwa⟩ := hP.2.2.2.1 a
    have hle : (M (j + 1)).V ≤ (M j).V := fun u hu => (((hM j).2.2.2 u).1 hu).1
    obtain ⟨π, hπ⟩ := ((hE.2.2.2 X).2.2 (M j)).2.2.2.1 (M (j + 1)) hle (hM (j + 1)).1
    have hvj : v ∈ (M (j + 1)).V := levelChain_add_le_atEveryPrime hM (j + 1) m hv'
    have e1 : (M (j + 1)).ab v = (p : ℤ_[p]) ^ m • (M (j + 1)).ab w := by
      funext i'
      rw [Pi.smul_apply, smul_eq_mul, hwa]
      exact ha i'
    have e2 : (M j).ab v = (p : ℤ_[p]) ^ m • (M j).ab w := by
      rw [hπ v hvj, e1, map_smul, ← hπ w hw]
    have hw1 : (p : ℤ_[p]) ∣ (M j).ab w i :=
      (dvd_pow_self _ (by have := (hM j).2.2.1; omega)).trans ((((hM j).2.2.2 w).1 hw).2 i)
    rw [e2, Pi.smul_apply, smul_eq_mul, pow_succ]
    exact mul_dvd_mul_left _ hw1

theorem levelChain_ab_eq_zero_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₃AtEveryPrime p X M k)
    {y : X.F} (hy : ∀ j, y ∈ (M j).V) (j : ℕ) : (M j).ab y = 0 := by
  funext i
  exact padicInt_eq_zero_of_forall_pow_dvd _ fun m => levelChain_pow_dvd_ab_atEveryPrime hE hM m j y (hy (j + m)) i

theorem levelChain_hom_eq_zero_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) (hS : NoUniversalUnramifiedNormAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ}
    (hM : isLevelChain₃AtEveryPrime p X M k) {y : X.F} (hy : ∀ j, y ∈ (M j).V) (j : ℕ) (l : X.F → ℤ_[p])
    (hl : IsHom p (M j).V l) : l y = 0 := by
  obtain ⟨z, hz⟩ := (hM j).2.1
  refine hS X (M j) z (hM j).1 hz y ?_ 0 (M j).V (fun v => by simp) l hl
  intro kk W hW
  have hyW : y ∈ W := (hW y).2 ⟨hy j, fun i => by rw [levelChain_ab_eq_zero_atEveryPrime hE hM hy j]; exact dvd_zero _⟩
  refine ⟨hyW, fun φ hφ => ?_⟩
  have hsub : (M (j + kk)).V ≤ W := fun v hv => (hW v).2 ⟨levelChain_add_le_atEveryPrime hM j kk hv, levelChain_pow_dvd_ab_atEveryPrime hE hM kk j v hv⟩
  have h0 := ((hM (j + kk)).1 ⟨y, hy (j + kk)⟩).1 (levelChain_ab_eq_zero_atEveryPrime hE hM hy (j + kk))
  exact h0 _ (restrict_mem_weightHom_of_le X.ρ hsub 1 φ hφ)

end AbsoluteGrothendieck.TransportRankOne.Cof

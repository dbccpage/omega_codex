import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.KernelSpaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_beta_eq_zero₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem tors_of_pow_prime_pow_eq_one₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hC : ClassesOfPointAtEveryPrime p) {k : ℕ} {ψ : AddChar M.B z.G.CC}
    (h : ∀ a, ψ a ^ p ^ k = 1) : Tors z.β ψ :=
  ⟨⟨k, h⟩, fun a ha => by rw [eq_zero_of_beta_eq_zero₂_atEveryPrime z hC ha]; simp⟩

theorem antitone_JK₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Antitone fun k => z.CuspValuedAtTorsionSections k x := by
  intro k l hkl
  refine Submodule.span_mono fun w hw => ⟨hw.1, fun ψ hψ => hw.2 ψ fun a => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add, pow_mul, hψ, one_pow]

theorem mem_K_and_val_mem_Cv_of_mem_JK_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (k : ℕ)
    {w : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hw : w ∈ z.CuspValuedAtTorsionSections k x) :
    w ∈ z.K x ∧ ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) → (fun r => val z.β ψ (w r)) ∈ z.Cv ψ := by
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  have hH : ∀ v ∈ z.K x, ∀ r, Hol z.β (v r) := fun v hv => (((hc.2.2.2.2.2.2.1 x).2.1 v).mp hv).1.1
  have hCc : ∀ c : z.G.CC, Hol z.β (PowerSeries.C c) := fun c r _ =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [PtAtEveryPrime.β, form, AbsoluteGrothendieck.L0.expSeries_zero₅], fun _ _ => convergent_C r c⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun ψ hψ => by
      have h0 : val z.β ψ 0 = 0 := by simpa using (hf.2.1 ψ (tors_of_pow_prime_pow_eq_one₂_atEveryPrime z hC hψ)).2.2.2.1 0
      simp only [Pi.zero_apply, h0]
      exact zero_mem _⟩
  | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, fun ψ hψ => by
      simp only [Pi.add_apply, fun r => ((hf.2.1 ψ (tors_of_pow_prime_pow_eq_one₂_atEveryPrime z hC hψ)).2.2.1 _ _ (hH a ha.1 r) (hH b hb.1 r)).1]
      exact add_mem (ha.2 ψ hψ) (hb.2 ψ hψ)⟩
  | smul c a _ ha => exact ⟨Submodule.smul_mem _ _ ha.1, fun ψ hψ => by
      simp only [Pi.smul_apply, PowerSeries.smul_eq_C_mul, (hf.2.1 ψ (tors_of_pow_prime_pow_eq_one₂_atEveryPrime z hC hψ)).2.2.2.1,
        fun r => ((hf.2.1 ψ (tors_of_pow_prime_pow_eq_one₂_atEveryPrime z hC hψ)).2.2.1 _ _ (hCc c) (hH a ha.1 r)).2]
      exact Submodule.smul_mem _ c (ha.2 ψ hψ)⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses

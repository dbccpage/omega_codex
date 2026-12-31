import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem leafRadius_eq_iterate_zero_atEveryPrime (n : ℕ) : rd p Z.R Z.δ n 0 = pr p n (rd p Z.R Z.δ 0 0) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]
  · simp [rd, pr]; ring

theorem leafRadius_succ_atEveryPrime (n : ℕ) : pr p 1 (rd p Z.R Z.δ n 0) = rd p Z.R Z.δ (n + 1) 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]; ring
  · simp [rd, pr]; ring

theorem m0_gen_atEveryPrime (n : ℕ) : Gen Z.β (rd p Z.R Z.δ n 0) := leafRadius_eq_iterate_zero_atEveryPrime Z n ▸ Z.gen n

theorem m0_Lin_atEveryPrime : Lin Z.G.io Z.β := ⟨Z.G.io_norm, fun i => ⟨((m0_hT_atEveryPrime Z).2.2 i).1, m0_lin_atEveryPrime Z i⟩⟩

theorem m0_R_pos_atEveryPrime : 0 < Z.R := by simpa [rd] using (m0_gen_atEveryPrime Z 0 0).1

abbrev m0_ν_atEveryPrime (n : ℕ) : PS m Z.G.CC → ℝ := Z.Q0.nu (rd p Z.R Z.δ n 0)

theorem m0_ν_Φ_atEveryPrime (n : ℕ) (g : padicIntMvPowerSeries p Z.M.h) : m0_ν_atEveryPrime Z n (m0_Φ_atEveryPrime Z g) ≤ 1 := by
  have h := Z.Q0.up _ (m0_gen_atEveryPrime Z n) _ 1 zero_le_one (hle_leafRestriction_zA_one Z.G.io_norm (m0_lin_atEveryPrime Z) (fun i => (m0_gen_atEveryPrime Z n i).1) g)
  rw [m0_Φ_apply_atEveryPrime]
  exact polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => by rw [finsupp_prod_pow_eq_prod]; exact h.2 t
variable (hNu : CoordinateNormProperties p)
include hNu

theorem isMultiplicativeSpectralNorm_levelZero_atEveryPrime (n : ℕ) : IsMultiplicativeSpectralNorm Z.β (rd p Z.R Z.δ n 0) (m0_ν_atEveryPrime Z n) :=
  (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin_atEveryPrime Z) (m0_gen_atEveryPrime Z n)).2.2.2.2 _ Z.β (fun _ x => ⟨x, rfl⟩) (m0_lin_atEveryPrime Z)

theorem m0_ν_nn_atEveryPrime (n : ℕ) {f : PS m Z.G.CC} (hf : f ∈ m0_S_atEveryPrime Z) : 0 ≤ m0_ν_atEveryPrime Z n f :=
  ((isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).1 f (hf _ (m0_gen_atEveryPrime Z n))).1

theorem m0_ν_mul_atEveryPrime (n : ℕ) {f g : PS m Z.G.CC} (hf : f ∈ m0_S_atEveryPrime Z) (hg : g ∈ m0_S_atEveryPrime Z) :
    m0_ν_atEveryPrime Z n (f * g) = m0_ν_atEveryPrime Z n f * m0_ν_atEveryPrime Z n g :=
  (((isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).1 f (hf _ (m0_gen_atEveryPrime Z n))).2 g (hg _ (m0_gen_atEveryPrime Z n))).1

theorem m0_ν_sum_atEveryPrime (n : ℕ) {ι : Type} (s : Finset ι) (F : ι → PS m Z.G.CC) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ∈ s, F j ∈ m0_S_atEveryPrime Z ∧ m0_ν_atEveryPrime Z n (F j) ≤ K) : m0_ν_atEveryPrime Z n (∑ j ∈ s, F j) ≤ K :=
  (Finset.sum_induction F (fun f => f ∈ m0_S_atEveryPrime Z ∧ m0_ν_atEveryPrime Z n f ≤ K)
    (fun f g hf hg => ⟨add_mem hf.1 hg.1,
      (((isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).1 f (hf.1 _ (m0_gen_atEveryPrime Z n))).2 g (hg.1 _ (m0_gen_atEveryPrime Z n))).2.trans (max_le hf.2 hg.2)⟩)
    ⟨zero_mem _, (isMultiplicativeSpectralNorm_levelZero_atEveryPrime Z hNu n).2.1 0 K hK ⟨∅, fun _ => 0, by simp, by simp, by simp⟩⟩ hF).2

theorem m0_ν_s_atEveryPrime (n : ℕ) : (p : ℝ) ^ n * Z.R ≤ m0_ν_atEveryPrime Z n (MvPowerSeries.X 0) := by
  have hX := (gaussLe_X (CC := Z.G.CC) (m0_Gen_nn (m0_gen_atEveryPrime Z n)) 0).1
  rw [m0_ν_atEveryPrime, (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin_atEveryPrime Z) (m0_gen_atEveryPrime Z n)).1 _ hX]
  have := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single 0 1)
  rw [finsupp_prod_pow_eq_prod, prod_pow_finsupp_single] at this
  simpa [rd] using this

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

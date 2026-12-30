import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.RestrictionNorm.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.PartialDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

theorem leafRadius_eq_iterate_zero (n : ℕ) : rd p Z.R Z.δ n 0 = pr p n (rd p Z.R Z.δ 0 0) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]
  · simp [rd, pr]; ring
theorem leafRadius_succ (n : ℕ) : pr p 1 (rd p Z.R Z.δ n 0) = rd p Z.R Z.δ (n + 1) 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, pr]; ring
  · simp [rd, pr]; ring
theorem m0_gen (n : ℕ) : Gen Z.β (rd p Z.R Z.δ n 0) := leafRadius_eq_iterate_zero Z n ▸ Z.gen n
theorem m0_Lin : Lin Z.G.io Z.β := ⟨Z.G.io_norm, fun i => ⟨((m0_hT Z).2.2 i).1, m0_lin Z i⟩⟩
theorem m0_R_pos : 0 < Z.R := by simpa [rd] using (m0_gen Z 0 0).1

abbrev m0_ν (n : ℕ) : PS m Z.G.CC → ℝ := Z.Q0.nu (rd p Z.R Z.δ n 0)

theorem m0_ν_Φ (n : ℕ) (g : padicIntMvPowerSeries p Z.M.h) : m0_ν Z n (m0_Φ Z g) ≤ 1 := by
  have h := Z.Q0.up _ (m0_gen Z n) _ 1 zero_le_one (hle_leafRestriction_zA_one Z.G.io_norm (m0_lin Z) (fun i => (m0_gen Z n i).1) g)
  rw [m0_Φ_apply]
  exact polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => by rw [finsupp_prod_pow_eq_prod]; exact h.2 t

variable (hNu : CoordinateNormProperties p)
include hNu

theorem isMultiplicativeSpectralNorm_levelZero (n : ℕ) : IsMultiplicativeSpectralNorm Z.β (rd p Z.R Z.δ n 0) (m0_ν Z n) :=
  (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).2.2.2.2 _ Z.β (fun _ x => ⟨x, rfl⟩) (m0_lin Z)
theorem m0_ν_nn (n : ℕ) {f : PS m Z.G.CC} (hf : f ∈ m0_S Z) : 0 ≤ m0_ν Z n f :=
  ((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf _ (m0_gen Z n))).1
theorem m0_ν_mul (n : ℕ) {f g : PS m Z.G.CC} (hf : f ∈ m0_S Z) (hg : g ∈ m0_S Z) :
    m0_ν Z n (f * g) = m0_ν Z n f * m0_ν Z n g :=
  (((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf _ (m0_gen Z n))).2 g (hg _ (m0_gen Z n))).1
theorem m0_ν_sum (n : ℕ) {ι : Type} (s : Finset ι) (F : ι → PS m Z.G.CC) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ∈ s, F j ∈ m0_S Z ∧ m0_ν Z n (F j) ≤ K) : m0_ν Z n (∑ j ∈ s, F j) ≤ K :=
  (Finset.sum_induction F (fun f => f ∈ m0_S Z ∧ m0_ν Z n f ≤ K)
    (fun f g hf hg => ⟨add_mem hf.1 hg.1,
      (((isMultiplicativeSpectralNorm_levelZero Z hNu n).1 f (hf.1 _ (m0_gen Z n))).2 g (hg.1 _ (m0_gen Z n))).2.trans (max_le hf.2 hg.2)⟩)
    ⟨zero_mem _, (isMultiplicativeSpectralNorm_levelZero Z hNu n).2.1 0 K hK ⟨∅, fun _ => 0, by simp, by simp, by simp⟩⟩ hF).2

theorem m0_ν_s (n : ℕ) : (p : ℝ) ^ n * Z.R ≤ m0_ν Z n (MvPowerSeries.X 0) := by
  have hX := (gaussLe_X (CC := Z.G.CC) (m0_Gen_nn (m0_gen Z n)) 0).1
  rw [m0_ν, (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).1 _ hX]
  have := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single 0 1)
  rw [finsupp_prod_pow_eq_prod, prod_pow_finsupp_single] at this
  simpa [rd] using this

theorem m0_ν_D_succ (n : ℕ) : m0_ν Z n (m0_X Z).D ≤ m0_ν Z (n + 1) (m0_X Z).D := by
  have h := ((hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).2.1 (leafRadius_succ Z n ▸ m0_gen Z (n + 1)) _
    (holomorphic_of_mem_genericCharacterSums (m0_D_mem Z) (m0_gen Z n))).2.1
  have e2 : (m0_X Z).D = br Z.β (Z.M.δ Z.r0) - 1 := m0_d_eq Z _
  have e3 : m0_Φ Z (th p (Z.M.δ Z.r0)) = br Z.β (Z.M.δ Z.r0) :=
    (m0_Φ_apply Z _).trans (tan_th Z.M (m0_hT Z) _)
  have e : sc p 1 (m0_X Z).D = m0_Φ Z (∑ k ∈ Finset.range p, th p (Z.M.δ Z.r0) ^ k) * (m0_X Z).D := by
    simp only [map_sum, map_pow, e3]
    rw [e2, geom_sum_mul, sc, ← seriesTwistRingHom_apply, map_sub, map_one, seriesTwistRingHom_apply, br, twist_expSeries, ← expSeries_nsmul]
    congr 2
    funext i
    simp
  rw [leafRadius_succ, e] at h
  rw [m0_ν, ← h]
  exact (m0_ν_mul Z hNu (n + 1) (m0_Φ_mem Z _) (m0_D_mem Z)).trans_le
    (mul_le_of_le_one_left (m0_ν_nn Z hNu _ (m0_D_mem Z)) (m0_ν_Φ Z _ _))

theorem m0_ν_D : ∃ c, 0 < c ∧ ∀ n, c ≤ m0_ν Z n (m0_X Z).D := by
  refine ⟨m0_ν Z 0 (m0_X Z).D, lt_of_le_of_ne (m0_ν_nn Z hNu 0 (m0_D_mem Z)) fun h0 => m0_D_ne Z ?_,
    fun n => monotone_nat_of_le_succ (m0_ν_D_succ Z hNu) (Nat.zero_le n)⟩
  obtain ⟨C, hC⟩ := (isMultiplicativeSpectralNorm_levelZero Z hNu 0).2.2
  obtain ⟨T, g, -, e, hg⟩ := hC _ (m0_D_mem Z _ (m0_gen Z 0))
  rw [← h0, mul_zero] at hg
  rw [e]
  exact Finset.sum_eq_zero fun a ha => by
    rw [eq_zero_of_Le (fun i => (m0_gen Z 0 i).1) le_rfl (hg a ha), mul_zero]

theorem m0_ν_T : ∃ C, 0 ≤ C ∧ ∀ n i j, m0_ν Z n (m0_T Z i j) ≤ C * (p : ℝ) ^ n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n1, c', hT⟩ := Z.M.T_bd
  obtain ⟨B, hB0, hB⟩ := exists_norm_linearForm_le Z.G.io_norm (m0_lin Z)
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (Z.R * B) hp
  have hR := m0_R_pos Z
  refine ⟨(p : ℝ) ^ (((k0 + n1 + 1 : ℕ) : ℝ) + c'), by positivity, fun n i j => ?_⟩
  have hY : ∀ l, m0_ν Z n (basisExpSubOne Z.β l) ≤ torsionPointRadius p (n + k0 + n1 + 1) := fun l => by
    refine (hNu _ Z.G.io m _ Z.β Z.Q0 _ (m0_Lin Z) (m0_gen Z n)).2.2.2.1 (fun _ => Pi.single l 1) _ fun i => ?_
    have h1 : rd p Z.R Z.δ n 0 i ≤ (p : ℝ) ^ n * Z.R := by
      refine Fin.cases le_rfl (fun i => ?_) i
      simpa [rd] using mul_le_of_le_one_left (by positivity : 0 ≤ (p : ℝ) ^ n * Z.R) (Z.δ_le i)
    calc _ ≤ (p : ℝ) ^ n * Z.R * B := mul_le_mul h1 (hB _ _) (norm_nonneg _) (by positivity)
      _ ≤ (p : ℝ) ^ n * (p : ℝ) ^ k0 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk0.le (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hp.le (by omega)
  refine (LeafRestrictionNorm.nu_leaf_restriction_le_polyradiusGaussNorm Z.Q0 Z.G.io_norm (m0_lin Z) (m0_gen Z n) _
    (Z.M.T_hol _ (MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ _) i j) hY).trans ((hT _ (by omega) i j).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
  congr 1
  push_cast
  ring

theorem m0_bound : ∃ la : ℝ, ∀ n i j, Z.Q0.nu (rd p Z.R Z.δ n 0) ((m0_W Z).A i j) ≤
    la * Z.Q0.nu (rd p Z.R Z.δ n 0) Z.q ^ (m0_W Z).N := by
  obtain ⟨c, hc, hD⟩ := m0_ν_D Z hNu
  obtain ⟨C, hC, hT⟩ := m0_ν_T Z hNu
  have hR := m0_R_pos Z
  refine ⟨C / (Z.R * c), fun n i j => ?_⟩
  have hX : (MvPowerSeries.X 0 : PS m Z.G.CC) ∈ m0_S Z := X_mem_genericCharacterSums (m0_add Z) (Set.mem_univ _) 0
  have e : (m0_W Z).A i j = Z.q * m0_G Z * ∑ l, m0_Φ Z (-(iwasawaAlgebraRelationData Z.M Z.r0).P i l) * m0_T Z j l := by
    show -(Z.q * m0_G Z) * ((m0_X Z).P * (m0_T Z)ᵀ) i j = _
    simp only [m0_X, vectorRelationData.map_P, mul_apply, map_apply, transpose_apply, map_neg, neg_mul, Finset.sum_neg_distrib,
      mul_neg]
  have h1 := m0_ν_sum Z hNu n Finset.univ (fun l => m0_Φ Z (-(iwasawaAlgebraRelationData Z.M Z.r0).P i l) * m0_T Z j l)
    (K := C * (p : ℝ) ^ n) (by positivity) fun l _ => ⟨mul_mem (m0_Φ_mem Z _) (m0_T_mem Z j l), by
      rw [m0_ν_mul Z hNu n (m0_Φ_mem Z _) (m0_T_mem Z j l)]
      exact (mul_le_of_le_one_left (m0_ν_nn Z hNu n (m0_T_mem Z j l)) (m0_ν_Φ Z n _)).trans (hT n j l)⟩
  have hq : m0_ν Z n Z.q = m0_ν Z n (MvPowerSeries.X 0) * m0_ν Z n (m0_G Z) * m0_ν Z n (m0_X Z).D := by
    rw [m0_q_eq, m0_ν_mul Z hNu n (m0_c_mem Z) (m0_D_mem Z), m0_c, m0_ν_mul Z hNu n hX (m0_G_mem Z)]
  have hq0 := m0_ν_nn Z hNu n (m0_q_mem Z)
  have hG0 := m0_ν_nn Z hNu n (m0_G_mem Z)
  have h2 : (p : ℝ) ^ n * Z.R * m0_ν Z n (m0_G Z) * c ≤ m0_ν Z n Z.q := by
    rw [hq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (m0_ν_s Z hNu n) hG0) (hD n) hc.le
      (mul_nonneg (m0_ν_nn Z hNu n hX) hG0)
  show m0_ν Z n _ ≤ _ * m0_ν Z n Z.q ^ 2
  rw [e, m0_ν_mul Z hNu n (mul_mem (m0_q_mem Z) (m0_G_mem Z))
    (sum_mem fun l _ => mul_mem (m0_Φ_mem Z _) (m0_T_mem Z j l)), m0_ν_mul Z hNu n (m0_q_mem Z) (m0_G_mem Z)]
  calc _ ≤ m0_ν Z n Z.q * m0_ν Z n (m0_G Z) * (C * (p : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / (Z.R * c) * (m0_ν Z n Z.q * ((p : ℝ) ^ n * Z.R * m0_ν Z n (m0_G Z) * c)) := by field_simp
    _ ≤ _ := by rw [sq]; gcongr

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

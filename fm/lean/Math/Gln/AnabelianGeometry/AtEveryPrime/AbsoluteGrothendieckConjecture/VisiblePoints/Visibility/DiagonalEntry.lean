import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.DiagonalEntry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement


namespace AbsoluteGrothendieck.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step AbsoluteGrothendieck.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem vc_P_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {x κ : z.G.CC} (h : Eqv z.β x κ) {δ : z.G.De} (hδ : Eqv z.β x (δ.1 x)) :
    Eqv z.β κ (δ.1 κ) ∧ z.P κ δ = z.P x δ := by
  have h1 : Eqv z.β κ (δ.1 κ) := et_trans_atEveryPrime z (et_symm_atEveryPrime z h) (et_trans_atEveryPrime z hδ (et_map_atEveryPrime z δ h))
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  refine ⟨h1, et_inj_atEveryPrime z hc hc' ?_⟩
  rw [et_P_atEveryPrime z h1, et_P_atEveryPrime z hδ]
  obtain ⟨a, rfl⟩ := h
  rw [map_add, et_β_fix_atEveryPrime]; ring

theorem vc_E_atEveryPrime (s : StepAtEveryPrime z z') (y : Fin M'.h → z'.G.CC) (j : Fin (M.d + 1)) :
    z'.G.frm (z'.c (s.ι j)) y = z'.G.frm (z.c j) (s.πC y) := by
  simp only [GaussField₂.frm, StepAtEveryPrime.πC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg z'.G.io (s.hc j (Pi.single i 1))
  simp only [form, map_sum, map_mul, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, mul_comm (z'.G.io (z.c j l))]; rfl

theorem vc_near_atEveryPrime (s : StepAtEveryPrime z z') {x' : z'.G.CC} {x : z.G.CC} {μ : ℝ} (hμ : 0 ≤ μ) (j : Fin (M.d + 1))
    (h : ∀ i, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ)
    (hs : ‖z.c j‖ * μ < ‖z.E x j j‖) : ‖z'.E x' (s.ι j) (s.ι j)‖ = ‖z.E x j j‖ := by
  have e : z'.E x' (s.ι j) (s.ι j) = s.φ (z.E x j j) +
      z'.G.frm (z.c j) fun i => s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j) := by
    rw [PtAtEveryPrime.E, vc_E_atEveryPrime]
    simp only [PtAtEveryPrime.E, GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding, mul_sub, Finset.sum_sub_distrib]
    ring
  have h2 := (vc_frm_le z'.G _ _ (norm_nonneg _) hμ (norm_le_pi_norm (z.c j)) h).trans_lt hs
  rw [← s.φ_norm] at h2 ⊢
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne', max_eq_left h2.le]

theorem vc_data_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (hI : I_Cut_atEveryPrime p)
    (hF : M.IsFull) (hL : z.Level) (x1 x2 : z.G.CC) : ∃ k0 : ℕ, z.Cl x1 → z.Cl x2 → z.eta x1 ≠ z.eta x2 →
    ∃ δ δ1 δ2 : z.G.De, Eqv z.β x1 (δ.1 x1) ∧ Eqv z.β x2 (δ.1 x2) ∧ Eqv z.β x1 (δ1.1 x1) ∧ Eqv z.β x1 (δ2.1 x1) ∧
      ∀ k, k0 ≤ k → ∀ M' : ModAtEveryPrime X, M'.IsFull → M.IsModPowerKernel k M'.V → ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V,
      Cong k (M.ab g1) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) →
      Cong k (M.ab g2) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2)) →
      Cong k (M.ab v) ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) →
      M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹) := by
  by_cases h : z.Cl x1 ∧ z.Cl x2 ∧ z.eta x1 ≠ z.eta x2
  swap
  · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨δ1, δ2, a1, a2, a3⟩ := (hR X M z hF hL x1 h1).2 _ (et_ev_atEveryPrime' hC h1)
  obtain ⟨δ, b1, b2, b3⟩ : ∃ δ : z.G.De, δ ∈ et_St_atEveryPrime z x1 ∧ δ ∈ et_St_atEveryPrime z x2 ∧ z.P x2 δ ≠ z.P x1 δ := by
    by_contra hn
    push Not at hn
    obtain ⟨T, hT, e⟩ := et_ev_and z.G (et_ev_atEveryPrime' hC h1) (et_ev_atEveryPrime' hC h2)
    exact h3 (((hH _ _ z.G).2.1 _ ((hC X M z).2.2.2.2.2.2.2.2 x1 h1).1).2.1 (z.P x2)
      ⟨T, hT, fun σ hσ => hn σ (e σ hσ).1 (e σ hσ).2⟩).2.symm
  have hf : (M.R.factorial : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨k0, hk⟩ := hI X M z hF hL (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2))
    ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) (by
      rw [LinearIndependent.pair_iff] at a3 ⊢
      intro s t e
      have := a3 (-(s * M.R.factorial)) (-(t * M.R.factorial)) (by
        rw [← e]; simp only [neg_smul, smul_neg, mul_smul])
      simpa [hf] using this) (smul_ne_zero hf (sub_ne_zero.mpr b3))
  exact ⟨k0, fun _ _ _ => ⟨δ, δ1, δ2, b1, b2, a1, a2, hk⟩⟩

theorem vc_diag_atEveryPrime (hR : LevelEtaRankOneAtEveryPrime p) (hF : M.IsFull) (hL : z.Level) {x : z.G.CC} (hx : z.Cl x) :
    ∃ j, z.E x j j ≠ 0 := by
  obtain ⟨r, y, hr, e⟩ := (hR X M z hF hL x hx).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hL x hx)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hi
  rw [e] at hk
  have h1 := right_ne_zero_of_mul hk
  refine ⟨k, ?_⟩
  have : z.E x k k = r * z.G.frm (z.c k) y * z.G.frm (z.c k) y := by
    simp only [PtAtEveryPrime.E, e]
    rw [mul_assoc, mul_comm (z.G.frm (z.c k) y), ← mul_assoc]
    conv_rhs => rw [GaussField₂.frm.eq_1 z.G (z.c k) y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← GaussField₂.frm.eq_1]; ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero hr h1) h1

end

end AbsoluteGrothendieck.W80.V

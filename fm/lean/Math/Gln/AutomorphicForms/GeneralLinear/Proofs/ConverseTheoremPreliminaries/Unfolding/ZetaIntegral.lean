import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lnd_rational_mul (ho : OmApi k m) (γ : GL (Fin m) k) (g : G k m) : lnd (rat γ * g) = lnd g := by
  rw [ho.lnd.2.1, ho.lnd.2.2, zero_add]

theorem lnd_unipotent_mul (ho : OmApi k m) (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) m) (y g : G k m) (hy : Uni y) : lnd (y * g) = lnd g := by
  have h1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := hl.mul 1 1
    rw [mul_one] at this; linarith
  have : lnd y = 0 := by unfold lnd; rw [(hm.z0 y).2.2.2.2.2.2 hy, h1]
  rw [ho.lnd.2.1, this, zero_add]

theorem invariant_zero_of_unipotent_equivariant (hp : St_psi) (hk : MatApi k m) (hm : MatApi (Ad k) m) (c : k) (A : G k m → ℂ) (hN : IsUnipotentEquivariant₃ c A) : IsInvariantRationalUnipotentFromRow 0 A := by
  intro γ g hγ
  have h := (hk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ
  have hu : Uni (rat γ : G k m) := ((hm.z0 _).1).2 (h.2.2.1 0 hγ)
  rw [hN _ g hu]
  have : sup 0 (rat γ : G k m) = algebraMap k (Ad k) (sup 0 γ) := h.2.1 0
  rw [this, ← map_mul, (hp k).2.2.2.1, one_mul]

theorem unipotentCosetSum_mul_invariant (ho : OmApi k m) (hk : MatApi k m) (A φ : G k m → ℂ) (hφ : IsInvariantRationalUnipotentFromRow m φ) (s : ℂ) (g : G k m) :
    sumOverUnipotentCosets (fun g => A g * φ g * exp (s * lnd g)) g = sumOverUnipotentCosets A g * φ g * exp (s * lnd g) := by
  unfold sumOverUnipotentCosets
  rw [← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun γ => ?_
  beta_reduce
  rw [lnd_rational_mul ho, hφ _ g ((hk.z0 _).2.2.2.2.1)]

theorem enorm_exp (s : ℂ) (x : ℝ) : ‖exp (s * x)‖ₑ = ENNReal.ofReal (Real.exp (s.re * x)) := by
  rw [← ofReal_norm, Complex.norm_exp]
  simp

theorem main : St_base → St_L1 → UnfoldingIntegrable → WhittakerReplacementInIntegral → GaugeDominatedZetaHalfPlane := by
  intro hb hL hU hW k _ _ _ m c A hG hN
  obtain ⟨σ₀, hσ⟩ := hL k m A hG
  refine ⟨σ₀, fun s hs => ?_⟩
  have ho : OmApi k m := hb.om k m
  have hk : MatApi k m := hb.mat k m
  have hm : MatApi (Ad k) m := hb.mat (Ad k) m
  have hl : IdeleLogNormProperties k := hb.ln k
  have cE : Continuous fun g : G k m => exp (s * lnd g) :=
    continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ho.lnd.1))
  have cA' : Continuous fun g : G k m => A g * exp (s * lnd g) := hG.1.mul cE
  have iA' : Integrable (fun g : G k m => A g * exp (s * lnd g)) (qm k m 0) := by
    refine ⟨cA'.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun g => ?_) (hσ s.re hs 2)⟩
    rw [enorm_mul, enorm_exp]
    gcongr
    exact le_iSup₂_of_le (1 : G k m) (mem_of_mem_nhds ho.nhd) (by rw [mul_one])
  have nA' : IsUnipotentEquivariant₃ c fun g : G k m => A g * exp (s * lnd g) := by
    intro y g hy
    simp only [lnd_unipotent_mul ho hl hm y g hy, hN y g hy, mul_assoc]
  have key : ∀ φ : AdelicBoundedContinuous k m, IsInvariantRationalUnipotentFromRow m φ → Integrable (fun g => sumOverUnipotentCosets A g * φ g * exp (s * lnd g)) (qm k m m) ∧
      ∫ g, sumOverUnipotentCosets A g * φ g * exp (s * lnd g) ∂qm k m m = ∫ g, A g * φ g * exp (s * lnd g) ∂qm k m 0 := by
    intro φ hφ
    have cB : Continuous fun g : G k m => A g * φ g * exp (s * lnd g) := (hG.1.mul φ.continuous).mul cE
    have iB : Integrable (fun g : G k m => A g * φ g * exp (s * lnd g)) (qm k m 0) := by
      refine (iA'.norm.const_mul ‖φ‖).mono' cB.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      rw [mul_right_comm, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm g) (norm_nonneg _)
    have vB : IsInvariantRationalUnipotentFromRow 0 fun g : G k m => A g * φ g * exp (s * lnd g) := by
      intro γ g hγ
      simp only [lnd_rational_mul ho, hφ γ g ((hk.z0 _).2.2.2.2.1), invariant_zero_of_unipotent_equivariant hb.psi hk hm c A hN γ g hγ]
    have := hU k m _ cB.measurable vB iB
    have e : sumOverUnipotentCosets (fun g => A g * φ g * exp (s * lnd g)) = fun g => sumOverUnipotentCosets A g * φ g * exp (s * lnd g) :=
      funext fun g => unipotentCosetSum_mul_invariant ho hk A φ hφ s g
    rwa [e] at this
  constructor
  · have := (key (BoundedContinuousFunction.const _ 1) fun _ _ _ => rfl).1
    simpa using this
  · intro φ hφ
    rw [(key φ hφ).2]
    have := hW k m c _ φ cA'.measurable nA' hφ iA'
    unfold zt
    calc _ = ∫ g, A g * exp (s * lnd g) * φ g ∂qm k m 0 := integral_congr_ae (Eventually.of_forall fun g => by ring)
      _ = _ := this
      _ = _ := integral_congr_ae (Eventually.of_forall fun g => by ring)

end GeneralLinearForms.Proofs₂.UnfoldedZetaIntegral

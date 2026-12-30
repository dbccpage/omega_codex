import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
noncomputable section
namespace ArtinSoluble.X.Schur
open MeasureTheory Set ArtinGaloisProofs.SupercuspidalFixedPlace ArtinGalois.EllipticWhittakerLocal
open scoped ComplexConjugate

theorem shift {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] {z : G} (cz : ∀ g, Commute z g)
    {S : Set G} (mS : MeasurableSet S) (hS : ∀ g, ∃! k : ℤ, z ^ k * g ∈ S) (f : G → ℂ) (hf : ∀ (k : ℤ) g, f (z ^ k * g) = f g) (h : G) :
    ∫ g in S, f (h * g) ∂μ = ∫ g in S, f g ∂μ := by
  have c (k : ℤ) h g : h * (z ^ k * g) = z ^ k * (h * g) := (((cz h).zpow_left k).left_comm g).symm
  have fd h : IsFundamentalDomain (Subgroup.zpowers z) ((h * ·) ⁻¹' S) μ := .mk' (measurable_const_mul h mS).nullMeasurableSet fun g => by
    obtain ⟨k, a, b⟩ := hS (h * g)
    refine ⟨⟨_, k, rfl⟩, mem_of_eq_of_mem (s := S) (c k h g) a, ?_⟩
    rintro ⟨_, l, rfl⟩ (e : h * (z ^ l * g) ∈ S)
    obtain rfl := b l (mem_of_eq_of_mem (c ..).symm e); rfl
  rw [← (measurePreserving_mul_left μ h).setIntegral_preimage_emb (measurableEmbedding_mulLeft h) f S]
  refine IsFundamentalDomain.setIntegral_eq (by simpa using fd 1) (fd h) ?_
  rintro ⟨_, k, rfl⟩ g
  exact (congrArg f (c k h g)).trans (hf ..)

variable {x : LocalCorrespondence.LF} {n m : ℕ}
def zc : x.Kˣ →* x.G n := Matrix.GeneralLinearGroup.scalar _
theorem centralElement_val (z : x.Kˣ) : (zc z : x.G n).1 = z.1 • 1 := (Matrix.smul_one_eq_diagonal _).symm
theorem centralElement_commute (z : x.Kˣ) (g : x.G n) : Commute (zc z) g := Units.ext (by simp [centralElement_val])
theorem centralElement_mul (z : x.Kˣ) (g : x.G n) : (zc z * g).1 = z.1 • g.1 := by simp [centralElement_val]

theorem whittaker_central_mul {σ : LocalCorrespondence.Irr x n} {ω ψ W} (c : σ.IsCentralCharacter ω) (h : W ∈ σ.Wh ψ) (z g) : W (zc z * g) = ω z * W g := by
  obtain ⟨Λ, y, -, rfl⟩ := h
  have : (zc z : x.G n) = RamanujanSelberg.blockScalarDiagonal n z := Units.ext (by simp [centralElement_val, RamanujanSelberg.blockScalarDiagonal, Matrix.smul_one_eq_diagonal])
  simp only [this, map_mul, Module.End.mul_apply, c z, map_smul, smul_eq_mul]

structure Shell (S : Set (x.G n)) : Prop where
  lc : IsLocallyConstant (· ∈ S)
  fund : ∀ g, ∃! k : ℤ, zc (SymplecticTransfer.unif x.v) ^ k * g ∈ S
  uni : ∀ b g, uM b * g ∈ S ↔ g ∈ S

theorem shell : Shell {g : x.G (m + 1) | InCentralPeriodShell g} := by
  refine ⟨sd_lc, fun g => ?_, fun b g => (sd_mul (by simp [unipotentChart_val₂, det_one_add_strictUpper₂])).1⟩
  have q0 := one_pos.trans (q_gt x)
  have l := Real.log_pos (q_gt x)
  refine (existsUnique_congr fun k => ?_).1
    (existsUnique_sub_zsmul_mem_Ioc (a := (m + 1) * Real.log x.q) (by positivity) (Real.log ‖g.1.det‖) (-((m + 1) * Real.log x.q)))
  have p (g : x.G (m + 1)) : 0 < ‖g.1.det‖ := norm_pos_iff.2 g.det_ne_zero
  have u : ‖((SymplecticTransfer.unif x.v ^ k : x.Kˣ) : x.K)‖ = SymplecticTransfer.qv x.v ^ (-k) := by simpa using open SymplecticTransfer SymplecticTransfer.G1 WhittakerFunctionals in norm_unif_zpow (v := x.v) k
  rw [mem_setOf_eq, InCentralPeriodShell, ← Real.log_lt_log_iff (zpow_pos q0 _) (p _), ← Real.log_nonpos_iff (p _).le, ← map_zpow, centralElement_mul, Matrix.det_smul, norm_mul, norm_pow, u,
    show SymplecticTransfer.qv x.v = (x.q : ℝ) from rfl, Real.log_mul (by positivity) (p g).ne', Real.log_pow, Real.log_zpow, Real.log_zpow, Fintype.card_fin, mem_Ioc, zsmul_eq_mul]
  push_cast
  apply and_congr <;> constructor <;> intro h <;> linarith

theorem shell_inv : Shell {g : x.G (m + 1) | InCentralPeriodShell g⁻¹} := by
  refine ⟨sd_lc.comp_continuous continuous_inv, fun g => ((Equiv.neg ℤ).existsUnique_congr fun k => ?_).1 (shell.fund g⁻¹), fun b g => by simp [InCentralPeriodShell, unipotentChart_val₂, det_one_add_strictUpper₂]⟩
  simp [((centralElement_commute _ g⁻¹).zpow_left k).eq]

theorem Shell.inner {S : Set (x.G n)} (s : Shell S) (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {χ u ω} (hu : u ∈ σ.Wh χ) (cc : σ.IsCentralCharacter ω) (un : ∀ a, ‖(ω a : ℂ)‖ = 1)
    (B : x.G n → ℂ) : ∃ a : ℂ, ∀ (Φ : x.G n → ℂ) (A : ℂ), Continuous Φ → HasCompactSupport (S.indicator Φ) → (∀ z g, Φ (zc z * g) = ω z * Φ g) →
      (∀ g, ∫ b, Φ (uM b * g) * conj (χ (SymplecticTransfer.supA (uM b).1) : ℂ) ∂(Measure.pi fun _ => D.dx) = A * B g) →
      ∀ h, ∫ g, S.indicator (fun g => Φ (h * g)) g * conj (u (h * g)) ∂hG x n = a * A := by
  obtain ⟨C, C0, hC⟩ := unipotent_integral_eq_const_mul_haar D n
  obtain ⟨c, -, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D n
  have cl : IsClopen S := by simpa using s.lc.isClopen_fiber True
  refine ⟨c * AutomorphicRepresentationsGL.intN (v := x.v) (S.indicator fun g => B g * conj (u g)) / C, fun Φ A cΦ cs hz hw h => ?_⟩
  have := shift (hG x n) (centralElement_commute _) cl.2.measurableSet s.fund (fun g => Φ g * conj (u g)) (fun k g => by
    rw [← map_zpow, hz, whittaker_central_mul cc hu, map_mul, mul_mul_mul_comm, Complex.mul_conj', un]; simp) h
  rw [← integral_indicator cl.2.measurableSet, ← integral_indicator cl.2.measurableSet] at this
  simp only [indicator_mul_left] at this
  have e g : ∫ b, S.indicator Φ (uM b * g) * conj (u (uM b * g)) ∂(Measure.pi fun _ => D.dx) = A * S.indicator (fun g => B g * conj (u g)) g := by
    by_cases m : g ∈ S
    · simp only [indicator_of_mem m, fun b => indicator_of_mem ((s.uni b g).2 m) Φ, whittaker_unitriangular_mul₂ hu (uniT_uM _), map_mul, ← mul_assoc, integral_mul_const, hw]
    · simp [s.uni, m]
  replace hC := hC (fun g => S.indicator Φ g * conj (u g)) ((cl.continuous_indicator cΦ).mul (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel hu).continuous)) cs.mul_right
  simp only [Z, e, hc, intN_mul] at hC
  rw [this, div_mul_eq_mul_div, eq_div_iff C0]; linear_combination -hC

theorem exists_fix {σ : LocalCorrespondence.Irr x n} {ψ W} (h : W ∈ σ.Wh ψ) : ∃ J : OpenSubgroup (x.G n), ∀ j ∈ J, W j = W 1 := by
  obtain ⟨Λ, y, -, rfl⟩ := h
  let := MulAction.compHom σ.V σ.π
  exact ⟨⟨MulAction.stabilizer _ y, σ.smooth y⟩, fun j (h : σ.π j y = y) => by simp [h]⟩

theorem kirillovProduct_delta (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {ψ J W u} (hW : W ∈ σ.Wh ψ) (hu : u ∈ σ.Wh ψ) (d : Dl ψ J u) (fix : ∀ j ∈ J, W j = W 1) :
    kirD D W u = W 1 * kirD D u u := by
  obtain ⟨κ, -, e⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral D m
  rw [e, e, mul_left_comm, ← intN_mul (W 1)]
  refine congrArg (κ * AutomorphicRepresentationsGL.intN ·) (funext fun h => ?_)
  by_cases z : u (dG h) = 0
  · simp [z]
  obtain ⟨p, hp, j⟩ := (d _ (eA_vecMul_dG_eq_self h)).2 z
  have ue (p : x.G (m + 1)) (hp : SymplecticTransfer.UniT p) : Matrix.vecMul (SymplecticTransfer.eA (m + 1) _) p.1 = Matrix.vecMul (SymplecticTransfer.eA (m + 1) _) 1 :=
    funext fun j => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂, LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]; exact hp _ _ j.le_last
  have := (d _ (by rw [Units.val_mul, ← Matrix.vecMul_vecMul, ue _ hp.inv, Matrix.vecMul_one, eA_vecMul_dG_eq_self])).1 j
  rw [← mul_inv_cancel_left p (dG h), whittaker_unitriangular_mul₂ hW hp, whittaker_unitriangular_mul₂ hu hp, this, fix _ j]; ring
end ArtinSoluble.X.Schur

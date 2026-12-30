import Gln.GaussianModel.AllRanks.Ball.Gap.Flow
import Gln.GaussianModel.AllRanks.Ball.Gap.WeilFormula
import Gln.GaussianModel.AllRanks.Ball.Gap.HeatKernel
import Gln.GaussianModel.AllRanks.TestFunctions.Ideles

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]
  [LocallyCompactSpace Q] [T2Space Q] [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure] [(volume : Measure Q).Regular]
  {φ : (Fin n → 𝔸) → ℝ}

theorem exists_majorant {ℓ} {N : Euc (Fin ℓ) → ℝ} (g : IsGauss N) (p : IsProfile φ) : ∃ N' ψ, IsGauss N' ∧ IsProfile ψ ∧
    ∀ᶠ v in 𝓝 0, ∀ z : Euc (Fin ℓ) × (Fin n → 𝔸), ‖N (z + v).1 * φ (z + v).2‖ ≤ ‖N' z.1 * ψ z.2‖ := by
  obtain ⟨N', g', l⟩ := g.exists_le
  obtain ⟨K, k, u⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨χ, o, -, c, b⟩ := exists_continuous_one_zero_of_isCompact ((IsCompact.prod p.compact k).image continuous_sub) isClosed_empty (by simp)
  obtain ⟨C, le⟩ := p.compact.exists_bound_of_continuous p.continuous
  refine ⟨N', fun u => C * χ u, g', ⟨by fun_prop, c.mul_left, fun u => mul_nonneg ((norm_nonneg _).trans (le 0)) (b u).1⟩, ?_⟩
  refine (l.prod_nhds u).mono fun v m z => (norm_mul_le_of_le (m.1 z.1) ?_).trans (norm_mul (N' z.1) _).ge
  by_cases e : φ (z + v).2 = 0
  · rw [e, norm_zero]; exact norm_nonneg _
  · dsimp only
    rw [@o z.2 ⟨(_, v.2), ⟨subset_tsupport _ e, m.2⟩, add_sub_cancel_right ..⟩, Pi.one_apply, mul_one]; exact (le _).trans (le_abs_self C)

namespace Motion.Frame
variable {M : Motion n Q} (F : M.Frame)

theorem exists_measure : ∃ m, IsHaarOn F.π.toAddMonoidHom.ker m ∧
    (∀ f, Continuous f → HasCompactSupport f → ∫ y, push F.π.toAddMonoidHom m f y = ∫ z, f z ∂volume.prod volume) ∧
    ∀ k : ℚ, k ≠ 0 → m.map (k • ·) = ENNReal.ofReal (|(k : ℝ)| ^ (2 - F.ℓ : ℤ)) • m := by
  obtain ⟨ν, _, w⟩ := exists_weil (π := F.π.toAddMonoidHom) (volume.prod volume) volume F.continuous_π F.isOpenMap
  have cl : IsClosed (SetLike.coe F.π.toAddMonoidHom.ker) := isClosed_singleton.preimage F.continuous_π
  have : LocallyCompactSpace F.π.toAddMonoidHom.ker := cl.locallyCompactSpace
  have : SecondCountableTopology F.π.toAddMonoidHom.ker := TopologicalSpace.Subtype.secondCountableTopology _
  have h := haarOn_map cl ν
  refine ⟨_, h, w, fun k z => ?_⟩
  let e : F.π.toAddMonoidHom.ker ≃+ F.π.toAddMonoidHom.ker := (LinearEquiv.smulOfNeZero ℚ F.π.ker k z).toAddEquiv
  have c : Continuous e := (continuous_subtype_val.const_smul k).subtype_mk _
  have := e.isAddHaarMeasure_map ν c ((continuous_subtype_val.const_smul k⁻¹).subtype_mk _)
  let s := Homeomorph.smulOfNeZero (α := Euc (Fin F.ℓ) × (Fin n → 𝔸)) k z
  obtain ⟨r, a⟩ : ∃ r : NNReal, (ν.map Subtype.val).map s = r • ν.map Subtype.val := ⟨(ν.map e).addHaarScalarFactor ν, by
    rw [← Measure.map_smul _ measurable_subtype_coe.aemeasurable, ← Measure.isAddLeftInvariant_eq_smul, Measure.map_map s.measurable measurable_subtype_coe,
      Measure.map_map measurable_subtype_coe c.measurable]; rfl⟩
  generalize ν.map Subtype.val = m at a w h
  suffices |(k : ℝ)| ^ (2 - F.ℓ : ℤ) = r by rw [this, ENNReal.ofReal_coe_nnreal]; exact a
  obtain ⟨f, c, p, o, -⟩ := exists_bump (x := (0 : Euc (Fin F.ℓ) × (Fin n → 𝔸))) univ_mem
  have b (y) : push F.π.toAddMonoidHom m (f ∘ s) y = r * push F.π.toAddMonoidHom m f (k • y) := by
    obtain ⟨x, rfl⟩ | n := em (∃ x, F.π.toAddMonoidHom x = y)
    · rw [show k • F.π.toAddMonoidHom x = F.π.toAddMonoidHom (k • x) from (F.π.map_smul k x).symm, push_apply h, push_apply h, ← smul_eq_mul,
        ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← a, s.measurableEmbedding.integral_map]
      exact integral_congr_ae (.of_forall fun y => congrArg f (smul_add k x y))
    · rw [push_out n, push_out (y := k • y), mul_zero]
      exact fun ⟨x, e⟩ => n ⟨k⁻¹ • x, by simp [show F.π x = _ from e, z]⟩
  have d := w _ (f.continuous.comp s.continuous) (c.comp_homeomorph s)
  have i : ∫ x, (f ∘ s) x ∂volume.prod volume = |((k : ℝ) ^ F.ℓ)⁻¹| * ∫ x, f x ∂volume.prod volume := by
    rw [integral_prod _ ((f.continuous.comp s.continuous).integrable_of_hasCompactSupport (c.comp_homeomorph s)),
      integral_prod _ (f.continuous.integrable_of_hasCompactSupport c)]
    refine (integral_congr_ae (.of_forall fun x => 𝔸.integral_rat_smul z fun u => f (k • x, u))).trans ?_
    simpa [Rat.cast_smul_eq_qsmul] using Measure.integral_comp_smul volume (fun x => ∫ u, f (x, u)) k
  have x := M.integral_smul z (push F.π.toAddMonoidHom m f)
  have y : 0 < ∫ x, f x ∂volume.prod volume := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) c p (by simp [o])
  rw [w _ f.continuous c] at x
  simp only [b, integral_const_mul, i, ← x, ← mul_assoc] at d
  rw [mul_right_cancel₀ (right_ne_zero_of_mul (x ▸ y.ne')) d, zpow_sub₀ (by simpa), div_eq_inv_mul]
  simp [zpow_ofNat]

abbrev graph : Graph n where
  ℓ := F.ℓ
  ℓ_pos := F.ℓ_pos
  H := F.π.ker
  eq_zero h := F.eq_zero (by simpa [π] using h)
  m := F.exists_measure.choose
  haar := F.exists_measure.choose_spec.1
  modulus := F.exists_measure.choose_spec.2.2 _

theorem haar : IsHaarOn F.π.toAddMonoidHom.ker F.graph.m := F.graph.haar

variable {N : Euc (Fin F.ℓ) → ℝ}

def spread (N : Euc (Fin F.ℓ) → ℝ) (φ : (Fin n → 𝔸) → ℝ) : C(Q, ℝ) := .mkD (push F.π.toAddMonoidHom F.graph.m fun z => N z.1 * φ z.2) 0

theorem bounded (g : IsGauss N) (p : IsProfile φ) : Bounded F.graph.m fun z => N z.1 * φ z.2 :=
  have ⟨_, _, g', p', l⟩ := exists_majorant g p
  bounded_of_le F.haar (volume.prod volume) (g.continuous.fst'.mul p.continuous.snd') (g'.continuous.fst'.mul p'.continuous.snd')
    (g'.integrable.mul_prod (p'.continuous.integrable_of_hasCompactSupport p'.compact)) l

variable (g : IsGauss N) (p : IsProfile φ)
include g p

theorem spread_apply (y) : F.spread N φ y = push F.π.toAddMonoidHom F.graph.m (fun z => N z.1 * φ z.2) y :=
  have ⟨_, _, g', p', l⟩ := exists_majorant g p
  ContinuousMap.mkD_apply_of_continuous (continuous_push_of_le F.haar F.isOpenMap (g.continuous.fst'.mul p.continuous.snd') (F.bounded g' p') l)

theorem dens_spread {b : C(Q, ℝ)} (c : HasCompactSupport b) : Integrable (fun z => b (F.π z) * (N z.1 * φ z.2)) (volume.prod volume) ∧
    dens b (F.spread N φ) = ∫ z, b (F.π z) * (N z.1 * φ z.2) ∂volume.prod volume := by
  obtain ⟨C, l⟩ := c.exists_bound_of_continuous b.continuous
  have i : Integrable (fun z => b (F.π z) * (N z.1 * φ z.2)) (volume.prod volume) :=
    (g.integrable.mul_prod (p.continuous.integrable_of_hasCompactSupport p.compact)).bdd_mul (b.continuous.comp F.continuous_π).aestronglyMeasurable (.of_forall fun _ => l _)
  simp only [dens_apply c, F.spread_apply g p]
  exact ⟨i, weil _ _ F.continuous_π F.isOpenMap F.haar F.exists_measure.choose_spec.2.1 (g.continuous.fst'.mul p.continuous.snd') (F.bounded g p) c i⟩

theorem dens_left {b : C(Q, ℝ)} (c : HasCompactSupport b) : dens b (F.spread N φ) = ∫ x, N x * ∫ u, φ u * b (M.j u + F.ι x) := by
  obtain ⟨i, e⟩ := F.dens_spread g p c
  rw [e, integral_prod _ i]
  simp only [π, LinearMap.coprod_apply, ← integral_const_mul, add_comm (F.ι _), mul_comm (b _), mul_assoc]

theorem dens_right {b : C(Q, ℝ)} (c : HasCompactSupport b) : Integrable (fun u => φ u * ∫ x, N x * b (M.j u + F.ι x)) ∧
    dens b (F.spread N φ) = ∫ u, φ u * ∫ x, N x * b (M.j u + F.ι x) := by
  obtain ⟨i, e⟩ := F.dens_spread g p c
  have h (u) : φ u * ∫ x, N x * b (M.j u + F.ι x) = ∫ x, b (F.π (x, u)) * (N x * φ u) := by
    simp only [π, LinearMap.coprod_apply, ← integral_const_mul, add_comm (F.ι _)]; congr! 2; ring
  simp only [h]
  exact ⟨i.integral_prod_right, e.trans (integral_prod_symm _ i)⟩

theorem spread_far : ∃ C, ∀ R : ℝ, ∃ Z, IsCompact Z ∧ ∀ N', IsGauss N' → ∀ a ≥ 0, (∀ x, R ≤ ‖x‖ ^ 2 → |N' x| ≤ a * N x) → ∀ y ∉ Z, |F.spread N' φ y| ≤ a * C := by
  obtain ⟨C, h⟩ := (F.bounded g p).push_le F.haar
  refine ⟨C, fun R => ⟨_, ((isCompact_closedBall 0 √R).prod p.compact).image F.continuous_π, fun N' g a q l y n => ?_⟩⟩
  rw [F.spread_apply g p]
  refine h _ y a q fun z e => ?_
  by_cases k : φ z.2 = 0
  · simp [k]
  grw [abs_mul, abs_mul, ← mul_assoc, ← le_abs_self (N _), l]
  exact le_of_not_ge fun h => n ⟨z, ⟨mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le h), subset_tsupport _ k⟩, e⟩

theorem tendsto_spread : Tendsto (F.spread N φ) (cocompact Q) (𝓝 0) := by
  obtain ⟨a, pa, A, pA, l⟩ := g.le
  obtain ⟨C, h⟩ := F.spread_far (isGauss_gauss (half_pos pa) A) p
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε pε => ?_
  obtain ⟨δ, d, s⟩ := exists_pos_mul_lt pε C
  obtain ⟨Z, c, h⟩ := h (-δ.log / (a / 2))
  refine mem_cocompact.2 ⟨Z, c, fun y n => (h N g δ d.le (fun x r => (l x).trans ?_) y n).trans_lt (by linarith)⟩
  rw [div_le_iff₀ (half_pos pa)] at r
  rw [mul_left_comm, ← Real.exp_log d, gauss, gauss, ← Real.exp_add]
  gcongr A * Real.exp ?_; linarith

end Motion.Frame
end Grand.Ball.Gap

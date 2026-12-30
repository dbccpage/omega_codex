import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.LeadingTerm
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness


noncomputable section

namespace ProPGrothendieck.SO.G
open Finset Filter Topology AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Classical

theorem pow_le_pow_succ_of_pow_bounds_of_three_le {β β' D : ℝ} {m p : ℕ} (b0 : 0 < β) (b1 : β ≤ 1) (b' : 0 ≤ β') (D0 : 0 ≤ D) (m1 : 0 < m) (p3 : 2 + 1 ≤ p) (h : β ^ (m * p - 1) ≤ (β ^ 2 * D) ^ (m * (p - 1))) (k : D ^ (p - 1) * β' ≤ 1) : β' ^ m ≤ β ^ (m + 1) := by
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h (pow_nonneg b' m)).trans ?_) (pow_pos b0 _)
  rw [mul_pow, mul_assoc, mul_comm m, pow_mul D, ← mul_pow, ← pow_mul, ← pow_add]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) k)).trans (pow_le_pow_of_le_one b0.le b1 ?_)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le p3
  rw [show 3 + t - 1 = 2 + t by omega]
  have : 0 < m * (3 + t) := by positivity
  zify [this]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg t)]
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p])

theorem sen_exists_approx_coboundary_of_senOperator_zero_atEveryPrime (p2 : 2 ≤ p) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (c : Continuous ρ) (h : SurfaceGroupOuterActions.IsSenOperatorAtEveryPrime ρ 0) : ∃ G : Subgroup H, IsOpen (G : Set H) ∧ (∀ s ∈ G, ∀ i j, ‖ρ s i j‖ ≤ 1) ∧ ∀ l k, ∃ z : PadicAlgCl p, ∀ s ∈ G,
    (∀ i j, ‖(ρ s - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ k) → ‖s • z - z - algebraMap ℚ_[p] _ (sen_q ρ l (k + 1) s)‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨P, h⟩ := h
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  have dn : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨R, hR⟩ := sen_R dn P (pow_pos p0 2)
  have e1 : ∀ᶠ s : H in 𝓝 1, ∀ i j, s • R i j = R i j := eventually_all.2 fun i => eventually_all.2 fun j => by
    have := ((continuous_subtype_val.comp continuous_subtype_val).tendsto (1 : H)).eventually (padicAbsGalois_eventually_apply_eq (R i j) 1)
    exact this
  have e2 : ∀ᶠ s : H in 𝓝 1, ∀ i j, ‖(ρ s - 1) i j‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j => (show Continuous fun s => ‖(ρ s - 1) i j‖ by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp)
  have e3 : ∀ᶠ s : H in 𝓝 1, ‖(SurfaceGroupOuterActions.cH s : ℤ_[p]) - 1‖ < (p : ℝ)⁻¹ ^ 2 := ((((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val).sub continuous_const).norm).continuousAt.eventually_lt continuousAt_const (by simpa using SenTheoryCharts.inv_prime_pow_two_pos (p := p))
  obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 ((e1.and e2).and (e3.and h))
  obtain ⟨G, hG⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
  refine ⟨G.toSubgroup, G.isOpen, fun s m i j => ?_, fun l k => ?_⟩
  · have := adm_add_le ((u1 (hG m)).1.2 i j).le (show ‖(1 : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 by rw [Matrix.one_apply]; split_ifs <;> simp)
    simpa using this
  obtain ⟨z, hz⟩ := dn.exists_dist_lt ((∑ i, ((l i).val : ℂ_[p]) * (R.map (algebraMap _ ℂ_[p]) * P⁻¹.1) i.1 i.2) / p ^ (k + 1)) p0
  refine ⟨z, fun s m b => ?_⟩
  obtain ⟨⟨a1, -⟩, a2, a3⟩ := u1 (hG m)
  obtain ⟨t, t1, t2, -⟩ := SenTheoryCharts.exp_log_atEveryPrime (SenTheoryCharts.ex_holds₂_atEveryPrime) p2 (SenTheoryCharts.prime_sq_dvd_iff_norm_le_inv_prime_pow_two.2 a2.le)
  replace a3 := a3 t t1 ((SenTheoryCharts.exp_zC_eq_zC_iff_atEveryPrime SenTheoryCharts.ex_holds₂_atEveryPrime p2 t1).2 t2)
  rw [smul_zero, NormedSpace.exp_zero, one_mul] at a3
  have e : ∀ i j, (SurfaceGroupOuterActions.bc (ρ s) - 1) i j = algebraMap ℚ_[p] ℂ_[p] ((ρ s - 1) i j) := fun i j => by by_cases q : i = j <;> simp [Matrix.one_apply, q]
  rw [dist_eq_norm] at hz
  have mc : ∀ a : PadicAlgCl p, galoisExtendCompletion s.1.1 (algebraMap _ ℂ_[p] a) = algebraMap _ ℂ_[p] (s • a) := galoisExtendCompletion_coe _
  have := sen_Y (galoisExtendCompletion s.1.1) (galoisExtendCompletion_norm _) (P := P) (R := R.map (algebraMap _ ℂ_[p])) (M := SurfaceGroupOuterActions.bc (ρ s)) a3 (Matrix.ext fun i j => by rw [Matrix.map_apply, Matrix.map_apply, mc, a1]) p0 padicComplex_norm_prime₄ (fun i j => (hR i j).le)
    (fun i j => by rw [e, padicComplex_norm_algebraMap]; exact b i j) (fun i => (l i).val) hz.le
  rw [← adm_j_norm, map_sub, map_sub, ← IsScalarTower.algebraMap_apply]
  simp only [e, mc] at this
  simp only [sen_q, map_div₀, map_sum, map_mul, map_natCast, map_pow]
  exact this

end ProPGrothendieck.SO.G

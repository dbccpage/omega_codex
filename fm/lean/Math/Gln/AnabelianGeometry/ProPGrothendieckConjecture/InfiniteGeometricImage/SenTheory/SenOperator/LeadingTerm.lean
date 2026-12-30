import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.LevelInvariant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness

noncomputable section
namespace ProPGrothendieck.SO.G
open Finset Filter Topology AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Classical
theorem norm_mul_apply_le_of_ultrametric {ι F : Type} [Fintype ι] [NormedField F] [IsUltrametricDist F] {A B : Matrix ι ι F} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : ∀ i j, ‖A i j‖ ≤ a) (k : ∀ i j, ‖B i j‖ ≤ b) (i j) : ‖(A * B) i j‖ ≤ a * b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun t _ => (norm_mul_le _ _).trans (mul_le_mul (h i t) (k t j) (norm_nonneg _) a0)
theorem sen_R {ι K C : Type} [Fintype ι] [DecidableEq ι] [NormedField C] {f : K → C} (dn : DenseRange f) (P : GL ι C) {ε : ℝ} (e : 0 < ε) : ∃ R : Matrix ι ι K, ∀ i j, ‖(R.map f * P⁻¹.1 - 1) i j‖ < ε :=
  (DenseRange.piMap fun _ : ι => DenseRange.piMap fun _ : ι => dn).exists_mem_open (s := {R : Matrix ι ι C | ∀ i j, ‖(R * P⁻¹.1 - 1) i j‖ < ε})
    (by simp only [Set.setOf_forall]; exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const) ⟨P.1, by simp [e]⟩
theorem sen_Y {ι C : Type} [Fintype ι] [DecidableEq ι] [NormedField C] [IsUltrametricDist C] (σ : C →+* C) (iso : ∀ y, ‖σ y‖ = ‖y‖) {P : GL ι C} {R M : Matrix ι ι C} (h : M * P.1.map σ = P) (k : R.map σ = R) {p n : ℕ} {r : ℝ}
    (r0 : 0 < r) (np : ‖(p : C)‖ = r) (a : ∀ i j, ‖(R * P⁻¹.1 - 1) i j‖ ≤ r ^ 2) (b : ∀ i j, ‖(M - 1) i j‖ ≤ r ^ n) (l : ι × ι → ℕ) {z : C} (hz : ‖(∑ i, (l i : C) * (R * P⁻¹.1) i.1 i.2) / p ^ (n + 1) - z‖ ≤ r) :
    ‖σ z - z - (∑ i, (l i : C) * (M - 1) i.1 i.2) / p ^ (n + 1)‖ ≤ r := by
  have e : (R * P⁻¹.1).map σ = R * P⁻¹.1 * M := by
    have : (P⁻¹.1).map σ = P⁻¹.1 * M := by rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← h, mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ σ.map_zero σ.map_one, mul_one]
    rw [Matrix.map_mul, this, mul_assoc, k]
  generalize R * P⁻¹.1 = Y at *
  have f : ∀ i j, ‖σ (Y i j) - Y i j - (M - 1) i j‖ ≤ r ^ 2 * r ^ n := fun i j => by
    have := norm_mul_apply_le_of_ultrametric (by positivity) (by positivity) a b i j
    rwa [sub_mul, mul_sub, ← e, mul_one, one_mul] at this
  have g : ‖(∑ i : ι × ι, (l i : C) * (σ (Y i.1 i.2) - Y i.1 i.2 - (M - 1) i.1 i.2)) / p ^ (n + 1)‖ ≤ r := by
    rw [norm_div, norm_pow, np, div_le_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => (norm_mul_le _ _).trans ((mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ _) (f _ _) (norm_nonneg _) zero_le_one).trans_eq (by ring))
  convert adm_sub_le (adm_add_le g hz) ((iso _).trans_le hz) using 2
  simp only [map_sub, map_div₀, map_sum, map_mul, map_natCast, map_pow, mul_sub _ (_ - _), mul_sub _ (σ _), sum_sub_distrib]
  ring
theorem pow_le_pow_succ_of_pow_bounds {β β' D : ℝ} {m p : ℕ} (b0 : 0 < β) (b1 : β ≤ 1) (b' : 0 ≤ β') (D0 : 0 ≤ D) (m1 : 0 < m) (p3 : 3 ≤ p) (h : β ^ (m * p - 1) ≤ (β ^ 2 * D) ^ (m * (p - 1))) (k : D ^ (p - 1) * β' ≤ 1) : β' ^ m ≤ β ^ (m + 1) := by
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h (pow_nonneg b' m)).trans ?_) (pow_pos b0 _)
  rw [mul_pow, mul_assoc, mul_comm m, pow_mul D, ← mul_pow, ← pow_mul, ← pow_add]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) k)).trans (pow_le_pow_of_le_one b0.le b1 ?_)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le p3
  rw [show 3 + t - 1 = 2 + t by omega]
  have : 0 < m * (3 + t) := by positivity
  zify [this]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg t)]
theorem sen_sq {β : ℕ → ℝ} {r : ℝ} {m : ℕ} (r0 : 0 < r) (m1 : 0 < m) (h : ∀ k, r ≤ β k) (s : ∀ k, β k < 1 → β (k + 1) ^ m ≤ β k ^ (m + 1)) (k : ℕ) : ¬ β k < 1 := fun o => by
  have b0 := fun k => (r0.trans_le (h k)).le
  have : ∀ j, β (k + j) ≤ β k ∧ β (k + j) ^ m ≤ β k ^ j := fun j => by
    induction j with
    | zero => exact ⟨le_rfl, pow_le_one₀ (b0 _) o.le⟩
    | succ j i =>
      have t := (s _ (i.1.trans_lt o)).trans_eq (pow_succ _ _)
      exact ⟨((pow_le_pow_iff_left₀ (b0 _) (b0 _) m1.ne').1 (t.trans (mul_le_of_le_one_right (pow_nonneg (b0 _) _) (i.1.trans o.le)))).trans i.1, t.trans (pow_succ (β k) j ▸ mul_le_mul i.2 i.1 (b0 _) (pow_nonneg (b0 _) _))⟩
  obtain ⟨j, e⟩ := exists_pow_lt_of_lt_one (pow_pos r0 m) o
  exact absurd ((pow_le_pow_left₀ r0.le (h _) m).trans (this j).2) e.not_ge
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p])
def sen_q (l : ι × ι → ZMod p) (k : ℕ) (s : H) : ℚ_[p] := (∑ i, ((l i).val : ℚ_[p]) * (ρ s - 1) i.1 i.2) / p ^ k
theorem sen_z (p2 : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (c : Continuous ρ) (h : SurfaceGroupOuterActions.IsSenOperator ρ 0) : ∃ G : Subgroup H, IsOpen (G : Set H) ∧ (∀ s ∈ G, ∀ i j, ‖ρ s i j‖ ≤ 1) ∧ ∀ l k, ∃ z : PadicAlgCl p, ∀ s ∈ G,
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
  have e3 : ∀ᶠ s : H in 𝓝 1, ‖(SurfaceGroupOuterActions.cH s : ℤ_[p]) - 1‖ < 1 := ((((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val).sub continuous_const).norm).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 ((e1.and e2).and (e3.and h))
  obtain ⟨G, hG⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
  refine ⟨G.toSubgroup, G.isOpen, fun s m i j => ?_, fun l k => ?_⟩
  · have := adm_add_le ((u1 (hG m)).1.2 i j).le (show ‖(1 : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 by rw [Matrix.one_apply]; split_ifs <;> simp)
    simpa using this
  obtain ⟨z, hz⟩ := dn.exists_dist_lt ((∑ i, ((l i).val : ℂ_[p]) * (R.map (algebraMap _ ℂ_[p]) * P⁻¹.1) i.1 i.2) / p ^ (k + 1)) p0
  refine ⟨z, fun s m b => ?_⟩
  obtain ⟨⟨a1, -⟩, a2, a3⟩ := u1 (hG m)
  obtain ⟨t, t1, t2, -⟩ := SenTheoryCharts.exp_log (SenTheoryCharts.ex_holds₂) p2 ((PadicInt.norm_lt_one_iff_dvd _).1 a2)
  replace a3 := a3 t t1 ((SenTheoryCharts.exp_zC_eq_zC_iff SenTheoryCharts.ex_holds₂ p2 t1).2 t2)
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

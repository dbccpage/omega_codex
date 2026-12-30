import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Corner.KummerClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Construction

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {φ ψ φ₁ : ℕ → ℂ_[p]} {R : ℝ} {x z w : ℂ_[p]}
def recentredCoeff (φ : ℕ → ℂ_[p]) (x : ℂ_[p]) (k : ℕ) : ℂ_[p] := ser (fun j => (j + k).choose k * φ (j + k)) x
def coeffBoundedOnRadius (φ : ℕ → ℂ_[p]) (R : ℝ) : Prop := ∀ k, ‖φ k‖ * (p * R) ^ k ≤ 1
theorem dv_eq_succ_mul_recentredCoeff (n : ℕ) : dv φ z n = (n + 1) * recentredCoeff φ z (n + 1) := by
  rw [dv, recentredCoeff, ser, ser, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [add_assoc]; push_cast; ring
theorem norm_term_le_of_coeffBoundedOnRadius (h : coeffBoundedOnRadius φ R) (a : ‖x‖ ≤ R) (b : ‖w‖ ≤ R) (c k j : ℕ) : ‖c * φ (j + k) * x ^ j * w ^ k‖ ≤ (p : ℝ)⁻¹ ^ k * (p : ℝ)⁻¹ ^ j := by
  have : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have r := (norm_nonneg _).trans a
  rw [mul_assoc, mul_assoc, ← pow_add, add_comm k, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)) (by positivity)).trans (le_trans ?_ (h (j + k)))
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_comm (_ ^ (j + k)), pow_add R, mul_assoc]
  gcongr
theorem summable_inv_prime_pow : Summable fun k => (p : ℝ)⁻¹ ^ k := summable_geometric_of_lt_one (by positivity) l2_q1
theorem summable_choose_mul_coeff_mul_pow_mul_pow (h : coeffBoundedOnRadius φ R) (a : ‖x‖ ≤ R) (b : ‖w‖ ≤ R) : Summable fun i : ℕ × ℕ => (i.2 + i.1).choose i.1 * φ (i.2 + i.1) * x ^ i.2 * w ^ i.1 :=
  .of_norm_bounded (summable_inv_prime_pow.mul_of_nonneg summable_inv_prime_pow (fun _ => by positivity) fun _ => by positivity) fun _ => norm_term_le_of_coeffBoundedOnRadius h a b _ _ _
theorem norm_coeff_mul_pow_le_inv_prime_pow (h : coeffBoundedOnRadius φ R) (a : ‖x‖ ≤ R) (k : ℕ) : ‖φ k * x ^ k‖ ≤ (p : ℝ)⁻¹ ^ k := by simpa using norm_term_le_of_coeffBoundedOnRadius h a a 1 0 k
theorem coeffBoundedOnRadius_recentredCoeff (h : coeffBoundedOnRadius φ R) (r : 0 < R) (a : ‖x‖ ≤ R) : coeffBoundedOnRadius (recentredCoeff φ x) R ∧ ∀ k, Summable fun j => (j + k).choose k * φ (j + k) * x ^ j := by
  have p1 := one_lt_prime_real₃ (p := p)
  have t k j : ‖(j + k).choose k * φ (j + k) * x ^ j‖ ≤ ((p * R) ^ k)⁻¹ * (p : ℝ)⁻¹ ^ j := by
    rw [inv_pow, ← mul_inv, ← one_div, le_div_iff₀ (by positivity), mul_assoc]
    refine (mul_le_mul_of_nonneg_right (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)) (by positivity)).trans (le_trans ?_ (h (j + k)))
    rw [norm_mul, norm_pow, pow_add, mul_assoc, mul_comm (_ ^ k), ← mul_assoc (_ ^ j), ← mul_pow, mul_comm ‖x‖]
    gcongr
  refine ⟨fun k => (le_div_iff₀ (by positivity)).1 (IsUltrametricDist.norm_tsum_le_of_forall_le fun j => (t k j).trans ?_), fun k => .of_norm_bounded (summable_inv_prime_pow.mul_left _) (t k)⟩
  rw [one_div]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) l2_q1.le)
theorem tsum_mul_pow_eq_tsum_mul_add_pow {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T3Space K] {φ g : ℕ → K} {x w : K} (s : Summable fun i : ℕ × ℕ => (i.2 + i.1).choose i.1 * φ (i.2 + i.1) * x ^ i.2 * w ^ i.1)
    (h : ∀ k, HasSum (fun j => (j + k).choose k * φ (j + k) * x ^ j) (g k)) : ∑' k, g k * w ^ k = ∑' k, φ k * (w + x) ^ k := by
  refine (s.hasSum.prod_fiberwise fun k => (h k).mul_right _).tsum_eq.trans (HasSum.tsum_eq ?_).symm
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 s.hasSum).sigma fun n => ?_)
  refine Eq.subst (motive := fun y => HasSum _ y) (Eq.symm ?_) (Finset.hasSum (Finset.HasAntidiagonal.antidiagonal n) fun i : ℕ × ℕ => (i.2 + i.1).choose i.1 * φ (i.2 + i.1) * x ^ i.2 * w ^ i.1)
  rw [(Commute.all w x).add_pow', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i m => by rw [add_comm i.2, Finset.HasAntidiagonal.mem_antidiagonal.1 m, nsmul_eq_mul]; ring
theorem series_recentredCoeff (h : coeffBoundedOnRadius φ R) (r : 0 < R) (a : ‖x‖ ≤ R) (b : ‖w‖ ≤ R) : ser (recentredCoeff φ x) w = ser φ (w + x) := tsum_mul_pow_eq_tsum_mul_add_pow (summable_choose_mul_coeff_mul_pow_mul_pow h a b) fun k => ((coeffBoundedOnRadius_recentredCoeff h r a).2 k).hasSum
theorem eq_of_ser_eq_of_coeffBoundedOnRadius {r : Qb p} (r0 : r ≠ 0) (h : coeffBoundedOnRadius φ ‖r‖) (k : coeffBoundedOnRadius ψ ‖r‖) (e : ∀ w, ‖w‖ ≤ ‖r‖ → ser φ w = ser ψ w) : φ = ψ := by
  have n := (norm_algebraMap' ℂ_[p] r).le
  have t {φ} (h : coeffBoundedOnRadius φ ‖r‖) : Tendsto (fun k => φ k * algebraMap (Qb p) ℂ_[p] r ^ k) atTop (𝓝 0) := squeeze_zero_norm (norm_coeff_mul_pow_le_inv_prime_pow h n) summable_inv_prime_pow.tendsto_atTop_zero
  have s (φ : ℕ → ℂ_[p]) z : ser (fun k => φ k * algebraMap (Qb p) ℂ_[p] r ^ k) z = ser φ (z * algebraMap (Qb p) ℂ_[p] r) := tsum_congr fun k => by ring
  refine funext fun j => mul_right_cancel₀ (pow_ne_zero j ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 r0)) (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_coeff_sub_le_of_ser_sub_le (t h) (t k) (fun z m => ?_) j)))
  rw [s, s, e _ ((norm_mul_le_of_norm_le_one (x := (z : ℂ_[p])) ((norm_algebraMap' ℂ_[p] z).trans_le m)).trans n), sub_self, norm_zero]
theorem recentredCoeff_recentredCoeff {r : Qb p} (r0 : r ≠ 0) (h : coeffBoundedOnRadius φ ‖r‖) (a : ‖x‖ ≤ ‖r‖) (b : ‖z‖ ≤ ‖r‖) : recentredCoeff (recentredCoeff φ x) z = recentredCoeff φ (z + x) := by
  have r1 := norm_pos_iff.2 r0
  refine eq_of_ser_eq_of_coeffBoundedOnRadius r0 (coeffBoundedOnRadius_recentredCoeff (coeffBoundedOnRadius_recentredCoeff h r1 a).1 r1 b).1 (coeffBoundedOnRadius_recentredCoeff h r1 (norm_add_le_of_norm_le_ultrametric₂ b a)).1 fun w m => ?_
  rw [series_recentredCoeff (coeffBoundedOnRadius_recentredCoeff h r1 a).1 r1 b m, series_recentredCoeff h r1 a (norm_add_le_of_norm_le_ultrametric₂ m b), series_recentredCoeff h r1 (norm_add_le_of_norm_le_ultrametric₂ b a) m, add_assoc]
theorem series_update_recentredCoeff_eq_sub (h : coeffBoundedOnRadius φ R) (r : 0 < R) (a : ‖x‖ ≤ R) : CurvesOverTowers.Bd (Function.update (recentredCoeff φ x) 0 0) R ∧ ∀ w, ‖w‖ ≤ R → ser (Function.update (recentredCoeff φ x) 0 0) w = ser φ (w + x) - ser φ x := by
  have b : CurvesOverTowers.Bd (Function.update (recentredCoeff φ x) 0 0) R := ⟨Function.update_self .., fun k => by cases k <;> simp [(coeffBoundedOnRadius_recentredCoeff h r a).1 _]⟩
  refine ⟨b, fun w m => ?_⟩
  rw [← series_recentredCoeff h r a m, ser, ser, (summable_coeff_mul_pow_of_bound b m).tsum_eq_zero_add, (Summable.of_norm_bounded summable_inv_prime_pow (norm_coeff_mul_pow_le_inv_prime_pow (coeffBoundedOnRadius_recentredCoeff h r a).1 m)).tsum_eq_zero_add]
  simp [recentredCoeff]
theorem derivCoeff_zero_galois_smul (σ : padicAbsGaloisGroup p) (h : coeffBoundedOnRadius φ R) (r : 0 < R) (a : ‖x‖ ≤ R) : dv (fun k => σ • φ k) (σ • x) 0 = σ • dv φ x 0 := by
  rw [dv_eq_succ_mul_recentredCoeff, dv_eq_succ_mul_recentredCoeff, Nat.cast_zero, zero_add, one_mul, one_mul]
  refine Eq.symm ((((coeffBoundedOnRadius_recentredCoeff h r a).2 1).hasSum.map (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)).tsum_eq.symm.trans (tsum_congr fun k => ?_))
  simp only [Function.comp_apply, map_mul, map_pow, map_natCast]
  rfl
variable {X : ClosedCurveField p} {t b b₁ : X.Ω} {V V₁ W : X.ValuationRings} {a a₁ ρ ρ₁ : Qb p} {A A₁ : CurveWithCusps X} {e : X.Au → ℤ_[p]}
theorem changeCentre_key (hp : p ≠ 2) (h : A.Lo t V ρ b e 0 φ) (k : A.IsCoveringWithSameCusps A₁) (h₁ : A₁.Lo (t - X.c a) V₁ ρ₁ b₁ (Set.indicator A₁.J e) 0 φ₁) (i : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V₁ ρ₁ b₁ ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (n : ‖z‖ ≤ ‖ρ₁‖) :
    dv φ₁ z = dv φ (z + a) := by
  have sh := h₁.2.1.2.2.2.1
  have ev W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V₁ ρ₁ b₁) : ((X.ev W (t - X.c a) : Qb p) : ℂ_[p]) + a = X.ev W t := by
    rw [(sub_const_mem_iff_and_ev_sub_const w.1.1).2 (i w).1.2.1, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_add, sub_add_cancel]; rfl
  have e1 : (a : ℂ_[p]) = X.ev V₁ t := by simpa [h₁.2.1.2.2.1, PadicComplex.coe_eq] using ev _ sh.2.1
  have n1 : ‖(a : ℂ_[p])‖ ≤ ‖ρ‖ := e1 ▸ norm_ev_le_of_mem_sheet h.2.1 (i sh.2.1)
  have n2 : ‖ρ₁‖ ≤ ‖ρ‖ := by
    obtain ⟨W, w, q⟩ := (sh.2.2.2.1 ρ₁ (by simp [h₁.2.1.2.2.1])).2.1
    have := ultrametric_norm_sub_le₂ (norm_ev_le_of_mem_sheet h.2.1 (i w)) n1
    rwa [← ev W w, add_sub_cancel_right, q, PadicComplex.coe_eq, norm_algebraMap'] at this
  have r0 := h.2.1.2.2.2.1.1
  obtain ⟨u1, u2⟩ := series_update_recentredCoeff_eq_sub h.1.2 (norm_pos_iff.2 r0) n1
  obtain ⟨-, rfl⟩ := localForm_unique hp h₁ (c' := 0) ⟨l2_bd u1 (norm_nonneg _) n2, h₁.2.1, h₁.2.2.1, fun m => by
    obtain ⟨y, f, q, -, ei, u⟩ := h.2.2.2 m
    have v := i sh.2.1
    have g W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := l2_ne hp (norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet h.2.1 w)) (u W w).2
    have f0 : X.ev V₁ f ≠ 0 := fun z => by simpa [z] using (g _ v).2.1
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (X.ev V₁ f)⁻¹ (NeZero.pos (p ^ m))
    refine ⟨X.c r * y, X.c (X.ev V₁ f)⁻¹ * f, by rw [mul_pow, ← map_pow, hr, q]; simp [l1_ap], by rw [place_ev_c_mul v.1.1 _ (u _ v).1, inv_mul_cancel₀ f0], fun s j => ?_, fun W w => ⟨mul_mem (c_mem_valuationSubring w.1.1 _) (u W (i w)).1, ?_⟩⟩
    · rw [map_mul, ei s (k.1.1 j), Set.indicator_of_mem j, mem_Fx_Cs_iff.1 ((l1_cs A₁).1 j), mul_left_comm]
    have s1 := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet h.2.1 (i w))
    have s2 := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet h.2.1 v)
    have E := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ (ultrametric_norm_sub_le₂ s1 s2) s2).2.2 (.all _ _)
    have x0 : exp (ser φ (X.ev V₁ t)) ≠ 0 := norm_ne_zero_iff.1 ((g _ v).2.2.trans_ne one_ne_zero)
    rw [sub_add_cancel, ← div_eq_iff x0] at E
    beta_reduce
    rw [← le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _), one_div, ← inv_pow, u2 _ ((norm_ev_le_of_mem_sheet h₁.2.1 w).trans n2), ev W w, e1, ← E, place_ev_c_mul w.1.1 _ (u W (i w)).1, PadicComplex.coe_eq, map_mul, map_inv₀,
      inv_mul_eq_div, div_sub_div _ _ ((map_ne_zero _).2 f0) x0, norm_div, norm_mul, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, (g _ v).2.1, (g _ v).2.2, mul_one, div_one,
      show ∀ a b c d : ℂ_[p], a * b - c * d = b * (a - d) - d * (c - b) from fun _ _ _ _ => by ring]
    exact ultrametric_norm_sub_le₂ ((norm_mul_le_of_norm_le_one (g _ v).2.2.le).trans (g _ (i w)).1) ((norm_mul_le_of_norm_le_one (g _ (i w)).2.2.le).trans (g _ v).1)⟩
  funext j
  rw [dv_eq_succ_mul_recentredCoeff, dv_eq_succ_mul_recentredCoeff, ← recentredCoeff_recentredCoeff r0 h.1.2 n1 (n.trans n2)]
  rfl
theorem derivCoeff_eq_of_common_place (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (h : A.Lo (t - X.c a) V ρ b e 0 φ) (h₁ : A.Lo (t - X.c a₁) V₁ ρ₁ b₁ e 0 φ₁) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b) (w₁ : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a₁) V₁ ρ₁ b₁)
    (n : ‖x‖ ≤ ‖ρ‖) (n₁ : ‖z‖ ≤ ‖ρ₁‖) (q : z + a₁ = x + a) : dv φ₁ z = dv φ x := by
  wlog l : ‖ρ₁‖ ≤ ‖ρ‖ generalizing a a₁ V V₁ ρ ρ₁ b b₁ φ φ₁ x z
  · exact (this h₁ h w₁ w n₁ n q.symm (not_le.1 l).le).symm
  obtain ⟨e1, s⟩ := sheet_of_sheet_sub_const h.2.1.2.2.2.1
  obtain ⟨e2, s₁⟩ := sheet_of_sheet_sub_const h₁.2.1.2.2.2.1
  have u := Sh_recenter s (e1 ▸ w) s₁.1 l
  have u₁ := Sh_recenter s₁ (e2 ▸ w₁) s₁.1 le_rfl
  have i : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a₁) V₁ ρ₁ b₁ ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b := e1.symm ▸ e2.symm ▸ fun U m => ((u.2 U).1 (s0_sub hp ht u₁.1 u.1 ((u₁.2 U).2 ⟨m, by
    rw [norm_div, div_le_one (norm_pos_iff.2 s₁.1), ← sub_sub_sub_cancel_right _ _ (X.ev V₁ t)]
    exact ultrametric_norm_sub_le₂ (mem_closedBall_iff_norm.1 m.1.2.2) (mem_closedBall_iff_norm.1 (e2 ▸ w₁ :).1.2.2)⟩))).1
  rw [show t - X.c a₁ = t - X.c a - X.c (a₁ - a) by rw [map_sub]; ring] at h₁ i
  rw [changeCentre_key hp h (curveWithCusps_le_self A) ((Set.indicator_eq_self.2 (fun g m => by_contra fun j => m (h.2.2.1.2.1 g j) : e.support ⊆ A.J)).symm ▸ h₁) i n₁, PadicComplex.coe_eq, map_sub]
  simp only [PadicComplex.coe_eq] at q
  exact congrArg _ (by linear_combination q)
theorem valuesAtPointsOverPoint : CurvesOverTowers.ValuesAtPointsOverPoint₂ := by
  intro p _ X hp A e d A₁ e₁ d₁ z k z₁ y₁
  obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p hp 2).1
  have sh := z.2.2.2.2.1
  have P {d₁} (y : LiesOverPoint₃ A d d₁) : ∃ a : Qb p, d₁.τ 1 = d.τ 1 - X.c a ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (d₁.τ 1) d₁.V d₁.ρ d₁.b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b ∧ d₁.z + a = d.z := by
    obtain ⟨s, j, a, y1, y2, y3⟩ := y
    refine ⟨a, y1, fun W w => ?_, y3⟩
    have := smul_mem_Sp sh (mem_Fx_singleton_iff.1 (sh.2.1 (inv_mem j))) (y2 (Set.smul_mem_smul_set w))
    rwa [inv_smul_smul, sh.2.2.2.1.2.2.1 _ (inv_mem j)] at this
  obtain ⟨a₁, t1, i1, q1⟩ := P y₁
  have n1 := (z₁.1 η hη).2.2.2.2.1
  refine ⟨fun b φ φ₁ h h₁ => q1 ▸ changeCentre_key hp h k (t1 ▸ (show A₁.Lo (d₁.τ 1) _ _ _ _ _ _ from h₁) :) (t1 ▸ i1 :) n1, fun g e₂ d₂ nm z₂ y₂ _ gn gt gb gz => ?_⟩
  obtain ⟨a₂, t2, i2, q2⟩ := P y₂
  have n2 := (z₂.1 η hη).2.2.2.2.1
  have s1 := z₁.2.2.2.2.1
  have s2 := z₂.2.2.2.2.1
  have n3 : ‖X.res g • d₁.z‖ ≤ ‖X.res g d₁.ρ‖ := by rwa [norm_padicAbsGalois_smul, norm_padicAbsGaloisGroup_apply]
  have q3 : d₂.z + a₂ = X.res g • d₁.z + X.res g a₁ := by rw [q2, ← gz, ← q1, ← padicAbsGalois_smul_coe]; exact map_add (galoisExtendCompletion _) _ _
  have t3 : g (d₁.τ 1) = d.τ 1 - X.c (X.res g a₁) := by rw [t1, map_sub, gt, c_res_eq_apply_c]
  obtain ⟨x, x1, x2⟩ : ∃ x, ‖x - X.res g a₁‖ ≤ ‖X.res g d₁.ρ‖ ∧ ‖x - a₂‖ ≤ ‖d₂.ρ‖ := by
    have : ‖a₂ - X.res g a₁‖ = ‖X.res g • d₁.z - d₂.z‖ := by
      rw [← norm_algebraMap' ℂ_[p], map_sub]
      simp only [PadicComplex.coe_eq] at q3
      exact congrArg _ (by linear_combination q3)
    rcases le_total ‖d₂.ρ‖ ‖X.res g d₁.ρ‖ with l | l
    · exact ⟨a₂, this ▸ ultrametric_norm_sub_le₂ n3 (n2.trans l), by simp⟩
    · exact ⟨X.res g a₁, by simp, by rw [norm_sub_rev, this]; exact ultrametric_norm_sub_le₂ (n3.trans l) n2⟩
  have s3 := sheet_smul_of_normalizes s1 gn
  obtain ⟨W, w, o⟩ := (s3.2.2.2.1.2.2.2.1 (x - X.res g a₁) (by rwa [s3.2.2.1, mem_closedBall_zero_iff])).2.1
  obtain ⟨W, rfl⟩ := MulAction.surjective g W
  replace w := (smul_mem_sheet_places_iff s1.2.2.2.1 g).1 w
  obtain ⟨W', w', o'⟩ := (s2.2.2.2.1.2.2.2.1 (x - a₂) (by rwa [s2.2.2.1, mem_closedBall_zero_iff])).2.1
  have m := gb ▸ smul_mem_Sp sh gt (i1 w)
  rw [t3, (sub_const_mem_iff_and_ev_sub_const m.1.1).2 m.1.2.1, sub_left_inj] at o
  rw [t2, (sub_const_mem_iff_and_ev_sub_const w'.1.1).2 (i2 w').1.2.1, sub_left_inj] at o'
  obtain ⟨δ, j, rfl⟩ := exists_smul_eq_of_ev_eq sh.1 sh.2.2.2.1 m (i2 w') (o.trans o'.symm)
  refine ⟨δ, j, ?_⟩
  rintro b _ ⟨φ, h, rfl⟩
  have N := l2_nat hp h (normalizes_mul₂ (nm δ j) gn)
  have S := (smul_mem_sheet_places_iff s1.2.2.2.1 (δ * g)).2 w
  have c := (l1_cs A).1 j
  rw [map_mul X.χ, chi_eq_one_of_mem_Fx_Cs c, one_mul] at N
  rw [map_mul X.res, res_eq_one_iff_fixes_Cs.2 c, one_mul, AlgEquiv.mul_apply, t3, map_sub, mem_Fx_singleton_iff.1 (sh.2.1 j), mem_Fx_Cs_iff.1 c] at N S
  obtain ⟨c₂, φ₂, h₂⟩ := z₂.2.2.2.2.2 _ N.2.2.1
  obtain rfl := (l1_z X.ep h₂.2).1.2 fun s i q => by_contra fun ne => let ⟨H, o, u⟩ := N.2.2.1.2.2 _ (compl_singleton_mem_nhds (Ne.symm ne))
    u s (o.2.2 _ s2.2.2.2.1.2.1.1.1 z₂.2.2.2.1 s i q) rfl
  refine ⟨φ₂, h₂, ?_⟩
  rw [derivCoeff_eq_of_common_place hp sh.1 N (t2 ▸ h₂ :) S (mul_smul δ g W ▸ t2 ▸ w' :) n3 n2 q3, derivCoeff_zero_galois_smul _ h.1.2 (norm_pos_iff.2 s1.2.2.2.1.1) n1]
theorem valuesAtPointsOverPoint_holds : CurvesOverTowers.ValuesAtPointsOverPoint₂ := valuesAtPointsOverPoint
end ProPGrothendieck.CurvesOverTowers

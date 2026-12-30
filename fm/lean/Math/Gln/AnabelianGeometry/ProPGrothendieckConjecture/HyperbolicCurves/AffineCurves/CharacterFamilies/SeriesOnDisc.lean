import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem k2_rows {C : Type} [Field C] {n r : ℕ} (Y : Matrix (Fin n) (Fin r) C) (h : ∀ w, Y *ᵥ w = 0 → w = 0) : ∃ i : Fin r → Fin n, (Y.submatrix i id).det ≠ 0 := by
  obtain ⟨κ, a, ia, s, l⟩ := exists_linearIndependent' C Y.row
  have := Fintype.ofInjective a ia
  have e := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [LinearMap.ker_eq_bot'.2 h, finrank_bot, add_zero, Module.finrank_fin_fun, ← Matrix.rank, Matrix.rank_eq_finrank_span_row, ← s, finrank_span_eq_card l] at e
  let b := (Fintype.equivFinOfCardEq e).symm
  exact ⟨a ∘ b, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (l.comp b b.injective))).ne_zero⟩
variable {p : ℕ} [Fact p.Prime] {f g : ℂ_[p]⟦X⟧} {F G : ℂ_[p] → ℂ_[p]} (σ τ : padicAbsGaloisGroup p)
theorem k2_p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
variable (p) in
def k2T : Subring (ℂ_[p]⟦X⟧ × (ℂ_[p] → ℂ_[p])) where
  carrier := {x | (∃ M, Bd (p : ℝ)⁻¹ M x.1) ∧ ∀ z, ‖z‖ < (p : ℝ)⁻¹ → sv x.1 z = x.2 z}
  zero_mem' := ⟨⟨0, series_bounded_zero le_rfl⟩, fun z _ => mp_zero z⟩
  one_mem' := ⟨⟨1, series_bounded_one⟩, fun z _ => mp_one z⟩
  neg_mem' := fun ⟨⟨M, a⟩, b⟩ => ⟨⟨M, series_bounded_neg a⟩, fun z h => (mp_neg _ z).trans (congrArg _ (b z h))⟩
  add_mem' := fun ⟨⟨M, a⟩, b⟩ ⟨⟨N, c⟩, d⟩ => ⟨⟨max M N, series_bounded_add k2_p0.le (series_bounded_mono a k2_p0.le le_rfl (le_max_left _ _)) (series_bounded_mono c k2_p0.le le_rfl (le_max_right _ _))⟩,
    fun z h => (mp_add a c h).trans (congrArg₂ _ (b z h) (d z h))⟩
  mul_mem' := fun ⟨⟨_, a⟩, b⟩ ⟨⟨_, c⟩, d⟩ => ⟨⟨_, series_bounded_mul k2_p0.le a c⟩, fun z h => (mp_mul a c h).trans (congrArg₂ _ (b z h) (d z h))⟩
theorem seriesOnDisc_fst_eq {x y} (a : x ∈ k2T p) (b : y ∈ k2T p) (h : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → x.2 z = y.2 z) : x.1 = y.1 :=
  mp_ident a.1.choose_spec b.1.choose_spec k2_p0 k2_p0 fun z o => (a.2 z o).trans ((h z o).trans (b.2 z o).symm)
theorem bounded_C₃ (R : ℝ) (c : ℂ_[p]) : Bd R ‖c‖ (C c) := fun k => by
  rw [coeff_C]; split_ifs with o <;> simp [o]
theorem C_mem_seriesOnDisc (c : ℂ_[p]) : (C c, fun _ => c) ∈ k2T p := ⟨⟨_, bounded_C₃ _ c⟩, fun z _ => mp_C c z⟩
theorem exp_mem_seriesOnDisc {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : (ex a, fun z => NormedSpace.exp (z * a)) ∈ k2T p :=
  ⟨⟨1, series_bounded_expSeries Fact.out mp_norm_p k2_p0.le (by rwa [inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)])⟩, fun z _ => mp_ex a z⟩
theorem det_eq_zero_on_disc_of_series_det {r : ℕ} (P : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (Y : ℂ_[p] → Matrix (Fin r) (Fin r) ℂ_[p]) (h : ∀ i j, (P i j, fun z => Y z i j) ∈ k2T p) (d : P.det = 0) (z : ℂ_[p]) (o : ‖z‖ < (p : ℝ)⁻¹) :
    (Y z).det = 0 := by
  let M : Matrix (Fin r) (Fin r) (k2T p) := fun i j => ⟨_, h i j⟩
  have a : M.det.1.1 = P.det := ((RingHom.fst _ _).comp (k2T p).subtype).map_det M
  have b : M.det.1.2 z = (Y z).det := ((Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp (k2T p).subtype)).map_det M
  rw [← b, ← M.det.2.2 z o, a, d, mp_zero]
abbrev cyclotomicScalar : ℂ_[p] := zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)
theorem norm_cyclotomicScalar : ‖cyclotomicScalar σ‖ = 1 := (norm_zC₂ _).trans (PadicInt.isUnit_iff.1 (Units.isUnit _))
theorem cyclotomicScalar_ne_zero : cyclotomicScalar σ ≠ 0 := norm_ne_zero_iff.1 (norm_cyclotomicScalar σ ▸ one_ne_zero)
theorem k2_m (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := map_mul (galoisExtendCompletion σ) a b
theorem galois_smul_pow_complex (a : ℂ_[p]) (k : ℕ) : σ • a ^ k = (σ • a) ^ k := map_pow (galoisExtendCompletion σ) a k
theorem galois_mul_smul_complex (a : ℂ_[p]) : (σ * τ) • a = σ • τ • a := mul_smul σ τ a
theorem k2_1 (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := one_smul (padicAbsGaloisGroup p) a
theorem k2_gh : ga σ f = (rescale (cyclotomicScalar σ)).comp (PowerSeries.map (galoisExtendCompletion σ)) f := congrArg (rescale _) (PowerSeries.ext fun k => by rw [coeff_mk, coeff_map]; rfl)
theorem k2_co (k : ℕ) : coeff k (ga σ f) = cyclotomicScalar σ ^ k * σ • coeff k f := by rw [ga, coeff_rescale, coeff_mk]
theorem galoisSeries_comp : ga σ (ga τ f) = ga (σ * τ) f := by
  ext k
  simp only [k2_co, cyclotomicScalar, map_mul, Units.val_mul, k2_m, galois_smul_pow_complex, galois_smul_zC, galois_mul_smul_complex, mul_pow, mul_assoc]
theorem k2_g1 : ga 1 f = f := by ext k; simp [k2_co, cyclotomicScalar, k2_1]
def seriesGaloisRingEquiv : ℂ_[p]⟦X⟧ ≃+* ℂ_[p]⟦X⟧ where
  toFun := ga σ
  invFun := ga σ⁻¹
  left_inv _ := by rw [galoisSeries_comp, inv_mul_cancel, k2_g1]
  right_inv _ := by rw [galoisSeries_comp, mul_inv_cancel, k2_g1]
  map_mul' _ _ := by simp only [k2_gh, map_mul]
  map_add' _ _ := by simp only [k2_gh, map_add]
theorem bounded_galoisSeries {R M : ℝ} (h : Bd R M f) : Bd R M (ga σ f) := fun k => by
  rw [k2_co, norm_mul, norm_pow, norm_cyclotomicScalar, one_pow, one_mul, norm_padicAbsGalois_smul]; exact h k
theorem galoisSeries_exp (a : ℂ_[p]) : ga σ (ex a) = ex (cyclotomicScalar σ * σ • a) := by
  ext k
  have : σ • algebraMap ℚ ℂ_[p] (1 / k.factorial) = algebraMap ℚ ℂ_[p] (1 / k.factorial) := by
    rw [eq_ratCast]; exact map_ratCast (MulSemiringAction.toRingHom _ ℂ_[p] σ) _
  simp only [k2_co, ex, coeff_rescale, coeff_exp, k2_m, galois_smul_pow_complex, this, mul_pow, mul_assoc]
theorem value_galoisSeries (z : ℂ_[p]) : sv (ga σ f) z = σ • sv f (σ⁻¹ • (cyclotomicScalar σ * z)) := by
  refine Eq.trans ?_ (Function.LeftInverse.map_tsum (g := galoisExtendCompletion σ) (g' := galoisExtendCompletion σ⁻¹) _ (galoisExtendCompletion_continuous _) (galoisExtendCompletion_continuous _) (inv_smul_smul σ)).symm
  refine tsum_congr fun k => ?_
  rw [← padicAbsGalois_smul_def, k2_co, k2_m, galois_smul_pow_complex, ← galois_mul_smul_complex, mul_inv_cancel, k2_1]; ring
theorem norm_inv_smul_cyclotomicScalar_mul (z : ℂ_[p]) : ‖σ⁻¹ • (cyclotomicScalar σ * z)‖ = ‖z‖ := by rw [norm_padicAbsGalois_smul, norm_mul, norm_cyclotomicScalar, one_mul]
theorem galoisSeries_mem_seriesOnDisc (h : (f, F) ∈ k2T p) : (ga σ f, fun z => σ • F (σ⁻¹ • (cyclotomicScalar σ * z))) ∈ k2T p :=
  ⟨h.1.imp fun _ => bounded_galoisSeries σ, fun z o => (value_galoisSeries σ z).trans (congrArg _ (h.2 _ (norm_inv_smul_cyclotomicScalar_mul σ z ▸ o)))⟩
theorem k2_exp (z a : ℂ_[p]) : σ • NormedSpace.exp (σ⁻¹ • (cyclotomicScalar σ * z) * a) = NormedSpace.exp (z * (cyclotomicScalar σ * σ • a)) := by
  rw [← mp_ex, ← value_galoisSeries, galoisSeries_exp, mp_ex]
theorem galoisSeries_mem_exponentialRing {L : Set ℂ_[p]} (h : ∀ a ∈ L, cyclotomicScalar σ * σ • a ∈ L) (o : f ∈ ExponentialSumRing L) : ga σ f ∈ ExponentialSumRing L := by
  refine (Subring.closure_le (t := (ExponentialSumRing L).comap (seriesGaloisRingEquiv σ).toRingHom)).2 (fun f o => Subring.subset_closure fun R => ?_) o
  obtain ⟨s, a, b, M, c, rfl⟩ := o R
  refine ⟨s, fun k => ⟨_, h _ (a k).2⟩, fun k => ga σ (b k), M, fun k => bounded_galoisSeries σ (c k), ?_⟩
  simp only [map_sum, map_mul, ← galoisSeries_exp]; rfl
theorem k2_rr' {L : Set ℂ_[p]} (h : ∀ a ∈ L, cyclotomicScalar σ * σ • a ∈ L) (h' : ∀ a ∈ L, ∃ b ∈ L, a = cyclotomicScalar σ * σ • b) : seriesGaloisRingEquiv σ f ∈ ExponentialSumRing L ↔ f ∈ ExponentialSumRing L := by
  refine ⟨fun o => (seriesGaloisRingEquiv σ).left_inv f ▸ galoisSeries_mem_exponentialRing σ⁻¹ (fun a m => ?_) o, galoisSeries_mem_exponentialRing σ h⟩
  obtain ⟨b, m, rfl⟩ := h' a m
  rwa [k2_m, galois_smul_zC, ← galois_mul_smul_complex, inv_mul_cancel, k2_1, ← mul_assoc, ← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one, one_mul]
theorem exp_mul_C_mem_exponentialRing {L : Set ℂ_[p]} {a : ℂ_[p]} (h : a ∈ L) (c : ℂ_[p]) : ex a * C c ∈ ExponentialSumRing L :=
  Subring.subset_closure fun R => ⟨1, fun _ => ⟨a, h⟩, fun _ => C c, _, fun _ => bounded_C₃ R c, by simp⟩
theorem expSeries_injective {a b : ℂ_[p]} (h : ex a = ex b) : a = b := by simpa [ex, coeff_rescale] using congrArg (coeff 1) h
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (hp : p ≠ 2) (hl : IsBoundedHom O l) (ζ : CharacterSpace₂ p O) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹)
include hl hz
theorem norm_mul_line_le_inv {u : Q} (h : u ∈ O) : ‖z * l u‖ ≤ (p : ℝ)⁻¹ := (norm_mul _ _).le.trans ((mul_le_of_le_one_right (norm_nonneg _) (hl.2 u h)).trans hz.le)
include hp
theorem k2_pt : ∃ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := by
  classical
  have e := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  have c : ContinuousOn (NormedSpace.exp : ℂ_[p] → _) {x | ‖x‖ ≤ (p : ℝ)⁻¹} :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun x a y b => by simpa [dist_eq_norm] using (e x y a b).2.1.le).continuousOn
  have l1 : l 1 = 0 := by simpa using (hl.1.2.2.2 1 (one_mem _) 1 (one_mem _)).2
  refine ⟨⟨fun u => if u ∈ O then ζ.1 u * NormedSpace.exp (z * l u) else 0, ⟨?_, continuousOn_const, by simp [l1, ζ.2.1.2.2.1], fun a m b n => ⟨?_, by simp⟩⟩, fun u o => if_neg o⟩, fun u o => if_pos o⟩
  · exact (ζ.2.1.1.mul (c.comp (continuousOn_const.mul hl.1.2.1) fun u o => norm_mul_line_le_inv hl hz o)).congr fun u o => if_pos o
  · simp only [if_pos m, if_pos n, if_pos (mul_mem m n), (ζ.2.1.2.2.2 a m b n).1, (hl.1.2.2.2 a m b n).2, Pi.one_apply, one_mul, mul_add, (e _ _ (norm_mul_line_le_inv hl hz m) (norm_mul_line_le_inv hl hz n)).2.2 (.all _ _)]
    ring
theorem isExponentialOnLine_and_eq_one {m : ℕ} (t : ∀ u ∈ O, ζ.1 u ^ p ^ m = 1) (ψ : CharacterSpace₂ p O) (h : ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u)) : IsExponentialOnLine l m z ψ ∧ ∀ u ∈ O, ψ.1 u = 1 → ζ.1 u = 1 := by
  have e := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have b : ∀ (k : ℕ) (a : ℂ_[p]), ‖a‖ ≤ (p : ℝ)⁻¹ → ‖k * a‖ ≤ (p : ℝ)⁻¹ := fun k a o =>
    (norm_mul _ _).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)).trans o)
  have w : ∀ (k : ℕ) (a : ℂ_[p]), ‖a‖ ≤ (p : ℝ)⁻¹ → NormedSpace.exp a ^ k = NormedSpace.exp (k * a) := fun k a o => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ, i, Nat.cast_succ, add_mul, one_mul, (e _ _ (b k a o) o).2.2 (.all _ _)]
  have q : ∀ u ∈ O, ψ.1 u ^ p ^ (m + 2) = NormedSpace.exp ((p ^ (m + 2) : ℕ) * (z * l u)) := fun u o => by
    rw [h u o, mul_pow, w _ _ (norm_mul_line_le_inv hl hz o), pow_add p, pow_mul, t u o, one_pow, one_mul]
  refine ⟨⟨hz.le.trans ((inv_le_one_of_one_le₀ p1).trans (one_le_pow₀ p1)), fun u o => by rw [q u o, mul_assoc, Nat.cast_pow]⟩, fun u o v => ?_⟩
  have y := (e _ 0 (b (p ^ (m + 2)) _ (norm_mul_line_le_inv hl hz o)) (by simp)).2.1
  rw [← q u o, v, one_pow, NormedSpace.exp_zero, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero, mul_eq_zero] at y
  rw [← v, h u o, y.resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), NormedSpace.exp_zero, mul_one]
end
end ProPGrothendieck.HyperbolicCurves

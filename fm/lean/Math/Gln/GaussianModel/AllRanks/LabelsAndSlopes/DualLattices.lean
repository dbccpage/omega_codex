import Gln.GaussianModel.AllRanks.Chart.Sheets
import Gln.GaussianModel.AllRanks.HodgeSign.TubeReflection
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ChartLattices

namespace Grand.Label
open MeasureTheory Matrix Set Tube Entry 𝔸 Chain
open HodgeSignConclusion (Orth)
open scoped RealInnerProductSpace
variable {n d : ℕ} {c : Chain n} {t τ ρ : ℝ} {ξ : Euc (Fin n)} {k : ℤ} {β φ : Test (Fin n) ℝ}

section
variable {N : Window} (U : Chart n N)

noncomputable def pair (c : Chain n) : Euc (Fin n) →ₗ[ℝ] Fin n → ℝ := .pi fun i => (N.size : ℝ) • innerₗ _ (cols U c i)

theorem pair_apply (c ξ i) : pair U c ξ i = N.size * ⟪cols U c i, ξ⟫ := rfl

theorem inner_pos (c v ξ) : ⟪(N.size : ℝ) • pos U c v, ξ⟫ = v ⬝ᵥ pair U c ξ := by
  simp [pos, Fintype.linearCombination_apply, real_inner_smul_left, sum_inner, dotProduct, pair_apply, Finset.mul_sum, mul_left_comm]

def IsDual (L : AddSubgroup (N.Point n)) (ξ : Euc (Fin n)) : Prop := ∀ v, (v, 0) ∈ L → ∃ m : ℤ, ⟪v, ξ⟫ = m

theorem isDual_of_psi {ξ : Fin n → 𝔸} (m : finite ξ ∈ lattice (Fin n) (N.mod : ℚ)⁻¹) (h : ∀ u ∈ c.group N.mod t, psi (ξ ⬝ᵥ u) = 1) :
    IsDual (c.atoms N t) (real ξ) := fun v ⟨y, a, b⟩ => by
  have e := h _ b
  rw [psi_of_mem, Real.fourierChar_apply', Circle.exp_eq_one] at e
  · refine e.imp fun m e => mul_left_cancel₀ Real.two_pi_pos.ne' (Eq.trans ?_ (e.trans (mul_comm _ _)))
    simp [dotProduct, Prod.fst_sum, PiLp.inner_apply]
  rw [dotProduct, Prod.snd_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨r, hr, e₁⟩ := mem_multiples.1 (mem_lattice.1 m i)
  obtain ⟨s, hs, e₂⟩ := mem_multiples.1 (mem_lattice.1 (Window.inCell_zero.1 a) i)
  change finite ξ i * y i ∈ _
  rw [← e₁, ← e₂, smul_mul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]
  exact mul_mem hr hs

variable {U}

theorem IsDual.exists_pair (h : IsDual (U.datum.lattice (U.g c)) ξ) : ∃ t, pair U c ξ = pt t := by
  choose t e using fun j => h ((N.size : ℝ) • cols U c j) <| by
    convert nsmul_mem (point_mem U c (atom_mem U (Pi.single j 1))) N.size using 1
    rw [point_eq, atom_fst, pos_single, Nat.cast_smul_eq_nsmul]
    exact Prod.ext rfl (funext fun i => by simp)
  exact ⟨t, funext fun j => (real_inner_smul_left ..).symm.trans (e j)⟩

theorem norm_le_pair (h : U.IsSharp c) (ξ) : N.size * spacing U * ‖ξ‖ ≤ n * ‖pair U c ξ‖ := by
  obtain rfl | z := eq_or_ne ξ 0; · simp
  obtain ⟨v, e⟩ := pos_surjective h ξ
  have a := inner_pos U c v ξ
  have b : v ⬝ᵥ pair U c ξ ≤ n * (‖v‖ * ‖pair U c ξ‖) := (le_abs_self _).trans <|
    (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (norm_le_pi_norm v i) (norm_le_pi_norm (pair U c ξ) i)).trans_eq (by simp)
  rw [← a, e, real_inner_smul_left, real_inner_self_eq_norm_sq] at b
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 z)
  linarith [mul_le_mul_of_nonneg_left b (spacing_pos U).le, mul_le_mul_of_nonneg_left (e ▸ le_norm_pos h v) (by positivity : 0 ≤ n * ‖pair U c ξ‖)]

theorem pair_bijective (h : U.IsSharp c) : Function.Bijective (pair U c) := by
  have i : Function.Injective (pair U c) := (injective_iff_map_eq_zero _).2 fun ξ e => norm_le_zero_iff.1 <|
    le_of_mul_le_mul_left (by simpa [e] using norm_le_pair h ξ) (mul_pos (Nat.cast_pos.2 (NeZero.pos N.size)) (spacing_pos U))
  exact ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 i⟩

theorem norm_pair_sub_le (h : U.IsSharp c) (c' ξ) : ‖pair U c' ξ - pair U c ξ‖ ≤ ‖pair U c ξ‖ / 100 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.pos_of_ne_zero c.dim_ne_zero))
  rw [Pi.sub_apply, pair_apply, pair_apply, ← mul_sub, ← inner_sub_left, norm_mul, Real.norm_natCast]
  have a := (norm_inner_le_norm (𝕜 := ℝ) (cols U c' i - cols U c i) ξ).trans
    (mul_le_mul_of_nonneg_right ((dist_eq_norm _ _).ge.trans (dist_le_pi_dist _ _ i)) (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ n * N.size), norm_le_pair h ξ,
    mul_le_mul_of_nonneg_left (dist_cols_le U c' c) (by positivity : 0 ≤ N.size * ‖ξ‖)]

variable (U) in
theorem exists_dual_radius : ∃ ρ > 0, ∀ c, U.IsSharp c → ∀ ξ, IsDual (U.datum.lattice (U.g c)) ξ → ‖ξ‖ < ρ → ξ = 0 := by
  obtain ⟨C, hC, le⟩ := (isBounded_cols U).exists_pos_norm_le
  have s := NeZero.pos N.size
  refine ⟨1 / (N.size * C), by positivity, fun c h ξ dual l => (map_eq_zero_iff _ (pair_bijective h).1).1 ?_⟩
  obtain ⟨t, e⟩ := dual.exists_pair
  refine e.trans (pt_eq_zero.2 (eq_zero_of_norm_pt ((pi_norm_lt_iff one_pos).2 fun i => lt_of_le_of_lt ?_ ((lt_div_iff₀' (by positivity)).1 l))))
  rw [← e, pair_apply, norm_mul, Real.norm_natCast, mul_assoc]; gcongr
  exact (norm_inner_le_norm _ _).trans (by gcongr; exact (norm_le_pi_norm _ i).trans (le _ ⟨c, rfl⟩))

theorem exists_cell (cl : U.datum.Clean) (c : Chain n) (a : N.Cell n) : ∃ x ∈ U.datum.lattice (U.g c), x.2 = a := by
  obtain ⟨b, rfl⟩ := mulVec_surjective_iff_isUnit.2 cl.2 a
  exact ⟨_, point_mem U c (atom_mem U fun i => (b i).val), by simp [atom]⟩

theorem half_shrink (h : U.IsSharp c) (cl : U.datum.Clean) (A : U.Adapted k) (dv : d ∣ N.mod) (f : N.Fits φ) (f' : N.Fits (shrink d φ)) (a a') :
    half (exactCut N k a') (shrink d φ) c = half (exactCut N k a) φ c + (φ 0 - (U.ball c).mass φ) * c.zp d := by
  have := Free.shrink (atoms_enter h ▸ free_lattice h cl.1) h.z_eq (enter_mem h) dv f f'
    (atoms_enter h ▸ fun _ => pure_lattice cl (dv.trans (Dvd.intro_left _ N.den_mul_mod)))
  rw [mass_eq h f ⟨le_rfl, h.enter_lt⟩, mass_eq h f' ⟨le_rfl, h.enter_lt⟩] at this
  rw [h.half_eq A a f, h.half_eq A a' f', h.before_eq f (h.cutTime_mem k), h.before_eq f' (h.cutTime_mem k), this.1, this.2]; ring

end

variable {M : ℕ} [NeZero M] {U : Chart n (.sym M)}

theorem isDual_of_orth {L} {ξ : (Window.sym M).Point n} (h : ∀ x ∈ L, Orth ξ x) : IsDual (N := .sym M) L ξ.1 := fun v m => by
  obtain ⟨k, a, b⟩ := h _ m
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (b.symm.trans (dotProduct_zero _))
  exact ⟨m, mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (M : ℝ))) (by simpa [EuclideanSpace.inner_eq_star_dotProduct] using a)⟩

theorem mem_fullTimes (h : U.IsSharp c) (m : t ∈ Ioo (U.enter c) (U.leave c)) : t ∈ c.fullTimes M :=
  ⟨h.mem_times m.2, _, m.1, by rw [h.meets_enter.ball, Datum.rank_ball]⟩

theorem meanMass_eq (h : U.IsSharp c) (m : t ∈ Ico (U.enter c) (U.leave c)) : (c.ball (.sym M) t).meanMass = (U.ball c).density := by
  rw [(h.meets m).ball]; exact HodgeSignConclusion.meanMass_sharp h.isSharp_ball (Datum.rank_ball ..)

theorem flip_eq (h : U.IsSharp c) (m : t ∈ Ioo (U.enter c) (U.leave c)) (m' : τ ∈ Ioo (U.enter c) (U.leave c)) :
    c.flip M t = c.flip M τ + (τ - t) * (U.ball c).density := by
  rw [← sub_eq_iff_eq_add', c.flip_sub M (mem_fullTimes h m) (mem_fullTimes h m'),
    intervalIntegral.integral_congr fun r hr => meanMass_eq h (Ioo_subset_Ico_self (ordConnected_Ioo.uIcc_subset m m' hr))]
  simp

theorem exists_flip (h : U.IsSharp c) : ∃ t ∈ Ioo (U.enter c) (U.leave c),
    (∀ β : Test (Fin n) ℝ, β.level ∣ M → (U.ball c).mass (Test.mirror β) = (U.ball c).density * c.mirror.mass M (c.flip M t) β) ∧
      ∀ ξ, ξ ∈ c.mirror.atoms (.sym M) (c.flip M t) ↔ ∀ x ∈ U.datum.lattice (U.g c), Orth ξ x := by
  obtain ⟨t, ⟨a, b⟩, m⟩ := (Measure.dense_of_ae ((c.mass_flip M).and (c.atoms_flip M h.z_eq))).exists_between h.enter_lt
  have m' := Ioo_subset_Ico_self m
  refine ⟨t, m, fun β l => ?_, fun ξ => ?_⟩
  · replace l := β.level_mirror_dvd.trans l
    rw [← mass_eq h (Window.fits_of_level l l) m', ← meanMass_eq h m']; exact a (mem_fullTimes h m) β
  · simp only [b (mem_fullTimes h m), HodgeSignConclusion.psi_eq_one_iff, (h.mem_Ico_iff.1 m').2]

theorem mirror_sharp (h : U.IsSharp c) : c.mirror.z = 0 := (c.mirror_z_eq_zero (Chart.inTube h.mem)).2 h.z_eq

structure Narrow (U : Chart n (.sym M)) (c : Chain n) (β : Test (Fin n) ℝ) : Prop where
  level : β.level ∣ M
  zero : β 0 = 1
  eq_zero : ∀ ξ, (∀ x ∈ U.datum.lattice (U.g c), Orth ξ x) → β ((Window.sym M).point ξ) ≠ 0 → ξ = 0

theorem fits_mirror (l : β.level ∣ M) : (Window.sym M).Fits (Test.mirror β) := Window.fits_of_level (β.level_mirror_dvd.trans l) (β.level_mirror_dvd.trans l)

theorem Narrow.spec (b : Narrow U c β) (h : U.IsSharp c) : (U.ball c).mass (Test.mirror β) = (U.ball c).density ∧ ∀ t ∈ Ioo (U.enter c) (U.leave c),
    c.flip M t + (t - U.enter c) * (U.ball c).density = c.G (Test.mirror β) - c.before M (U.enter c) (Test.mirror β) := by
  obtain ⟨τ, m, mass, atoms⟩ := exists_flip h
  have one (t) (l : t ≤ c.flip M τ) : c.mirror.mass M t β = 1 := by
    refine ((c.mirror.hasSum_mass (.sym M) (mirror_sharp h) (c.mirror.isLowerSet_times M l (c.flip_mem M (mem_fullTimes h m)).1)
      (Window.fits_of_level b.level b.level)).unique (hasSum_single 0 fun ξ => not_imp_comm.1 fun z => ?_)).trans (by simpa using b.zero)
    exact Subtype.ext (b.eq_zero ξ ((atoms ξ).1 (c.mirror.atoms_mono _ l ξ.2)) z)
  have e := mass β b.level
  rw [one _ le_rfl, mul_one] at e
  refine ⟨e, fun t m' => ?_⟩
  have : c.mirror.before M (c.flip M τ) β = c.flip M τ := by
    rw [before, b.zero, setIntegral_eq_zero_of_forall_eq_zero (t := Iic _) fun t l => sub_eq_zero.2 (one t l)]; ring
  linear_combination flip_eq h m' m + c.before_flip M (mem_fullTimes h m) β - this - h.before_eq (fits_mirror b.level) (Ioo_subset_Icc_self m) - (τ - U.enter c) * e

theorem lt_of_cell_ne (hρ : 0 < ρ) {q : ℚ} (hq : q ≠ 0) {x} (z : Test.cell (Entry.round (Euc (Fin n)) ρ) 0 q x ≠ 0) :
    finite x ∈ lattice (Fin n) q ∧ ‖real x‖ < ρ := by
  classical
  rw [Test.cell_apply _ _ hq, ite_ne_right_iff, sub_zero] at z
  exact ⟨z.1, lt_of_not_ge (mt (isBump_round hρ).support z.2)⟩

theorem cell_round_zero (hρ : 0 < ρ) {q : ℚ} (hq : q ≠ 0) : Test.cell (Entry.round (Euc (Fin n)) ρ) 0 q 0 = 1 := by
  simp [Test.cell_apply _ _ hq, (isBump_round hρ).zero]

variable (U) in
theorem exists_narrow : ∃ β : Test (Fin n) ℝ, β.level ∣ M ∧ ∀ c, U.IsSharp c → Narrow U c β := by
  obtain ⟨ρ, hρ, short⟩ := exists_dual_radius U
  have l := Test.level_cell_dvd (Entry.round (Euc (Fin n)) ρ) (zero_mem _) (dvd_refl M)
  refine ⟨_, l, fun c h => ⟨l, cell_round_zero hρ (NeZero.ne _), fun ξ o z => ?_⟩⟩
  obtain ⟨a, b⟩ := lt_of_cell_ne hρ (NeZero.ne _) z
  exact Prod.ext (short c h _ (isDual_of_orth o) b) ((Window.inCell_lift ξ.2).unique (Window.inCell_zero.2 a))

theorem narrow_of_clean (cl : U.datum.Clean) : 
    ∃ ρ > 0, ∀ c (β : Test (Fin n) ℝ), U.IsSharp c → β.level ∣ M → β 0 = 1 → (∀ x, β x ≠ 0 → ‖real x‖ < ρ) → Narrow U c β := by
  obtain ⟨ρ, hρ, short⟩ := exists_dual_radius U
  refine ⟨ρ, hρ, fun c β h l z s => ⟨l, z, fun ξ o z => ?_⟩⟩
  have e := short c h _ (isDual_of_orth o) (s ((Window.sym M).point ξ) z)
  refine Prod.ext e (funext fun i => ?_)
  obtain ⟨x, m, hx⟩ := exists_cell cl c (Pi.single i 1)
  obtain ⟨k, a, b⟩ := o x m
  obtain rfl : k = 0 := by simpa [e] using a.symm
  simpa [hx] using b

theorem mirror_fibreWeight (h : U.IsSharp c) (cl : U.datum.Clean) : c.mirror.zp M = (U.ball c).density * c.zp M := by
  obtain ⟨ρ, hρ, narrow⟩ := narrow_of_clean cl
  have q : (M : ℚ) ≠ 0 := NeZero.ne _
  let β := Test.cell (Entry.round (Euc (Fin n)) ρ) 0 1
  have b := narrow c β h (by simp [β]) (cell_round_zero hρ one_ne_zero) fun x z => (lt_of_cell_ne hρ one_ne_zero z).2
  have r : 0 < ρ / M := div_pos hρ (Nat.cast_pos.2 (NeZero.pos M))
  have e : shrink M β = Test.cell (Entry.round _ (ρ / M)) 0 (M : ℚ)⁻¹ := by
    ext x
    rw [shrink_apply q, Test.cell_apply _ _ one_ne_zero, Test.cell_apply _ _ (inv_ne_zero q), round_apply hρ.ne', round_apply r.ne', map_smul finite, map_smul real]
    classical
    refine if_congr (by simp [mem_lattice, mem_multiples_iff (inv_ne_zero q)]) (congrArg _ ?_) rfl
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_div, inv_mul_eq_div]
  have b' := narrow c _ h (Test.level_cell_inv_dvd _ (zero_mem _) dvd_rfl) (cell_round_zero r (inv_ne_zero q))
    fun x z => (lt_of_cell_ne r (inv_ne_zero q) z).2.trans_le (div_le_self hρ.le (Nat.one_le_cast.2 NeZero.one_le))
  rw [← e] at b'
  have back : shrink M (Test.mirror (shrink M β)) = Test.mirror β := by
    ext x
    simp only [shrink, dite_eq_right q, Test.mirror_dilate, map_inv, Test.dilate_apply, Test.smul_apply]
    rw [inorm_of_rat (.mk0 _ q) rfl, inv_one, one_pow, one_smul, smul_smul, Units.inv_mul, one_smul]
  have key := (Free.shrink (atoms_enter h ▸ free_lattice h cl.1) h.z_eq (enter_mem h) (dvd_refl M) (fits_mirror b'.level) (back ▸ fits_mirror b.level)
    (atoms_enter h ▸ fun _ => pure_lattice cl (dvd_pow_self M two_ne_zero))).2
  have G := c.G_shrink q (Test.mirror (shrink M β))
  rw [back, mass_eq h (fits_mirror b'.level) ⟨le_rfl, h.enter_lt⟩, (b'.spec h).1] at key
  rw [back, Test.integral_mirror, b'.zero, anomaly_of_sharp h.z_eq (NeZero.ne M), anomaly_of_sharp (mirror_sharp h) (NeZero.ne M)] at G
  obtain ⟨t, m⟩ := exists_between h.enter_lt
  linear_combination G - key + (b.spec h).2 t m - (b'.spec h).2 t m

theorem hodge'_eq (h : U.IsSharp c) (A : U.Adapted k) (m : τ ∈ Ioo (U.enter c) (U.leave c)) (φ) :
    hodge' (.sym M) k φ c = φ 0 * (c.flip M τ + (τ - U.cutTime k c) * (U.ball c).density) := by
  have hτ := mem_fullTimes h m
  have hτ' := c.flip_mem M hτ
  let f (t) := φ 0 * (stepAt (-k) (c.mirror.ball (.sym M) t).density - if t ≤ c.flip M τ then 1 else 0)
  let f' (t) := φ 0 * (U.ball c).density * ((Ico (U.enter c) τ).indicator 1 t - stepAt k (U.ball c).density * (Ico (U.enter c) (U.leave c)).indicator 1 t)
  have int (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) := (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have e₁ : (c.fullTimes M).indicator (fun t => (c.ball (.sym M) t).meanMass * f (c.flip M t)) =ᵐ[volume] f' := by
    filter_upwards [HodgeSignConclusion.density_flip M c, volume.ae_ne (U.enter c)] with t d ne
    by_cases ht : t ∈ c.fullTimes M
    · have e := h.exactCut_eq A ht.1 0
      rw [exactCut_zero] at e
      simp only [f, f', indicator_of_mem ht, d ht, stepAt_inv (AtomicBall.density_pos (HodgeSignConclusion.rank_of_full ht)), e, (c.strictAntiOn_flip M).le_iff_ge ht hτ]
      obtain a | a := lt_or_ge t (U.enter c); · simp [a, a.not_ge, (a.trans m.1).not_ge]
      obtain b | b := le_or_gt (U.leave c) t; · simp [a.not_gt, b.not_gt, m.2.le.trans b]
      rw [meanMass_eq h ⟨a, b⟩]
      obtain l | l := le_or_gt τ t
      · simp [a, a.not_gt, b, l, mul_assoc, mul_left_comm]
      · simp [a, a.not_gt, b, l, l.not_ge, mul_assoc, mul_left_comm]
    have : t ∉ Ico (U.enter c) (U.leave c) := fun a => ht (mem_fullTimes h ⟨a.1.lt_of_ne' ne, a.2⟩)
    simp [f', indicator_of_notMem ht, indicator_of_notMem this, indicator_of_notMem (mt (Ico_subset_Ico_right m.2.le ·) this)]
  have e₂ : (c.mirror.fullTimes M).indicator f =ᵐ[volume] fun t => (c.mirror.times M).indicator
      (fun t => exactCut (.sym M) (-k) 0 (c.mirror.ball _ t) * (c.mirror.ball (.sym M) t).zeroMass φ) t - (Iic (c.flip M τ)).indicator (fun _ => φ 0) t := by
    filter_upwards [HodgeSignConclusion.ae_full M c.mirror] with t full
    simp only [zeroMass_sharp (isSharp_of_z (mirror_sharp h) _ _)]
    by_cases a : t ∈ c.mirror.fullTimes M
    · by_cases l : t ≤ c.flip M τ <;> simp [a, a.1, f, l] <;> ring
    by_cases b : t ∈ c.mirror.times M
    · have : t ≤ c.flip M τ := le_of_not_gt fun l => a ⟨b, _, l, HodgeSignConclusion.rank_of_full hτ'⟩
      rw [indicator_of_mem b, exactCut_of_rank (mt (full b) a)]; simp [a, this]
    · simp [a, b, show ¬t ≤ c.flip M τ from fun l => b (c.mirror.isLowerSet_times M l hτ'.1)]
  have o (c : Chain n) : MeasurableSet (c.fullTimes M) := HodgeSignConclusion.isOpen_fullTimes.measurableSet
  have i : Integrable f' := ((int _ _).sub ((int _ _).const_mul _)).const_mul _
  rw [hodge', hodge, total, exactCut_origin c.dim_ne_zero, zeroMass_sharp isSharp_zero, one_mul,
    (integral_origin (((integrable_indicator_iff (o _)).2 ((c.integrableOn_fullTimes_iff M f).2 ((integrable_indicator_iff (o c)).1 (i.congr e₁.symm)))).congr e₂)).2,
    ← integral_congr_ae e₂, integral_indicator (o _), c.integral_fullTimes, ← integral_indicator (o c), integral_congr_ae e₁, integral_const_mul,
    integral_sub (int _ _) ((int _ _).const_mul _), integral_const_mul, integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico_of_le m.1.le, Real.volume_real_Ico_of_le h.enter_lt.le, Chart.cutTime]
  ring

theorem Narrow.hodge'_eq (b : Narrow U c β) (h : U.IsSharp c) (A : U.Adapted k) (φ) :
    hodge' (.sym M) k φ c = φ 0 * (c.G (Test.mirror β) - half (exactCut (.sym M) k 0) (Test.mirror β) c) := by
  obtain ⟨t, m⟩ := exists_between h.enter_lt
  rw [Label.hodge'_eq h A m, h.half_eq A 0 (fits_mirror b.level), h.before_eq (fits_mirror b.level) (h.cutTime_mem k), (b.spec h).1]
  linear_combination φ 0 * (b.spec h).2 t m

end Grand.Label

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.InertiaFixedRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]
theorem rk_int {a : ℤ} (h : ∀ m : ℕ, ¬ p ∣ m → (m : ℤ) ∣ a) : a = 0 := by
  have := h (p * a.natAbs + 1) fun d => hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right _ _)).1 d))
  refine Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 this) ?_)
  have := Nat.le_mul_of_pos_left a.natAbs hp.out.pos
  omega
theorem rk_deg {F : Type} [Field F] {x : RatFunc F} (h : x ≠ 0) (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ h) h, i]; push_cast; ring
theorem rk_dvd {F k M : Type} [Field F] [Field k] [Field M] [Algebra k M] (e : k →* RatFunc F) {g : k} (h : e g = RatFunc.X) {y : M} {m : ℕ} (m0 : m ≠ 0) (r : y ^ m = algebraMap k M g) :
    (m : ℤ) ∣ (Module.finrank k M : ℕ) := by
  have s := congrArg (fun u => e (Algebra.norm k u)) r
  simp only [map_pow, Algebra.norm_algebraMap, h] at s
  have u := congrArg RatFunc.intDegree s
  rw [rk_deg RatFunc.X_ne_zero, rk_deg fun z => pow_ne_zero _ RatFunc.X_ne_zero (by rw [← s, z, zero_pow m0]), RatFunc.intDegree_X, mul_one] at u
  exact ⟨_, u.symm⟩
theorem rk_alg {F L : Type} [Field F] [Field L] [Algebra F L] (f : (⊤ : IntermediateField F L).FG) {x : L} (h : ∀ m : ℕ, ¬ p ∣ m → ∃ y, y ^ m = x) : IsAlgebraic F x := by
  by_contra t
  have : Algebra.EssFiniteType F L := fg_top_iff.1 f
  have : Algebra.EssFiniteType F⟮x⟯ L := .of_comp F _ _
  obtain ⟨M, -, d, a⟩ := ProPGrothendieck.NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg (fg_top F⟮x⟯ L)
  refine (Module.finrank_pos (R := F⟮x⟯) (M := M)).ne' (Nat.cast_eq_zero.1 (rk_int (p := p) fun m o => ?_))
  obtain ⟨y, q⟩ := h m o
  have m0 : 0 < m := Nat.pos_of_ne_zero fun z => o (z ▸ dvd_zero p)
  have ya : IsAlgebraic F⟮x⟯ y := .of_pow m0 (q ▸ isAlgebraic_algebraMap (AdjoinSimple.gen F x))
  exact rk_dvd (RatFunc.algEquivOfTranscendental x t).symm.toMonoidHom (RatFunc.algEquivOfTranscendental_symm_gen x t) (y := ⟨y, a y trivial ya⟩) m0.ne' (Subtype.ext q)
theorem rk_root (l5 : L5) {K : Type} [Field K] [Algebra ℚ_[p] K] (e : K →ₐ[ℚ_[p]] Qb p) {c : K} (h : ‖e c‖ ≤ 1) (m : ℕ) (o : ¬ p ∣ m) : ∃ y, y ^ m = 1 + p ^ 2 * c := by
  obtain ⟨y, a, -, b⟩ := l5 p 0 m (e (1 + p ^ 2 * c)) o (by simpa using mul_le_of_le_one_right (by positivity) h)
  have : y ∈ e.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup e.fieldRange, mem_fixedField_iff]
    exact fun g hg => b g ((mem_fixingSubgroup_iff _ _).1 hg _ ⟨_, rfl⟩)
  obtain ⟨y, rfl⟩ := this
  exact ⟨y, e.injective (by simpa using a)⟩
theorem rk_small (z : Qb p) : ∃ k : ℕ, ‖(p : Qb p) ^ k * z‖ ≤ 1 := by
  obtain ⟨k, h⟩ := exists_pow_lt_of_lt_one (show 0 < (‖z‖ + 1)⁻¹ by positivity) (norm_natCast_p_lt_one (p := p))
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  rw [lt_inv_comm₀ (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) k) (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans h.le) (by positivity)).trans mul_inv_le_one
theorem rk_norm (l2 : L2) {F : Type} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (e : F →ₐ[ℚ_[p]] Qb p) {x : F} (h : ∀ m : ℕ, ¬ p ∣ m → ∃ y, y ^ m = x) : ‖e x‖ ≤ 1 := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  have : FiniteDimensional ℚ_[p] e.fieldRange := (e.equivFieldRange).toLinearEquiv.finiteDimensional
  obtain ⟨π, -, -, u0, u1, u2⟩ := l2 p _ e.fieldRange.fixingSubgroup_isOpen
  have v : ∀ y ≠ 0, ∃ n : ℤ, ‖e y‖ = ‖π‖ ^ n := fun y y0 => u2 _ ((map_ne_zero e).2 y0) fun g hg => (mem_fixingSubgroup_iff _ _).1 hg.1 _ ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := v x x0
  have : a = 0 := rk_int (p := p) fun m o => by
    obtain ⟨y, rfl⟩ := h m o
    obtain ⟨b, hb⟩ := v y fun z => x0 (by rw [z, zero_pow fun w : m = 0 => o (w ▸ dvd_zero p)])
    rw [map_pow, norm_pow, hb, ← zpow_natCast, ← zpow_mul] at ha
    exact ⟨b, by rw [← zpow_right_injective₀ (norm_pos_iff.2 u0) u1.ne ha, mul_comm]⟩
  simp [ha, this]
theorem rk_fix (l2 : L2) (l5 : L5) {F : Type} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (θ : ℚ_[p] →+* F) (c : ℚ_[p]) : θ c = algebraMap _ F c := by
  let e : F →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let D : ℚ_[p] → Qb p := fun c => (p : Qb p) ^ 2 * (e (θ c) - algebraMap _ _ c)
  have b : ∀ c : ℤ_[p], ‖D c‖ ≤ 3 := fun c => by
    have n : ‖Algebra.ofId ℚ_[p] (Qb p) c‖ ≤ 1 := by simpa using c.norm_le_one
    have := rk_norm l2 e (x := θ (1 + p ^ 2 * c)) fun m o => by
      obtain ⟨y, q⟩ := rk_root l5 _ n m o
      exact ⟨θ y, by rw [← map_pow, q]⟩
    have w : D c = e (θ (1 + p ^ 2 * c)) - 1 - p ^ 2 * Algebra.ofId ℚ_[p] (Qb p) c := by simp [D]; ring
    have u : ‖(p : Qb p) ^ 2 * Algebra.ofId ℚ_[p] (Qb p) c‖ ≤ 1 := by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) norm_natCast_p_lt_one.le) (norm_nonneg _) n
    rw [w]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add this norm_one.le)) u).trans (by norm_num))
  have z : ∀ c : ℤ_[p], D c = 0 := fun c => by
    refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_p_lt_one (p := p))).mul_const 3) fun k => ?_)
    obtain ⟨w, q⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k c)
    have : D c = (p : Qb p) ^ k * D w := by
      rw [eq_sub_iff_add_eq] at q
      have r : (c : ℚ_[p]) = w * p ^ k + (c.appr k : ℕ) := by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) q.symm
      simp only [D, r, map_add, map_mul, map_pow, map_natCast]; ring
    rw [this, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (b w) (by positivity)
  obtain ⟨k, h⟩ := rk_small (algebraMap _ (Qb p) c)
  have := z ⟨p ^ k * c, by rw [← norm_algebraMap' (Qb p)]; simpa only [map_mul, map_pow, map_natCast] using h⟩
  simp only [D, map_mul, map_pow, map_natCast, ← mul_sub, mul_eq_zero, pow_eq_zero_iff', p0, false_and, false_or, sub_eq_zero] at this
  exact e.injective (this.trans (e.commutes c).symm)
theorem rk_of : L2 → L5 → RingHomPreservesConstants := fun l2 l5 p _ K _ _ _ => by
  refine ⟨fun F L _ _ _ θ c f => ?_, fun F _ _ _ θ c => rk_fix l2 l5 (θ.comp (algebraMap _ K)) c⟩
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero L := θ.charZero_iff θ.injective |>.1 this
  obtain ⟨k, h⟩ := rk_small (e c)
  have a := rk_alg (p := p) f (x := θ (1 + p ^ 2 * (p ^ k * c))) fun m o => by
    obtain ⟨y, q⟩ := rk_root l5 e (c := p ^ k * c) (by simpa only [map_mul, map_pow, map_natCast] using h) m o
    exact ⟨θ y, by rw [← map_pow, q]⟩
  have p0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : θ c = (θ (1 + p ^ 2 * (p ^ k * c)) - 1) * ((p ^ (k + 2) : ℕ) : L)⁻¹ := by simp; field_simp; ring
  rw [this]
  exact (a.sub isAlgebraic_one).mul (isAlgebraic_natCast _).inv
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional.LatticeChains
import Gln.GaussianModel.AllRanks.SmallDirections.ExceptionalLattices
import Gln.GaussianModel.AllRanks.SmallDirections.Chebyshev

noncomputable section

namespace Grand.FarPlace
open Filter Topology Scalar Finset Matrix NumberField IsDedekindDomain Weil Real

variable {n : ℕ} {M C X ρ : ℝ} {K : Type} [Field K] [NumberField K] {S : SmallDir n C X K} {𝔭 : HeightOneSpectrum (𝓞 K)} {b : Matrix (Fin n) (Fin n) ℤ}

structure Deep.From (s : Deep n M) (S : SmallDir n C X K) (𝔭 : HeightOneSpectrum (𝓞 K)) : Prop where
  side : s.X = X
  char : char (.inr 𝔭) = s.p
  congr {t t'} : abv (.inr 𝔭) (S.site (s.vec t')) = abv (.inr 𝔭) (S.site (s.vec t)) → s.w t' = s.w t

theorem exists_deep (h : S.Exceptional M (.inr 𝔭) b ρ) (inj : Function.Injective S.site) : 0 < primes K (X ^ n) (.inr 𝔭) ∧ ∃ s : Deep n M, s.From S 𝔭 ∧
    ∀ T (φ : Exponent n), S.scalar 0 T φ (.inr 𝔭) = log ρ * ∑ t ∈ T, φ.val (addr X t) - primes K (X ^ n) (.inr 𝔭) * ∑' t, s.term T φ t := by
  have p0 : 0 < abv (.inr 𝔭) (char (.inr 𝔭) : K) := by simp [h.prime.ne_zero]
  have z : 0 < -log (abv (.inr 𝔭) (char (.inr 𝔭) : K)) := neg_pos.2 (log_neg p0 (abv_nat_lt_one.2 dvd_rfl))
  rw [primes_apply, ite_eq_left h.char_mem.2, zeros_inr]
  have u : IsUnit (b.map ((↑) : ℤ → ℚ)) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det]; exact Ne.isUnit (Int.cast_ne_zero.2 (abs_pos.1 (h.det ▸ mod_cast h.prime.pos)))
  have i := mulVec_injective_of_isUnit u
  have cast (m : Fin n → ℤ) : b.map (↑) *ᵥ (fun i => (m i : ℚ)) = fun i => ((b *ᵥ m) i : ℚ) := by ext; simp [mulVec, dotProduct]
  have pos {t : Fin n → ℚ} (z : t ≠ 0) : 0 < abv (.inr 𝔭) (S.site (b.map (↑) *ᵥ t)) := by simpa using inj.ne (i.ne z)
  let w t := (log ρ - log (abv (.inr 𝔭) (S.site t))) / -log (abv (.inr 𝔭) (char (.inr 𝔭) : K))
  refine ⟨z, ⟨X, _, b, fun t => w (b.map (↑) *ᵥ t), one_pos.trans_le S.one_le, h.prime, h.char_mem, h.det, h.entry_le, fun t a t' a' c => ?_, fun {d} n t => ?_,
    fun m n => ?_, fun {t u} e n => ?_⟩, ⟨rfl, rfl, congrArg fun y => (log ρ - log y) / _⟩, fun T φ => ?_⟩
  · replace c := pos c
    simp only [w, mulVec_add, map_add] at c ⊢
    exact min_le_iff.2 ((le_max_iff.1 (ultra 𝔭 (S.site (b.map (↑) *ᵥ t)) (S.site (b.map (↑) *ᵥ t')))).imp (fun _ => by gcongr) fun _ => by gcongr)
  · simp only [w, mulVec_smul, map_smul, Rat.smul_def, Rat.cast_intCast, map_mul, (abv_int_le 𝔭 d).eq_of_not_lt (abv_int_lt_one.not.2 n), one_mul]
  · obtain ⟨e, m, eq⟩ := h.on m n
    simp only [w, cast, eq]
    rwa [log_mul h.pos.ne' (by positivity), log_rpow p0, sub_add_cancel_left, ← mul_neg, mul_div_cancel_right₀ _ z.ne']
  · obtain ⟨m, rfl⟩ : u ∈ Set.range b.mulVec := by_contra fun m => n (by simp [w, e, h.off u m])
    exact ⟨m, i (e.trans (cast m).symm)⟩
  suffices S.scalar 0 T φ (.inr 𝔭) = log ρ * ∑ t ∈ T, φ.val (addr X t) - -log (abv (.inr 𝔭) (char (.inr 𝔭) : K)) *
      ∑' t, (fun t => if t ∈ T then w t * φ.val (addr X t) else 0) (b.map (↑) *ᵥ t) from this
  rw [i.tsum_eq (f := fun t => if t ∈ T then w t * φ.val (addr X t) else 0) fun t _ => mulVec_surjective_iff_isUnit.2 u t, tsum_eq_sum (s := T) (by simp +contextual),
    mul_sum, mul_sum, ← sum_sub_distrib, SmallDir.scalar, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun t m => ?_
  rw [ite_eq_left m, ← mul_assoc, mul_div_cancel₀ _ z.ne']; simp [logs_apply]; ring

theorem sum_le_deg {D : Divisor K} (p : 0 ≤ D) (P : Finset (HeightOneSpectrum (𝓞 K))) : ∑ 𝔭 ∈ P, D (.inr 𝔭) / Module.finrank ℚ K ≤ deg D := by
  classical
  rw [deg_eq_sum (s := P.map .inr ∪ D.support) (by simp +contextual), sum_div]
  exact le_trans (by simp) (sum_le_sum_of_subset_of_nonneg subset_union_left fun v _ _ => div_nonneg (p v) (by simp))

theorem exists_places (n : ℕ) [NeZero n] (C : ℝ) : ∃ M > 0, ∃ B, ∀ᶠ X in atTop, ∀ {K : Type} [Field K] [NumberField K] (S : SmallDir n C X K),
    Function.Injective S.site → ∃ P : Finset (HeightOneSpectrum (𝓞 K)), X ^ n / M / 2 ≤ ∑ 𝔭 ∈ P, primes K (X ^ n) (.inr 𝔭) / Module.finrank ℚ K ∧
      ∀ 𝔭 ∈ P, 0 < primes K (X ^ n) (.inr 𝔭) ∧ ∃ (s : Deep n M) (c : ℝ), s.From S 𝔭 ∧ ‖c‖ ≤ B ∧ ∀ T (φ : Exponent n),
        S.scalar 0 T φ (.inr 𝔭) = -primes K (X ^ n) (.inr 𝔭) * (∑' t, s.term T φ t - c * ∑ t ∈ T, φ.val (addr X t)) := by
  obtain ⟨M, m, h⟩ := SmallDir.exists_exceptional n C
  refine ⟨M, by linarith, 2 * M * ((80 * 100 ^ n + 3) * C), h.mono fun X h K _ _ S inj => ?_⟩
  obtain ⟨P, wt, ex⟩ := h S inj
  obtain ⟨D, pos, dg, le⟩ := S.exists_cube (zero_mem _) le_rfl one_ne_zero
  have c := S.one_le_const
  refine ⟨{𝔭 ∈ P.toRight | D (.inr 𝔭) ≤ 2 * M * ((80 * 100 ^ n + 3) * C) * primes K (X ^ n) (.inr 𝔭)}, ?_, fun 𝔭 mem => ?_⟩
  · have bad : (∑ 𝔭 ∈ P.toRight, D (.inr 𝔭) / Module.finrank ℚ K) / (2 * M * ((80 * 100 ^ n + 3) * C)) ≤ X ^ n / M / 2 := by
      grw [sum_le_deg pos, dg]; exact le_of_eq (by simp [house]; field)
    refine le_trans (b := X ^ n / M - _) (by linarith only [bad]) ((sub_le_sub wt bad).trans ?_)
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, sum_eq_zero (s := P.toLeft) (by simp), zero_add, sum_div, ← sum_sub_distrib, sum_filter]
    refine sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨b, ρ, h⟩ := ex _ (mem_toRight.1 mem)
    have : 0 ≤ D (.inr 𝔭) := pos _
    rw [primes_apply, ite_eq_left h.char_mem.2]
    split_ifs with l
    · exact sub_le_self _ (by positivity)
    · rw [sub_nonpos, div_right_comm]; gcongr; exact (le_div_iff₀' (by positivity)).2 (le_of_not_ge l)
  rw [Finset.mem_filter, mem_toRight] at mem
  obtain ⟨b, ρ, h⟩ := ex _ mem.1
  obtain ⟨z, s, x, eq⟩ := exists_deep h inj
  refine ⟨z, s, log ρ / primes K (X ^ n) (.inr 𝔭), x, ?_, fun T φ => by rw [eq]; field⟩
  obtain ⟨i, off⟩ : ∃ i, Pi.single i 1 ∉ Set.range b.mulVec := by
    by_contra! all
    have : b.mulVecLin.range = ⊤ := (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℤ _)).2 (by simpa using all)
    exact h.prime.ne_one (mod_cast h.det.symm.trans (Int.isUnit_iff_abs_eq.1 (b.isUnit_iff_isUnit_det.1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 this)))))
  have := le (Pi.single i 1) ((mem_cube (by simp; linarith [S.one_le])).2 (by simpa [Pi.norm_single] using S.one_le)) (.inr 𝔭)
  rw [norm_div, norm_of_nonneg z.le, div_le_iff₀ z, ← h.off _ off]
  exact le_trans (by simpa [frac, logs_apply] using this) mem.2

end Grand.FarPlace

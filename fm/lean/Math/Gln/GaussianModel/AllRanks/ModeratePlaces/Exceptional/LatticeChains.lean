import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional.ExponentSums
import Gln.GaussianModel.AllRanks.Chain.LatticeFlag

noncomputable section

namespace Grand.FarPlace
open Filter Topology 𝔸 Scalar Finset Matrix

variable {n : ℕ} {M : ℝ} {I : Type}

structure Deep (n : ℕ) (M : ℝ) where
  X : ℝ
  p : ℕ
  b : Matrix (Fin n) (Fin n) ℤ
  w : (Fin n → ℚ) → ℝ
  pos : 0 < X
  prime : p.Prime
  mem : (p : ℝ) ∈ Set.Icc (X ^ n / M) (X ^ n)
  det : |b.det| = p
  entry_le (i j) : |(b i j : ℝ)| ≤ M * X
  add : ∀ t ≠ 0, ∀ t' ≠ 0, t + t' ≠ 0 → min (w t) (w t') ≤ w (t + t')
  smul {d : ℤ} : ¬(p : ℤ) ∣ d → ∀ t, w ((d : ℚ) • t) = w t
  on (m : Fin n → ℤ) : m ≠ 0 → w (m ·) ∈ Set.Icc M⁻¹ (M * ‖m‖ ^ (n + 3))
  off {t} {u : Fin n → ℤ} : b.map (↑) *ᵥ t = (fun i => (u i : ℚ)) → w t ≠ 0 → ∃ m : Fin n → ℤ, t = fun i => (m i : ℚ)

namespace Deep
variable (s : Deep n M)

def vec (t : Fin n → ℚ) : Fin n → ℚ := s.b.map (↑) *ᵥ t

def term (T : Finset (Fin n → ℚ)) (φ : Test (Fin n) ℝ) (t : Fin n → ℚ) : ℝ := if s.vec t ∈ T then s.w t * φ (addr s.X (s.vec t)) else 0

def realBasis : Matrix (Fin n) (Fin n) ℝ := s.X⁻¹ • s.b.map (↑)

theorem realBasis_mem (i j) : s.realBasis i j ∈ Set.Icc (-M) M := abs_le.1 <| by
  simpa [realBasis, abs_of_pos s.pos, inv_mul_le_iff₀' s.pos] using s.entry_le i j

theorem le_det : M⁻¹ ≤ |s.realBasis.det| := by
  have := s.pos
  grw [realBasis, det_smul, ← Int.cast_det, abs_mul, ← Int.cast_abs, s.det, Int.cast_natCast, ← s.mem.1, abs_of_pos (by positivity)]
  simp [div_eq_mul_inv, this.ne']

theorem exists_norm_le (n : ℕ) (p : 0 < M) : ∃ κ > 0, ∀ (s : Deep n M) t, ‖t‖ / κ ≤ ‖real (addr s.X (s.vec t))‖ := by
  obtain ⟨c, pos, le⟩ := ((isCompact_Icc (a := -M) (b := M)).matrix.image (f := fun A : Matrix (Fin n) (Fin n) ℝ => of.symm A.adjugate)
    continuous_id.matrix_adjugate).isBounded.exists_pos_norm_le
  refine ⟨M * ((n + 1) * c), by positivity, fun s t => (div_le_iff₀' (by positivity)).2 <| (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  have e : s.realBasis.det * t i = ∑ j, s.realBasis.adjugate i j * real (addr s.X (s.vec t)) j := by
    trans (s.realBasis.adjugate *ᵥ s.realBasis *ᵥ fun j => (t j : ℝ)) i
    · simp [adjugate_mul, smul_mulVec]
    · rw [mulVec, dotProduct]; congr! 2; simp [realBasis, vec, addr_apply, mulVec, dotProduct, div_eq_inv_mul, mul_sum, mul_assoc]
  have := norm_sum_le_of_le univ fun j _ => norm_mul_le_of_le
    ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (le _ ⟨_, s.realBasis_mem, rfl⟩))) (PiLp.norm_apply_le (real (addr s.X (s.vec t))) j)
  simp only [of_symm_apply, ← e, norm_mul, Rat.norm_cast_real, sum_const, card_fin, nsmul_eq_mul] at this
  grw [mul_assoc, ← inv_mul_le_iff₀ p, s.le_det, ← Real.norm_eq_abs, this, mul_assoc]
  gcongr; simp

end Deep

variable [NeZero n] {𝒱 : Ultrafilter I} {s : I → Deep n M}

theorem tendsto_prime (p : 0 < M) (x : Tendsto (fun i => (s i).X) 𝒱 atTop) : Tendsto (fun i => (s i).p) 𝒱 atTop :=
  tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun i => (s i).mem.1) (((tendsto_pow_atTop (NeZero.ne n)).comp x).atTop_div_const p))

theorem exists_basis (p : 0 < M) (x : Tendsto (fun i => (s i).X) 𝒱 atTop) :
    ∃ g : GL (Fin n) 𝔸, ∀ t, Tendsto (fun i => addr (s i).X ((s i).vec t)) 𝒱 (𝓝 (g.1 *ᵥ rat t)) := by
  let G i : Matrix (Fin n) (Fin n) 𝔸 := (((s i).X⁻¹, 1) : 𝔸) • (s i).b.map (↑)
  obtain ⟨g, -, t : Tendsto G 𝒱 _⟩ := ((isCompact_Icc (a := -M) (b := M)).prod isCompact_Zhat).matrix.ultrafilter_le_nhds' (𝒱.map G) <|
    Ultrafilter.mem_map.2 (univ_mem' fun i a c => ⟨(s i).realBasis_mem a c, by simp [G]⟩)
  have d := (continuous_id.matrix_det.tendsto g).comp t
  have e i : (G i).det = ((s i).realBasis.det, ((s i).b.det : 𝔸f)) := by simp only [G, Deep.realBasis, det_smul, ← Int.cast_det]; ext <;> simp
  simp only [Function.comp_def, id, e] at d
  refine ⟨GeneralLinearGroup.mk'' g (Prod.isUnit_iff.2 ⟨?_, ?_⟩), fun u => (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t).congr fun i => ?_⟩
  · exact (abs_pos.1 ((inv_pos.2 p).trans_le (ge_of_tendsto' d.fst_nhds.abs fun i => (s i).le_det))).isUnit
  · have coprime i : IsCoprime (s i).b.det ((s i).p - 1).factorial := by
      rw [← IsCoprime.abs_left_iff, (s i).det, Nat.isCoprime_iff_coprime]; exact (s i).prime.coprime_factorial_of_lt (Nat.sub_lt (s i).prime.pos one_pos)
    choose q r h using coprime
    obtain ⟨y, -, l : Tendsto (fun i => (q i : 𝔸f)) 𝒱 _⟩ := isCompact_Zhat.ultrafilter_le_nhds' (𝒱.map fun i => (q i : 𝔸f))
      (Ultrafilter.mem_map.2 (univ_mem' (by simp)))
    refine .of_mul_eq_one_right y (sub_eq_zero.1 (tendsto_nhds_unique ((l.mul d.snd_nhds).const_sub 1) (hasBasis_multiples.tendsto_right_iff.2 fun N z => ?_))).symm
    filter_upwards [(tendsto_prime p x).eventually_gt_atTop N] with i l
    obtain ⟨m, e⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero z) (Nat.le_sub_one_of_lt l)
    simpa using (algebraMap_mem_multiples (r := (1 - q i * (s i).b.det : ℤ)) (q := N)).2 ⟨r i * m, by
      have := h i
      rw [e, Nat.cast_mul] at this; norm_cast; linarith⟩
  · ext <;> simp [G, Deep.vec, addr_apply, mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum, div_eq_inv_mul, mul_sum, mul_assoc]

variable (n) in
theorem exists_chain [HasField n] (p : 0 < M) : ∃ A, ∀ {I : Type} (𝒱 : Ultrafilter I) (s : I → Deep n M), Tendsto (fun i => (s i).X) 𝒱 atTop →
    ∃ c : Chain n, (c.z = 0 ∧ c.InTube) ∧ ∀ T : I → Finset (Fin n → ℚ), (∀ φ : Test (Fin n) ℝ, ∀ᶠ i in 𝒱, Covers (s i).X (T i) φ) → ∀ φ : Exponent n,
      Tendsto (fun i => ∑' t, (s i).term (T i) φ t) 𝒱 (𝓝 (c.val φ)) ∧ |c.val φ| ≤ A * φ.gauge (3 * n + 4) := by
  obtain ⟨A, a, dom⟩ := exists_dom n
  obtain ⟨κ, k, near⟩ := Deep.exists_norm_le n p
  refine ⟨M * κ ^ (2 * n + 4) * A, fun 𝒱 s x => ?_⟩
  obtain ⟨g, tg⟩ := exists_basis p x
  have unit {d : ℤ} (z : d ≠ 0) : ∀ᶠ i in 𝒱, ∀ t, (s i).w ((d : ℚ) • t) = (s i).w t := ((tendsto_prime p x).eventually_gt_atTop d.natAbs).mono fun i l =>
    (s i).smul fun h => z (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h l)
  have (t : Fin n → ℚ) (z : t ≠ 0) : ∃ w > 0, Tendsto (fun i => (s i).w t) 𝒱 (𝓝 w) := by
    obtain ⟨d, d0, m⟩ := (divisible_ne_zero.and (eventually_subset_lattice (isCompact_singleton (x := ratToFinite t)))).exists
    obtain ⟨m, e⟩ := Height.exists_int_of_mem d0 (m _ rfl)
    have : ∀ᶠ i in 𝒱, (s i).w t ∈ Set.Icc M⁻¹ (M * ‖m‖ ^ (n + 3)) := (unit (d := d) (by simpa)).mono fun i h => by
      rw [← h, Int.cast_natCast, e]; exact (s i).on m fun h => smul_ne_zero (Nat.cast_ne_zero.2 d0) z (e.trans (by simp [h]; rfl))
    obtain ⟨w, m, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒱.map fun i => (s i).w t) this
    exact ⟨w, (inv_pos.2 p).trans_le m.1, l⟩
  choose! w pos tw using this
  obtain ⟨c, sharp, tube, val⟩ := Chain.exists_flag (NeZero.ne n) g pos
    (fun q z t z' => tendsto_nhds_unique_of_eventuallyEq (tw _ (smul_ne_zero z z')) (tw t z') <| by
      filter_upwards [unit (d := q.den) (by simp), unit (d := q.num) (by simpa)] with i a b
      rw [← a, ← b t, smul_smul]; simp)
    fun t a t' b c => le_of_tendsto_of_tendsto' ((tw t a).min (tw t' b)) (tw _ c) fun i => (s i).add t a t' b c
  refine ⟨c, ⟨sharp, tube⟩, fun T cov φ => ?_⟩
  have z := φ.val.level_ne_zero
  have semi := φ.val.seminorm_nonneg (2 * n + 4)
  obtain ⟨d, Z, -, sum, small, le⟩ := dom _ z
  replace sum := sum.mul_left (M * φ.val.level ^ (n + 3) * κ ^ (2 * n + 4) * φ.val.seminorm (2 * n + 4))
  have bound : ∀ᶠ i in 𝒱, ∀ t, ‖(s i).term (T i) φ t‖ ≤ M * φ.val.level ^ (n + 3) * κ ^ (2 * n + 4) * φ.val.seminorm (2 * n + 4) * d t := by
    filter_upwards [unit (d := φ.val.level) (by simpa)] with i unit t
    refine le (norm_nonneg _) (by positivity) fun e => ?_
    obtain ⟨m, w0, e⟩ : (s i).vec t ∈ T i ∧ (s i).w t ≠ 0 ∧ φ.val (addr (s i).X ((s i).vec t)) ≠ 0 := by simpa [Deep.term] using e
    have t0 : t ≠ 0 := fun h => e (by simp [h, Deep.vec])
    obtain ⟨u, h⟩ := Height.exists_int_of_mem z (finite_addr _ ((s i).vec t) ▸ lives dvd_rfl z _ e)
    obtain ⟨v, h⟩ := (s i).off ((mulVec_smul ..).trans h) (by rwa [← unit] at w0)
    have f : frac φ.val.level v = t := by simp [frac, ← h, z]
    have ⟨lo, hi⟩ := (s i).on v fun h => t0 (by rw [← f]; ext; simp [frac, h])
    rw [← h, ← Int.cast_natCast, unit] at lo hi
    refine ⟨t0, ratToFinite_mem_iff.2 ⟨v, f⟩, ?_⟩
    grw [Deep.term, ite_eq_left m, norm_mul, Real.norm_of_nonneg ((inv_pos.2 p).le.trans lo), hi, ← pow_mul_le φ.val (by positivity) (near (s i) t),
      show ‖v‖ = φ.val.level * ‖t‖ by rw [← f, norm_frac]; field, div_pow]
    exact le_of_eq (by field)
  have lim : Tendsto (fun i => ∑' t, (s i).term (T i) φ t) 𝒱 (𝓝 (c.val φ)) := by
    refine val φ ▸ tendsto_tsum_of_dominated_convergence sum.summable (fun t => ?_) bound
    obtain rfl | t0 := eq_or_ne t 0
    · simp [Deep.term, Deep.vec]
    refine ((tw t t0).mul ((φ.val.continuous.tendsto _).comp (tg t))).congr' ?_
    have r := ((show Continuous fun u : Fin n → 𝔸 => ‖real u‖ by fun_prop).tendsto _).comp (tg t)
    filter_upwards [cov φ, r.eventually_le_const (lt_add_one _), x.eventually_ge_atTop (‖real (g.1 *ᵥ rat t)‖ + 1)] with i cov a b
    refine (ite_eq_left_iff.2 fun m => (mul_eq_zero_of_right _ (by_contra fun e => m (cov _ ?_ e))).symm).symm
    rw [sq, ← div_le_iff₀ (s i).pos]; exact (Height.norm_le_real_addr (s i).pos _).trans (a.trans b)
  refine ⟨lim, (le_of_tendsto lim.norm (bound.mono fun _ => tsum_of_norm_bounded sum)).trans ?_⟩
  grw [small, φ.val.seminorm_mono (show 2 * n + 4 ≤ 3 * n + 4 by lia)]
  exact le_of_eq (by simp only [Exponent.gauge, Test.gauge]; ring)

end Grand.FarPlace

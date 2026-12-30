import Gln.GaussianModel.AllRanks.Theta.FirstLeg.MixturePower
import Gln.GaussianModel.AllRanks.Theta.FirstLeg.InverseTransform
import Gln.GaussianModel.AllRanks.Twisted.Defs
namespace Grand.Theta
open Maass Filter Topology MeasureTheory 𝔸 Twisted ComplexConjugate Function
open Test (cutoff transform)
variable {n N l : ℕ} [HasField n] {q : Quad (Addr n)} {σ : Test (Fin n) ℝ} {κ ν : Test (Fin n) ℂ} {t R b ε η : ℝ} {K : Set (Fin n → 𝔸)}

theorem exists_isQuad (r : 1 ≤ R) (z : N ≠ 0) (s : support κ ⊆ Scalar.box n R N) (s' : support ν ⊆ Scalar.box n R N) (d : Disjoint (tsupport κ) (tsupport ν))
    (ne : κ ≠ 0) (w : 0 < ∫ x, ‖ν x‖) (p : 0 < t) (le : ∀ u, t * (2 * ‖ν u‖ + ∫ x, ‖ν x‖) ≤ b) (l) : ∃ q, IsQuad q κ ν l t (2 * R) N b := by
  have box : Scalar.box n R N ⊆ interior (Scalar.box n (2 * R) N) := fun x m => mem_interior.2 ⟨{x | ‖real x‖ < 2 * R} ∩ finite ⁻¹' lattice (Fin n) (N : ℚ)⁻¹,
    fun _ h => ⟨le_of_lt h.1, h.2⟩, (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lattice (by simpa)).preimage (by fun_prop)), m.1.trans_lt (by linarith), m.2⟩
  have c := HasCompactSupport.of_support_subset_isCompact (compact_box R N) s
  obtain ⟨χ, pos, cs, sub, one⟩ := exists_bump c (isOpen_interior.sdiff (isClosed_tsupport ν))
    (Set.subset_sdiff.2 ⟨(closure_minimal s (compact_box R N).isClosed).trans box, d⟩)
  obtain ⟨M, M0, bound⟩ := ((c.isCompact_range κ.continuous).smul ((l : ℝ)⁻¹ * (2 * ∫ x, ‖ν x‖))).isBounded.exists_pos_norm_le
  obtain ⟨ψ, e⟩ := Theta.exists_profile (χ := fun x => M * χ x) (fun x => mul_nonneg M0.le (pos x)) (by fun_prop) cs.mul_left
  obtain ⟨β, e'⟩ := Theta.exists_profile (χ := fun x => t * ‖ν x‖) (fun x => by positivity) (by fun_prop)
    (HasCompactSupport.of_support_subset_isCompact (compact_box R N) s').norm.mul_left
  obtain ⟨x, ne⟩ := DFunLike.ne_iff.1 ne
  refine ⟨⟨ψ, β, ⟨fun g => ((l : ℝ)⁻¹ * (2 * ∫ x, ‖ν x‖)) • κ (shift.symm g), by fun_prop⟩, ⟨fun g => t • ν (shift.symm g), by fun_prop⟩, fun g => ?_,
    by simp [e', abs_of_pos p], Divisor.disjoint_def.2 fun g => ?_,
    Divisor.mass_pos.2 (DFunLike.ne_iff.2 ⟨shift x, e _ ▸ (mul_pos M0 (one_pos.trans_le (one x (subset_tsupport _ ne)))).ne'⟩),
    by simpa [Divisor.mass_eq_integral, ← integral_shift, e', integral_const_mul, p]⟩, p, fun _ => rfl, fun _ => rfl, fun _ => e' _,
    ⟨M • χ, fun x => (e (shift x)).symm, fun x m => interior_subset (sub (subset_tsupport _ (right_ne_zero_of_mul m))).1⟩, s.trans (box.trans interior_subset),
    s'.trans (box.trans interior_subset), le⟩
  · by_cases m : κ (shift.symm g) = 0; simp [m]
    exact e g ▸ (bound _ (Set.smul_mem_smul_set ⟨_, rfl⟩)).trans (le_mul_of_one_le_right M0.le (one _ (subset_tsupport _ m)))
  · by_contra! m
    simp [e, e'] at m
    exact (sub (subset_tsupport _ m.1.2)).2 (subset_tsupport _ m.2.2)

theorem exists_profiles (c : HasCompactSupport σ) (z : ∫ x, σ x = 0) : ∃ ψ ψ' : Profile (Addr n), ⇑ψ - ⇑ψ' = (fun g => σ (shift.symm g)) ∧ ψ.mass = ψ'.mass := by
  obtain ⟨χ, pos, cs, -⟩ := exists_majorant c isOpen_univ (by simp)
  obtain ⟨ψ, a⟩ := Theta.exists_profile (χ := σ + χ) (fun x => (pos x).2) (by fun_prop) (c.add cs)
  obtain ⟨ψ', a'⟩ := Theta.exists_profile (fun x => (pos x).1) χ.continuous cs
  exact ⟨ψ, ψ', by ext; simp [a, a'], by simp [Divisor.mass_eq_integral, ← integral_shift, a, a', integral_add σ.integrable χ.integrable, z]⟩

theorem exists_fits (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (z : N ≠ 0) (level : (fieldInvFourier σ).level ∣ N) : ∃ C > 0, ∀ {q κ ν l t R b 𝒦 ε η},
    IsQuad q κ ν l t R N b → IsPair 𝒦 (fieldInvFourier σ) κ ν ε → κ.level ∣ N → 0 < l → l * b ≤ η → C * ε ≤ η → 2 * (∫ x, ‖ν x‖) * (C * ‖embed κ‖) / √l ≤ η →
      q.Fits l (fun g => σ (shift.symm g)) η := by
  obtain ⟨C, C0, int⟩ := exists_integral_le n N
  refine ⟨C, C0, fun {q κ ν l t R b 𝒦 ε η} h pair lκ l0 h₁ h₂ h₃ => ?_⟩
  have t0 := h.pos; have w0 := pair.pos
  have lives := Scalar.lives ((Test.level_transform_dvd κ).trans lκ) z
  refine ⟨⟨((l : ℝ)⁻¹ * (2 * ∫ x, ‖ν x‖)) • κ, fun u => (h.κ_eq u).symm⟩, exists_profiles c mass, l0,
    shift.surjective.forall.2 fun u => le_trans (by gcongr; linarith [h.β_le u, q.β.nonneg (shift u)]) h₁, le_trans ?_ h₃, le_trans ?_ h₂⟩ <;> rw [← integral_shift, ← integral_tw]
  · simp only [hat_of_test h.κ_eq, tw_tw, norm_smul, integral_const_mul]
    grw [int _ _ (fun x m => lives x (by simpa using m)) (by simp) fun x => (le_embed κ x).2, Real.norm_of_nonneg (by positivity), div_eq_mul_inv _ √l,
      ← Real.sqrt_div_self]
    exact le_of_eq (by ring)
  have e (x) : l * (Twisted.hat q.κ (shift (tw x)) * conj (Twisted.hat q.ν (shift (tw x)))).re / (2 * q.β.mass) - σ (tw x) =
      (transform κ x * conj (transform ν x) - transform (fieldInvFourier σ) x).re := by
    simp [hat_of_test h.κ_eq, hat_of_test h.ν_eq, h.mass]; field_simp
  simp only [Homeomorph.symm_apply_apply, tw_tw, e]
  refine int _ _ (fun x m => by_contra fun k => m ?_) (by simp) fun x => (Complex.abs_re_le_norm _).trans ?_
  · rw [not_not.1 (mt (lives x) k), not_not.1 (mt (Scalar.lives ((Test.level_transform_dvd _).trans level) z x) k)]; simp
  have := (BoundedContinuousFunction.norm_coe_le_norm _ x).trans ((norm_snd_le _).trans pair.mean)
  rwa [Prod.snd_sub, BoundedContinuousFunction.sub_apply, translateCorrelation_snd, embed_snd, ← sub_div, norm_div, Complex.norm_of_nonneg (Scalar.weight_pos x).le,
    div_le_iff₀ (Scalar.weight_pos x)] at this

theorem Splits.exists_quads (h : Splits (tw ⁻¹' K) (fieldInvFourier σ)) (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (ne : σ ≠ 0) : ∃ N ≠ 0, (fieldInvFourier σ).level ∣ N ∧
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∃ 𝒦, IsCompact 𝒦 ∧ ∀ᶠ l in atTop, ∀ δ > 0, ∀ s > 0, ∃ q κ ν t b, ∃ R ≥ 1, κ.level ∣ N ∧ IsPair 𝒦 (fieldInvFourier σ) κ ν ε ∧
      IsQuad q κ ν l t R N b ∧ q.Fits l (fun g => σ (shift.symm g)) η ∧ (R * N) ^ (n + 1) * b = s ∧
      ∀ ξ ∈ K, ‖Twisted.hat q.κ (shift ξ)‖ ≤ δ * q.β.mass ∧ ‖Twisted.hat q.ν (shift ξ)‖ ≤ δ * q.β.mass := by
  obtain ⟨N, z, level, h⟩ := h
  obtain ⟨C, C0, fits⟩ := exists_fits c mass z level
  have big : 0 < ‖embed (fieldInvFourier σ)‖ := not_le.1 fun l => ne (Test.ext fun x => by simpa using (norm_embed_le_iff.1 l (tw x)).2)
  refine ⟨N, z, level, fun η η0 => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT big, Ioc_mem_nhdsGT (div_pos η0 C0)] with ε ⟨ε0, lt⟩ ⟨_, small⟩
  obtain ⟨κ, ν, lκ, lν, dis, zero, near⟩ := h ε ε0
  obtain ⟨𝒦, compact, pairs⟩ := eventually_isPair (fun e => lt.not_gt (by simpa [e, corr] using near)) near
  refine ⟨𝒦, compact, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (2 * (∫ x, ‖ν x‖) * (C * (‖embed κ‖ + 1)))).eventually_le_const η0] with l l0 noise δ δ0 s s0
  have lim (φ : Test (Fin n) ℂ) : Tendsto (fun R => ‖embed (φ - cutoff R φ)‖) atTop (𝓝 0) := by simpa using tendsto_embed_cutoff φ 0
  have low {φ : Test (Fin n) ℂ} {ξ} (e : transform φ ξ = 0) (R) : ‖transform (cutoff R φ) ξ‖ ≤ ‖embed (φ - cutoff R φ)‖ := by
    simpa [e] using (le_embed (φ - cutoff R φ) ξ).2.trans (mul_le_of_le_one_right (norm_nonneg _) (Scalar.weight_le_one ξ))
  obtain ⟨w, w0, pairs⟩ := pairs
  obtain ⟨R', ⟨wide, pairs⟩, r', regular⟩ := (pairs.and ((eventually_gt_atTop 0).and ((lim ν).eventually_le_const (mul_pos δ0 w0)))).exists
  have W0 := w0.trans_le wide; have := ν.seminorm_nonneg 0
  let M := 2 * ν.seminorm 0 + ∫ x, ‖cutoff R' ν x‖
  obtain ⟨R, pair, r, rr, one, order, regular'⟩ := (pairs.and <| (eventually_ge_atTop 1).and <| (eventually_ge_atTop R').and <|
    ((lim κ).eventually_le_const one_pos).and <| (((tendsto_pow_atTop (Nat.add_one_ne_zero n)).const_div_atTop (s / (2 * N) ^ (n + 1))).eventually_le_const
      (u := η / l) (by positivity)).and <| (tendsto_embed_cutoff κ (n + 1)).eventually_le_const (u := δ * l * (s / (2 * N) ^ (n + 1)) / M / 2) (by positivity)).exists
  have supp (R) (φ : Test (Fin n) ℂ) : tsupport (cutoff R φ) ⊆ tsupport φ := closure_mono fun x m e => m (by simp [Test.cutoff_apply, e])
  obtain ⟨q, quad⟩ := exists_isQuad (t := s / (2 * N) ^ (n + 1) / R ^ (n + 1) / M) (b := s / (2 * N) ^ (n + 1) / R ^ (n + 1)) r z (support_cutoff lκ z (by positivity))
    (fun x m => (support_cutoff lν z r' m).imp_left (·.trans rr)) (dis.mono (supp ..) (supp ..)) (fun e => lt.not_ge (by simpa [e, corr] using pair.mean)) W0
    (by positivity) (fun u => by grw [Test.norm_cutoff_le R' ν u, ν.norm_le_seminorm 0 u]; exact (div_mul_cancel₀ _ (by positivity)).le) l
  replace lκ := (Test.level_cutoff_dvd R κ).trans lκ
  refine ⟨q, _, _, _, _, 2 * R, by linarith, lκ, pair, quad, fits quad pair lκ l0 ((le_div_iff₀' (by positivity)).1 order) ((le_div_iff₀' C0).1 small)
    (le_trans ?_ noise), by simp only [mul_pow]; field_simp, fun ξ m => ?_⟩
  · grw [integral_mono (cutoff R' ν).integrable.norm ν.integrable.norm (Test.norm_cutoff_le R' ν), norm_le_insert (embed κ) (embed (cutoff R κ)), ← map_sub, one]
    exact le_rfl
  rw [hat_of_test quad.κ_eq, hat_of_test quad.ν_eq, quad.mass, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity)]
  constructor
  · grw [low (zero (tw ξ) (by simpa using m)).1, (le_div_iff₀' (by positivity)).2 regular']; exact le_of_eq (by field_simp)
  · grw [low (zero (tw ξ) (by simpa using m)).2, regular, wide, mul_left_comm]

end Grand.Theta

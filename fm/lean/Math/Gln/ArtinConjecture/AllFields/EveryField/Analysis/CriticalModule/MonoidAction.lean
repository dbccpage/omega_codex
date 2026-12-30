import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.UniformLimits
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.CritCl
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {D : AffinoidPoint K N → Prop} {φ : AffinoidPoint K N → ℂ_[p]} {x : GL (Fin N) K}

variable (K) in
theorem small_le : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ c ∈ small K, ∀ σ, ‖c σ‖ ≤ r := by
  obtain ⟨ϖ, f, u⟩ := exists_isUnif K
  refine ⟨‖(ϖ : K)‖, norm_nonneg _, (u.lt _).2 le_rfl, fun c h σ => ?_⟩
  induction h using Submodule.span_induction with
  | mem c h => obtain ⟨z, h, rfl⟩ := h; exact (norm_embedding₂ σ z).trans_le ((u.lt z).1 h)
  | zero => simp
  | add _ _ _ _ h k => exact add_le h k
  | smul a c _ h => exact (norm_mul_le_of_le (a₁ := a.1) a.2 h).trans_eq (one_mul _)

theorem mul_small {z : K} (h : ‖z‖ ≤ 1) {c} (m : c ∈ small K) : (fun σ => embIn ℂ_[p] σ z * c σ) ∈ small K := by
  have : small K ≤ (small K).comap (LinearMap.mulLeft (C.Rec.padicComplexIntegers₄ p) fun σ : Emb p K => embIn ℂ_[p] σ z) := Submodule.span_le.2 <| by
    rintro _ ⟨y, l, rfl⟩
    exact Submodule.subset_span ⟨z * y, (norm_mul_le_of_le h le_rfl).trans_lt (by rwa [one_mul]), funext fun σ => (map_mul (embIn ℂ_[p] σ) z y).symm⟩
  exact this m

def lin (x : GL (Fin N) K) (σ : Emb p K) (i : Fin N) (ω : AffinoidPoint K N) : ℂ_[p] := ∑ j, embIn ℂ_[p] σ (x i j / x 0 0) * cc σ j ω

theorem lin_mem {σ} (h : σ ∈ S) (i) : lin x σ i ∈ multiplierSubring s 𝒱 S D :=
  multiplierSubring_congr ((multiplierSubring s 𝒱 S D).sum_mem (t := .univ) fun j _ => mul_mem (const_mem (emb_mem σ (x i j / x 0 0))) (cc_mem h j)) (by simp [lin])

theorem x_ne (hx : x ∈ mon K N) : x 0 0 ≠ 0 := fun h => x.ne_zero <| Matrix.ext fun i j =>
  norm_le_zero_iff.1 (((mem_mon.1 hx).2.1 i j).trans_eq (norm_eq_zero.2 h))

theorem mul_col (hx : x ∈ mon K N) (ω : AffinoidPoint K N) (σ i) : (ω.mul x).y σ i 0 = lin x σ i ω * embIn ℂ_[p] σ (x 0 0) * ω.y σ 0 0 := by
  have a := (map_ne_zero (embIn ℂ_[p] σ)).2 (x_ne hx)
  have b := (y_spec ω σ).1
  simp only [ω.mul_y hx, Pi.mul_apply, Matrix.mul_apply, lin, Finset.sum_mul, mats, Matrix.map_apply, cc, map_div₀]
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem cc_mul (hx : x ∈ mon K N) (ω : AffinoidPoint K N) (σ i) : cc σ i (ω.mul x) = lin x σ i ω / lin x σ 0 ω := by
  rw [cc, mul_col hx, mul_col hx, mul_div_mul_right _ _ (y_spec ω σ).1, mul_div_mul_right _ _ ((map_ne_zero _).2 (x_ne hx))]

theorem lin_eq (hx : x ∈ mon K N) (ω : AffinoidPoint K N) : ∃ a ∈ small K, ∃ b ∈ small K, ∀ σ, lin x σ 0 ω = (1 + a σ) / (1 + b σ) := by
  obtain ⟨z, -, -, h⟩ := ω.mem
  have l (j) : ‖x 0 j / x 0 0‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ ((mem_mon.1 hx).2.1 _ _) (norm_nonneg _)
  refine ⟨_, (small K).sum_mem (t := .univ) fun j _ => mul_small (l j) (h j), _, h 0, fun σ => ?_⟩
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    div_self (x_ne hx), map_one, add_sub_cancel, Finset.sum_div, lin, cc, mul_div_assoc,
    div_div_div_cancel_right₀ ((map_ne_zero (embIn ℂ_[p] σ)).2 z.ne_zero)]

theorem gen_mul (hx : x ∈ mon K N) (u) (ω : AffinoidPoint K N) : gen s 𝒱 u 0 (ω.mul x).w (ω.mul x).y =
    pw ω.w (∏ σ ∈ cmType K !s, (ω.mul x).y σ 0 0) * ∏ σ, 𝒱.ρ (mats x.val σ) (u σ) ⬝ᵥ (𝒱.ρ (ω.y σ)).mulVec (𝒱.vec ·) := by
  simp only [gen, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, AffinoidPoint.mul_w, ω.mul_y hx, Pi.mul_apply, map_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem binom_le (hp : 2 < p) {w u : ℂ_[p]} (hw : ‖w‖ ≤ 1) (h : ‖u‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖(descPochhammer ℂ_[p] k).eval w / k.factorial * u ^ k‖ ≤ √(p : ℝ)⁻¹ ^ k := by
  have a : ‖(descPochhammer ℂ_[p] k).eval w‖ ≤ 1 := by
    rw [descPochhammer_eval_eq_prod_range]
    exact (C.Rec.padicComplexIntegers₄ p).prod_mem fun j _ => (C.Rec.padicComplexIntegers₄ p).sub_mem hw (natCast_mem _ j)
  have e : √(p : ℝ)⁻¹ ^ 2 = (p : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have pos : 0 < √(p : ℝ)⁻¹ := by positivity
  have v : 2 * padicValNat p k.factorial ≤ k :=
    (Nat.mul_le_mul_right _ (by omega)).trans ((sub_one_mul_padicValNat_factorial (p := p) k).trans_le (Nat.sub_le _ _))
  have b : √(p : ℝ)⁻¹ ^ k ≤ ‖(k.factorial : ℂ_[p])‖ := by
    refine (pow_le_pow_of_le_one pos.le (Real.sqrt_le_one.2 p1.le) v).trans_eq ?_
    rw [pow_mul, e, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast k.factorial_ne_zero)]
    simp
  generalize √(p : ℝ)⁻¹ = r at *
  rw [← e] at h
  rw [norm_mul, norm_div, norm_pow]
  calc _ ≤ 1 / r ^ k * (r ^ 2) ^ k := by gcongr
    _ = _ := by field_simp; ring

variable [HasQuad K]

theorem prod_lin (hx : x ∈ mon K N) (ω : AffinoidPoint K N) (s) : ‖∏ σ ∈ cmType K s, lin x σ 0 ω - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨a, ha, b, hb, e⟩ := lin_eq hx ω
  simp only [e, Finset.prod_div_distrib]
  exact div_near p1 (norm_prod_small ha s) (norm_prod_small hb s)

variable (hp : 2 < p) (hx : x ∈ mon K N)
include hp hx

theorem inv_lin_mem {σ} (h : σ ∈ S) : (lin x σ 0)⁻¹ ∈ multiplierSubring s 𝒱 S D := by
  obtain ⟨r, r0, r1, l⟩ := small_le K
  have b (ω) : ‖1 - lin x σ 0 ω‖ ≤ r := by
    obtain ⟨a, ha, b, hb, e⟩ := lin_eq hx ω
    rw [norm_sub_rev, e]
    exact div_near r1 (by simpa using l a ha σ) (by simpa using l b hb σ)
  refine series_mem hp (t := fun k => (1 - lin x σ 0) ^ k) (fun k => pow_mem (sub_mem (one_mem _) (lin_mem h 0)) k) r0 r1 (fun k ω => ?_) fun ω => ?_
  · simpa using pow_le_pow_left₀ (norm_nonneg _) (b ω) k
  · simpa using hasSum_geometric_of_norm_lt_one ((b ω).trans_lt r1)

theorem pw_prod_lin_mem_multiplierSubring (t) : (fun ω => pw ω.w (∏ σ ∈ cmType K t, lin x σ 0 ω)) ∈ multiplierSubring s 𝒱 (cmType K t) D := by
  refine series_mem hp (fun k => ?_) (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact p1 (p := p)))
    (fun k ω => binom_le hp ω.le (prod_lin hx ω t) k) fun ω => by simpa using hasSum_binomial_weightPow hp ω.le (prod_lin hx ω t)
  refine multiplierSubring_congr (φ := (∏ j ∈ Finset.range k, (AffinoidPoint.w - (j : AffinoidPoint K N → ℂ_[p]))) * (fun _ => (k.factorial : ℂ_[p])⁻¹) * (∏ σ ∈ cmType K t, lin x σ 0 - 1) ^ k) ?_
    (by simp [descPochhammer_eval_eq_prod_range, div_eq_mul_inv])
  exact mul_mem (mul_mem (prod_mem fun j _ => sub_mem w_mem (natCast_mem _ j)) (const_mem (inv_mem (natCast_mem _ _))))
    (pow_mem (sub_mem (prod_mem fun σ h => lin_mem h 0) (one_mem _)) k)

theorem weightPow_prod_mul_apply_zero_zero (ω : AffinoidPoint K N) (t) : pw ω.w (∏ σ ∈ cmType K t, (ω.mul x).y σ 0 0) =
    pw ω.w (∏ σ ∈ cmType K t, lin x σ 0 ω) * pw ω.w (∏ σ ∈ cmType K t, embIn ℂ_[p] σ (x 0 0)) * pw ω.w (∏ σ ∈ cmType K t, ω.y σ 0 0) := by
  have a := isPw_div_of_isPw ((ω.mul x).isPw_prod_entry_zero_zero t) (ω.isPw_prod_entry_zero_zero t)
  simp only [← Finset.prod_div_distrib, mul_col hx, mul_div_cancel_right₀ _ (y_spec ω _).1] at a
  have b : IsInPowerDomain (∏ σ ∈ cmType K t, embIn ℂ_[p] σ (x 0 0)) := isPw_prod_embIn (.mk0 _ (x_ne hx)) t
  have c := isPw_div_of_isPw a b
  have n (σ : Emb p K) := (map_ne_zero (embIn ℂ_[p] σ)).2 (x_ne hx)
  simp only [← Finset.prod_div_distrib, mul_div_cancel_right₀ _ (n _)] at c
  simp only [mul_col hx]
  rw [Finset.prod_mul_distrib, weightPow_mul hp ω.le a (ω.isPw_prod_entry_zero_zero t), Finset.prod_mul_distrib, weightPow_mul hp ω.le c b]

theorem IsUniformLimitOn.act (a : IsUniformLimitOn s 𝒱 S D φ) (hD : ∀ ω, D ω → D (ω.mul x)) (h : (fun ω => pw ω.w (∏ σ ∈ cmType K !s, lin x σ 0 ω)) ∈ multiplierSubring s 𝒱 S D) :
    IsUniformLimitOn s 𝒱 S D fun ω => φ (ω.mul x) := .lim fun ε pos => by
  obtain ⟨g, m, l⟩ := a ε pos
  refine ⟨fun ω => g (ω.mul x), ?_, fun ω d => l _ (hD ω d)⟩
  refine ind (P := fun g => IsUniformLimitOn s 𝒱 S D fun ω => g (ω.mul x)) m (fun k u m hm => ?_) .zero (fun _ _ => IsUniformLimitOn.add)
    fun Q _ h => (h.smul Q).congr (by simp)
  have A : (fun ω : AffinoidPoint K N => pw ω.w (∏ σ ∈ cmType K !s, embIn ℂ_[p] σ (x 0 0))) ∈ multiplierSubring s 𝒱 S D := fun φ a => .lim fun ε pos => by
    obtain ⟨B, b⟩ := a.bdd hp
    obtain ⟨n, hn⟩ := (((tend (p := p)).mul_const B).eventually_le_const (u := ε) (by simpa using pos)).exists
    obtain ⟨Q, q⟩ := exists_near_pw_prod_embIn (s := s) hp (.mk0 _ (x_ne hx)) n
    refine ⟨_, a.smul Q, fun ω d => ?_⟩
    rw [← sub_mul]; exact (norm_mul_le_of_le (q _ ω.le) (b ω d)).trans hn
  have B : ∏ σ, ∏ i, (lin x σ i * (lin x σ 0)⁻¹) ^ m σ i ∈ multiplierSubring s 𝒱 S D := prod_mem fun σ _ => prod_mem fun i _ => by
    by_cases h : σ ∈ S
    · exact pow_mem (mul_mem (lin_mem h i) (inv_lin_mem hp hx h)) _
    · simp [hm σ h]
  refine (const_mem (inv_mem (pow_mem (natCast_mem (NormalClosureCoefficientField K) p) k)) _ <| h _ <| A _ <| B _ <|
    cl_row (fun σ => 𝒱.ρ (mats x.val σ) (u σ)) fun σ => ρ_mem (NormalClosureCoefficientField K).toSubring (fun i j => emb_mem σ (x i j)) _).congr fun ω _ => ?_
  beta_reduce
  rw [gen_eq u m, gen_mul hx, weightPow_prod_mul_apply_zero_zero hp hx]
  simp only [cc_mul hx, Finset.prod_apply, Pi.pow_apply, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  ring

end ArtinAllFields.EF.An.CritCl

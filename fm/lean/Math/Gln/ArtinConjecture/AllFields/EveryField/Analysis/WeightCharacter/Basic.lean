import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.RestrictedSeries
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc IsLocalRing
variable {p N e : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {w w' u u' : ℂ_[p]} {x x' : GL (Fin N) K} {s : Bool}

instance : IsDiscreteValuationRing (NormalClosureIntegers K) := WeightCharacter.isDiscreteValuationRing_integers₇
instance : CompactSpace (NormalClosureIntegers K) := WeightCharacter.compact
instance : IsAdicComplete (maximalIdeal (NormalClosureIntegers K)) (NormalClosureIntegers K) := by
  obtain ⟨a, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  rw [h.maximalIdeal_eq]; exact WeightCharacter.complete (not_le.1 (WeightCharacter.isUnit_iff.not.1 h.1))
instance : PComplete p (NormalClosureIntegers K) := ⟨WeightCharacter.complete ((Pow.norm_p p (PadicAlgCl p)).trans_lt (Pow.inv_p_lt p))⟩
theorem NormalClosureIntegers.dvd_iff {a b : NormalClosureIntegers K} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := WeightCharacter.dvd_iff
theorem coe_integralEmbedding (σ : Emb p K) {z : K} (h : ‖z‖ ≤ 1) : (integralEmbedding σ z).1 = σ z := by rw [integralEmbedding, dif_pos (WeightCharacter.emb_mem σ h)]
theorem isAct_rho (𝒱 : Weight N) : IsAct (intg K N) fun x r => Matrix.vecMul r (rho 𝒱 x) := by
  have key {x} (h : x ∈ intg K N) (σ : Emb p K) : (NormalClosureIntegers K).subtype.mapMatrix (x.val.map (integralEmbedding σ)) = σ.toRingHom.mapMatrix x.val :=
    Matrix.ext fun i j => coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 h i j)
  have inj : Function.Injective ((NormalClosureIntegers K).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
  refine ⟨iwahori_le_monoid.trans mon_le, fun _ _ _ => Matrix.add_vecMul .., fun m => ?_, fun x hx y hy m => ?_⟩
  · have (σ : Emb p K) : (1 : GL (Fin N) K).val.map (integralEmbedding σ) = 1 := inj (by rw [key (one_mem _), Units.val_one, map_one, map_one])
    simp only [rho, this, map_one, ← Pi.one_def, Matrix.vecMul_one]
  · have (σ : Emb p K) : (x * y).val.map (integralEmbedding σ) = x.val.map (integralEmbedding σ) * y.val.map (integralEmbedding σ) :=
      inj (by rw [key (mul_mem hx hy), Units.val_mul, map_mul, map_mul, key hx, key hy])
    rw [Matrix.vecMul_vecMul, rho, rho, rho, ← map_mul]
    simp only [this, 𝒱.ρ.map_mul]; rfl

theorem norm_small {c} (h : c ∈ small K) (σ) : ‖c σ‖ < 1 := by
  induction h using Submodule.span_induction with
  | mem c h => obtain ⟨z, h, rfl⟩ := h; rwa [WeightCharacter.norm_embIn]
  | zero => simp
  | add _ _ _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  | smul t c _ a => exact (WeightCharacter.mul_le (y := c σ) t.2 le_rfl).trans_lt a
variable (K) in
theorem exists_small : ∃ k : ℕ, ∀ c : Emb p K → ℂ_[p], (∀ σ, ‖c σ‖ ≤ (p : ℝ)⁻¹ ^ k) → c ∈ small K := by
  obtain ⟨k, -, h⟩ := (Metric.nhds_basis_closedBall_pow (Pow.inv_p_pos p) (Pow.inv_p_lt p)).eventually_iff.1 (WeightCharacter.small_nhds K)
  exact ⟨k, fun c le => h (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 le))⟩
theorem norm_prod_small [HasQuad K] {c} (h : c ∈ small K) (s) : ‖∏ σ ∈ cmType K s, (1 + c σ) - 1‖ ≤ (p : ℝ)⁻¹ := WeightCharacter.norm_prod_small h s

@[simp] theorem AffinoidPoint.mul_w (ω : AffinoidPoint K N) (x) : (ω.mul x).w = ω.w := by
  rw [AffinoidPoint.mul]; split_ifs with h; exacts [h.choose_spec.1, rfl]
theorem WeightCharacter.mon_aux {F : Type} [NormedField F] (x : GL (Fin N) F) (h : ‖x 0 0‖ ≤ 1 ∧ (∀ i j, ‖x i j‖ ≤ ‖x 0 0‖) ∧ ∀ i ≠ 0, ‖x i 0‖ < ‖x 0 0‖) :
    ∃ t : Fˣ, ‖t.1‖ ≤ 1 ∧ (∀ i j, ‖x i j‖ ≤ ‖t.1‖) ∧ (∀ i j, ‖x i j / t.1‖ ≤ 1) ∧ ∀ i, ‖x i 0 / t.1 - if i = 0 then 1 else 0‖ < 1 := by
  obtain ⟨a, b, c⟩ := h
  have ne : x 0 0 ≠ 0 := fun e => x.ne_zero (Matrix.ext fun i j => norm_le_zero_iff.1 ((b i j).trans_eq (norm_eq_zero.2 e)))
  have pos := norm_pos_iff.2 ne
  refine ⟨.mk0 _ ne, a, b, by simpa [div_le_one pos], fun i => ?_⟩
  split_ifs with h
  · simp [h, ne]
  · simpa [div_lt_one pos] using c i h
theorem WeightCharacter.col_aux {F C ι : Type} [Field F] [Field C] (f : ι → F →+* C) (x : Matrix (Fin N) (Fin N) F) (y : ι → Matrix (Fin N) (Fin N) C) (t z : Fˣ) (i) :
    (fun σ => (x.map (f σ) * y σ) i 0 / f σ (t * z).1 - if i = 0 then 1 else 0) =
      (∑ j, (fun σ => f σ (x i j / t.1)) * fun σ => y σ j 0 / f σ z - if j = 0 then 1 else 0) + fun σ => f σ (x i 0 / t.1 - if i = 0 then 1 else 0) := by
  ext σ
  simp [Matrix.mul_apply, mul_sub, Finset.sum_div, div_mul_div_comm]
theorem AffinoidPoint.mul_y (ω : AffinoidPoint K N) (hx : x ∈ mon K N) : (ω.mul x).y = mats x.val * ω.y := by
  suffices h : ∃ ω' : AffinoidPoint K N, ω'.w = ω.w ∧ ω'.y = mats x.val * ω.y by rw [AffinoidPoint.mul, dif_pos h]; exact h.choose_spec.2
  obtain ⟨t, t1, a, b, c⟩ := WeightCharacter.mon_aux x (mem_mon.1 hx)
  obtain ⟨z, z1, le, m⟩ := ω.mem
  have E : ‖(t * z).1‖ = ‖t.1‖ * ‖z.1‖ := by rw [Units.val_mul, norm_mul]
  refine ⟨⟨ω.w, mats x.val * ω.y, ω.le, t * z, E.trans_le (mul_le_one₀ t1 (norm_nonneg _) z1), fun σ i j => ?_, fun i => ?_⟩, rfl, rfl⟩
  · rw [E, Pi.mul_apply, Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => norm_mul_le_of_le ((WeightCharacter.norm_embIn σ _).trans_le (a i k)) (le σ k j)
  have := (small K).add_mem ((small K).sum_mem fun j (_ : j ∈ Finset.univ) => WeightCharacter.small_mul (b i j) (m j)) (WeightCharacter.small_emb (c i))
  exact (congrArg (· ∈ small K) (WeightCharacter.col_aux (embIn ℂ_[p]) x.val ω.y t z i)).mpr this
theorem AffinoidPoint.mul_mul (ω : AffinoidPoint K N) (hx : x ∈ mon K N) (hx' : x' ∈ mon K N) : (ω.mul x').mul x = ω.mul (x * x') := by
  refine AffinoidPoint.ext (by simp) ?_
  rw [mul_y _ hx, mul_y _ hx', mul_y _ (mul_mem hx hx'), ← mul_assoc]
  exact congrArg (· * _) (funext fun σ => Matrix.map_mul.symm)

def IsInPowerDomain (u : ℂ_[p]) : Prop := ∃ k : ℤ, ‖(u * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹

theorem isPw_prod_embIn [HasQuad K] (z : Kˣ) (s) : IsInPowerDomain (∏ σ ∈ cmType K s, embIn ℂ_[p] σ z) :=
  (WeightCharacter.exists_unit (WeightCharacter.prod_mem z.1 s) (Finset.prod_ne_zero_iff.2 fun σ _ => (map_ne_zero σ).2 z.ne_zero)).imp fun k h => by
    rwa [← WeightCharacter.norm_up, map_sub, map_pow, map_mul, map_zpow₀, map_natCast, map_one, map_prod] at h
theorem WeightCharacter.isPw_mul_of_isPw (h : IsInPowerDomain u) (h' : IsInPowerDomain u') : IsInPowerDomain (u * u') := by
  obtain ⟨⟨k, h⟩, k', h'⟩ := And.intro h h'
  exact ⟨k + k', by rw [zpow_add₀ p_ne, mul_mul_mul_comm, mul_pow]; exact Pow.mul_sub_one_le (Pow.inv_p_lt p).le h h'⟩
theorem WeightCharacter.isPw_of_norm_sub_one_le (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : IsInPowerDomain u := ⟨0, by simpa using Pow.pow_sub_one_le (Pow.inv_p_lt p).le h _⟩
theorem WeightCharacter.weightPow_eq_exp_mul_padicLog (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : pw w u = NormedSpace.exp (w * P.padicLogarithm u) := by simp [pw, (hasLog h).norm_eq]
theorem AffinoidPoint.isPw_prod_entry_zero_zero [HasQuad K] (ω : AffinoidPoint K N) (s) : IsInPowerDomain (∏ σ ∈ cmType K s, ω.y σ 0 0) := by
  obtain ⟨z, -, -, m⟩ := ω.mem
  have := WeightCharacter.isPw_mul_of_isPw (WeightCharacter.isPw_of_norm_sub_one_le (norm_prod_small (m 0) s)) (isPw_prod_embIn z s)
  rw [← Finset.prod_mul_distrib] at this
  simpa using this

variable {R R' : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] [CommRing R'] [Algebra (NormalClosureIntegers K)[X] R'] [PComplete p R'] {φ ψ : ℂ_[p] → ℂ_[p]}

theorem pow_dvd_evalAtWeight_sub (h : ∀ e, ∃ Q, Near K e φ Q) {Q} (k : Near K e φ Q) : (p : R) ^ e ∣ atW K R φ - algebraMap _ R Q := WeightCharacter.pow_dvd_evalAtWeight_sub_of_near h k
theorem evalAtWeight_mul (h : ∀ e, ∃ Q, Near K e φ Q) (k : ∀ e, ∃ Q, Near K e ψ Q) : atW K R (φ * ψ) = atW K R φ * atW K R ψ := WeightCharacter.evalAtWeight_eq_of_forall_dvd fun e =>
  (h e).elim fun _ a => (k e).elim fun _ b => ⟨_, WeightCharacter.near_mul a b, by rw [map_mul]; exact dvd_mul_sub_mul (pow_dvd_evalAtWeight_sub h a) (pow_dvd_evalAtWeight_sub k b)⟩
theorem map_evalAtWeight (f : R →ₐ[(NormalClosureIntegers K)[X]] R') (h : ∀ e, ∃ Q, Near K e φ Q) : f (atW K R φ) = atW K R' φ :=
  (WeightCharacter.evalAtWeight_eq_of_forall_dvd fun e => (h e).imp fun _ a => ⟨a, by simpa using map_dvd f (pow_dvd_evalAtWeight_sub h a)⟩).symm

variable (hp : 2 < p)
include hp

theorem weightPow_mul (hw : ‖w‖ ≤ 1) (h : IsInPowerDomain u) (h' : IsInPowerDomain u') : pw w (u * u') = pw w u * pw w u' := by
  obtain ⟨⟨k, h⟩, k', h'⟩ := And.intro h h'
  have E : u * u' * (p : ℂ_[p]) ^ (k + k') = u * (p : ℂ_[p]) ^ k * (u' * (p : ℂ_[p]) ^ k') := by rw [zpow_add₀ WeightCharacter.p_ne]; ring
  rw [pw, pw, pw, WeightCharacter.intLog_eq h, WeightCharacter.intLog_eq h', WeightCharacter.intLog_eq (k := k + k') (by rw [E, mul_pow]; exact Pow.mul_sub_one_le (Pow.inv_p_lt p).le h h'),
    E, (WeightCharacter.hasLog_of_pow h).padicLog_mul (WeightCharacter.hasLog_of_pow h'), mul_add]
  exact WeightCharacter.exp_add hp (WeightCharacter.mul_le hw ((WeightCharacter.norm_log_of_pow hp h).trans_le h)) (WeightCharacter.mul_le hw ((WeightCharacter.norm_log_of_pow hp h').trans_le h'))
theorem WeightCharacter.exists_weightPow_eq_exp (h : IsInPowerDomain u) : ∃ l : ℂ_[p], ‖l‖ ≤ (p : ℝ)⁻¹ ∧ ∀ w, pw w u = NormedSpace.exp (w * l) :=
  h.elim fun _ h => ⟨_, (norm_log_of_pow hp h).trans_le h, fun _ => by rw [pw, intLog_eq h]⟩
theorem norm_weightPow_sub_le (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (h : IsInPowerDomain u) : ‖pw w u - pw w' u‖ ≤ ‖w - w'‖ / p := by
  obtain ⟨l, h, E⟩ := WeightCharacter.exists_weightPow_eq_exp hp h
  have a := WeightCharacter.mul_le hw' h
  have b := WeightCharacter.mul_le (Pow.sub_le hw hw' rfl) h
  rw [E, E, show w * l = w' * l + (w - w') * l by ring, WeightCharacter.exp_add hp a b, ← mul_sub_one]
  exact Pow.unit_mul_le (((WeightCharacter.norm_exp hp a).trans a).trans (Pow.inv_p_lt p).le) ((WeightCharacter.norm_exp hp b).trans (norm_mul_le_of_le le_rfl h))
theorem weightPow_intCast (h : IsInPowerDomain u) {n : ℤ} (hn : (p : ℤ) ^ 2 - 1 ∣ n) : pw n u = (u * (p : ℂ_[p]) ^ Int.log p ‖u‖) ^ n := by
  obtain ⟨⟨k, h⟩, m, rfl⟩ := And.intro h hn
  rw [pw, WeightCharacter.intLog_eq h, ← (WeightCharacter.hasLog_of_pow h).padicLog_zpow₂, WeightCharacter.exp_log hp]
  rw [zpow_mul, ← Nat.cast_pow, ← Nat.cast_pred (by positivity), zpow_natCast]
  have := Pow.pow_sub_one_le (Pow.inv_p_lt p).le h
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]; exact this m
  · rw [zpow_neg, zpow_natCast, Pow.inv_sub_one ((this m).trans_lt (Pow.inv_p_lt p))]; exact this m
theorem hasSum_binomial_weightPow (hw : ‖w‖ ≤ 1) (h : ‖u‖ ≤ (p : ℝ)⁻¹) :
    HasSum (fun k => (descPochhammer ℂ_[p] k).eval w / k.factorial * u ^ k) (pw w (1 + u)) := by
  rw [WeightCharacter.weightPow_eq_exp_mul_padicLog (by rwa [add_sub_cancel_left])]; exact WeightCharacter.hasSum_binom hp hw h

variable [HasQuad K]
theorem exists_near_pw_prod_embIn (z : Kˣ) (e) : ∃ Q, Near K e (fun w => pw w (∏ σ ∈ cmType K !s, embIn ℂ_[p] σ z)) Q := by
  obtain ⟨k, h⟩ := isPw_prod_embIn z (!s)
  obtain ⟨l, a, b⟩ := WeightCharacter.exists_log hp (unramifiedQuadratic_le_iff_hasQuad.2 ‹_› (WeightCharacter.prod_mem z.1 _)) (map_prod ..) h
  obtain ⟨_, k⟩ := WeightCharacter.near_exp hp (a.trans_le h) b
  exact (k e).elim fun _ k => ⟨_, k.2⟩
theorem characterPow_mul (z z' : Kˣ) : characterPow s R (z * z' : K) = characterPow s R (z : K) * characterPow s R (z' : K) := WeightCharacter.evalAtWeight_eq_of_forall_dvd fun e => by
  have h := exists_near_pw_prod_embIn (K := K) (s := s) hp
  obtain ⟨⟨Q, a⟩, Q', b⟩ := And.intro (h z e) (h z' e)
  refine ⟨Q * Q', fun w hw => ?_, by rw [map_mul]; exact dvd_mul_sub_mul (pow_dvd_evalAtWeight_sub (h z) a) (pow_dvd_evalAtWeight_sub (h z') b)⟩
  simp only [(embIn ℂ_[p] _).map_mul, Finset.prod_mul_distrib, weightPow_mul hp hw (isPw_prod_embIn z _) (isPw_prod_embIn z' _)]
  exact WeightCharacter.near_mul a b w hw
theorem mul_X_dvd_wpow_sub_one (z : Kˣ) : p * algebraMap (NormalClosureIntegers K)[X] R .X ∣ characterPow s R (z : K) - 1 := by
  obtain ⟨k, h⟩ := isPw_prod_embIn z (!s)
  obtain ⟨l, a, b⟩ := WeightCharacter.exists_log hp (unramifiedQuadratic_le_iff_hasQuad.2 ‹_› (WeightCharacter.prod_mem z.1 _)) (map_prod ..) h
  rw [← pow_one (p : R)]; exact WeightCharacter.dvd_exp hp ((a.trans_le h).trans (pow_one _).ge) b
theorem pow_dvd_wpow_sub_one_of_norm_le {z : K} (h : ‖z - 1‖ ≤ (p : ℝ)⁻¹ ^ (e + 1)) : (p : R) ^ (e + 1) ∣ characterPow s R z - 1 := by
  have le : (p : ℝ)⁻¹ ^ (e + 1) ≤ (p : ℝ)⁻¹ := pow_le_of_le_one (by positivity) (Pow.inv_p_lt p).le e.succ_ne_zero
  have one := le.trans (Pow.inv_p_lt p).le
  have k : ‖((∏ σ ∈ cmType K !s, embIn ℂ_[p] σ z) * (p : ℂ_[p]) ^ (0 : ℤ)) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹ ^ (e + 1) := by
    rw [zpow_zero, mul_one]
    exact Pow.pow_sub_one_le one (Finset.prod_induction _ (fun u : ℂ_[p] => ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ (e + 1)) (fun _ _ => Pow.mul_sub_one_le one) (by simp)
      fun σ _ => by rwa [← WeightCharacter.norm_embIn σ, map_sub, map_one] at h) _
  obtain ⟨l, a, b⟩ := WeightCharacter.exists_log hp (unramifiedQuadratic_le_iff_hasQuad.2 ‹_› (WeightCharacter.prod_mem z _)) (map_prod ..) (k.trans le)
  exact dvd_of_mul_right_dvd (WeightCharacter.dvd_exp hp (a.trans_le k) b)

end ArtinAllFields.EF.An

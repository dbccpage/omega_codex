import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Weights
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.SmallSlope
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc RatioSeries CritCl Filter
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {w : ℕ} {𝒱 : Weight N}

section
variable {ι R R' : Type} [Fintype ι] [CommRing R] [CommRing R'] (𝒲 : ι → Weight N) (x y : ι → Matrix (Fin N) (Fin N) R)
def tn : Matrix (∀ σ, (𝒲 σ).d) (∀ σ, (𝒲 σ).d) R := .of fun u v => ∏ σ, (𝒲 σ).ρ (y σ) (u σ) (v σ)
theorem map_tensorRepresentation (f : R →+* R') : (tn 𝒲 y).map f = tn 𝒲 fun σ => (y σ).map f := by ext; simp [tn, ← Weight.map_ρ]
theorem tensorRepresentation_one : tn (R := R) 𝒲 (fun _ => 1) = 1 := by ext; simp [tn, Matrix.one_apply, Finset.prod_boole, funext_iff]
variable [DecidableEq ι]
theorem tensorRepresentation_mul : tn 𝒲 (x * y) = tn 𝒲 x * tn 𝒲 y := by ext; simp [tn, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
theorem prod_highestVector_eq_mulVec (u : ∀ σ, (𝒲 σ).d) : ∏ σ, hv (𝒲 σ) (y σ) (u σ) = (tn 𝒲 y *ᵥ fun v => ((∏ σ, (𝒲 σ).vec (v σ) : ℤ) : R)) u := by
  simp [tn, hv, Matrix.mulVec, dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]
end

def io : NormalClosureIntegers K →+* ℂ_[p] := algebraMap _ _
theorem integersInclusion_injective : Function.Injective (io (K := K)) := (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective
theorem io_embO_eq_embIn (σ : Emb p K) {z : K} (h : ‖z‖ ≤ 1) : io (integralEmbedding σ z) = embIn ℂ_[p] σ z := algebraMap_integralEmbedding σ h
theorem io_eval_eq_aeval (Q : (NormalClosureIntegers K)[X]) : io (Q.eval (w : NormalClosureIntegers K)) = Q.aeval (w : ℂ_[p]) := (Polynomial.eval₂_at_natCast ..).symm
theorem exists_integersInclusion_eq_of_norm_le_one {a} (m : a ∈ NormalClosureCoefficientField K) (l : ‖a‖ ≤ 1) : ∃ b : NormalClosureIntegers K, io b = a := by
  obtain ⟨b, m, rfl⟩ := m
  exact ⟨⟨b, WeightCharacter.mem_OK_iff.2 ⟨m, (WeightCharacter.norm_up b).symm.trans_le l⟩⟩, rfl⟩

variable (K) in
theorem eventually_exists_integersInclusion_eq_pow_mul_rat (q : ℚ) : ∀ᶠ k : ℕ in atTop, ∃ b : NormalClosureIntegers K, io b = (p : ℂ_[p]) ^ k * q :=
  (((tendsto_inv_prime_pow_zero p).mul_const ‖(q : ℂ_[p])‖).eventually_le_const (u := 1) (by simp)).mono fun k h =>
    exists_integersInclusion_eq_of_norm_le_one (mul_mem (pow_mem (natCast_mem _ p) k) (SubfieldClass.ratCast_mem _ q)) (by rwa [norm_mul, norm_prime_pow_padicComplex₂])

theorem map_embO_map_io_eq_mats {x : GL (Fin N) K} (h : x ∈ mon K N) : (fun σ => (x.val.map (integralEmbedding σ)).map io) = mats x.val :=
  funext fun σ => Matrix.ext fun i j => io_embO_eq_embIn σ (mem_integral_iff_norm_le_one.1 (mon_le h) i j)

theorem mats_mul (x y : GL (Fin N) K) : mats (x * y).val = mats x.val * mats y.val := funext fun _ => Matrix.map_mul

theorem exists_pt {x : GL (Fin N) K} (h : x ∈ mon K N) : ∃ ω : AffinoidPoint K N, ω.y = mats x.val :=
  ⟨(Lam.zero.pt (w := 0) (by simp)).mul x, (AffinoidPoint.mul_y _ h).trans ((congrArg _ (add_zero 1)).trans (mul_one _))⟩

theorem eval_sub {O ι : Type} [CommRing O] {f : O →+* ℂ_[p]} (hf : ∀ a, ‖f a‖ ≤ 1) {x : ι → ℂ_[p]} {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (h : ∀ i, ‖x i‖ ≤ ε) (Q : MvPolynomial ι O) :
    ‖Q.eval₂ f x - f Q.constantCoeff‖ ≤ ε := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa
  | add _ _ a b => rw [MvPolynomial.eval₂_add, map_add, map_add, add_sub_add_comm]; exact norm_add_le_of_le₉ a b
  | mul_X Q i a =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero, mul_comm]
    exact nmul (h i) (norm_le_of_norm_sub_le (hf _) (norm_sub_le_symm (a.trans e1)))

variable (s w) (𝒲 : Emb p K → Weight N)

def ell (σ : Emb p K) : ℕ := if σ ∈ cmType K !s then w else 0
def nu (y : Mats K N) : ℂ_[p] := pw w (∏ σ ∈ cmType K !s, y σ 0 0) * ((∏ σ ∈ cmType K !s, y σ 0 0) ^ w)⁻¹
def cf (y : Mats K N) (u : ∀ σ, (𝒲 σ).d) : ℂ_[p] := nu s w y * ∏ σ, hv (𝒲 σ) (y σ) (u σ)

structure IsExtendedAlgebraicAction (B : GL (Fin N) K → Matrix (∀ σ, (𝒲 σ).d) (∀ σ, (𝒲 σ).d) (NormalClosureIntegers K)) : Prop where
  mul : ∀ x ∈ mon K N, ∀ y ∈ mon K N, B (x * y) = B x * B y
  eq : ∀ x ∈ iwahoriSubgroup₈ K N, B x = tn 𝒲 fun σ => x.val.map (integralEmbedding σ)

theorem isExtendedAlgebraicAction_tensorRepresentation : IsExtendedAlgebraicAction 𝒲 fun x => tn 𝒲 fun σ => x.val.map (integralEmbedding σ) := ⟨fun x a y b => (Matrix.map_injective integersInclusion_injective).eq_iff.1 <| by
  rw [Matrix.map_mul, map_tensorRepresentation, map_tensorRepresentation, map_tensorRepresentation, map_embO_map_io_eq_mats a, map_embO_map_io_eq_mats b, map_embO_map_io_eq_mats (mul_mem a b), mats_mul, tensorRepresentation_mul], fun _ _ => rfl⟩

variable {s w 𝒲}

theorem nu_prod (y : Mats K N) (a : Emb p K → ℂ_[p]) : nu s w y * ∏ σ, a σ = pw w (∏ σ ∈ cmType K !s, y σ 0 0) * ∏ σ, a σ * (y σ 0 0 ^ ell s w σ)⁻¹ := by
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ell, pow_ite, pow_zero, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow, nu]; ring

theorem algebraicCoefficient_eq_mulVec (y) : cf s w 𝒲 y = (nu s w y • tn 𝒲 y) *ᵥ fun v => ((∏ σ, (𝒲 σ).vec (v σ) : ℤ) : ℂ_[p]) := funext fun u => by rw [cf, prod_highestVector_eq_mulVec, Matrix.smul_mulVec]; rfl

variable [HasQuad K] (hp : 2 < p)
include hp

theorem mod_w {a : NormalClosureIntegers K} (pos : 0 < ‖a.1‖) {f : Crit K s 𝒱} (h : ∀ ω : AffinoidPoint K N, ω.w = w → ‖f ω‖ ≤ ‖a.1‖) : ∃ g g' : Crit K s 𝒱, f - (.X - w : (NormalClosureIntegers K)[X]) • g = Polynomial.C a • g' := by
  obtain ⟨g, m, le, l⟩ := approx f pos
  obtain ⟨n, G, mem, fl, e⟩ := expandW m
  generalize Finset.range (n + 1) = t at e
  choose! H hH using fun i (hi : i ∈ t) => Crit.exists_of_cl (flat_le hp fl (fun ω _ => (e ω).symm.trans rfl ▸ le ω) hi) (.of (mem i))
  choose D hD using sub_dvd_pow_sub_pow (.X : (NormalClosureIntegers K)[X]) w
  refine ⟨∑ i ∈ t, D i • H i, Crit.dvd_iff.2 fun ω => ?_⟩
  have w1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] w
  have k := norm_le_of_norm_sub_le (h ⟨w, ω.y, w1, ω.mem⟩ rfl) (l _)
  have : ((.X - w : (NormalClosureIntegers K)[X]) • ∑ i ∈ t, D i • H i) ω = g ω - ∑ i ∈ t, (w : ℂ_[p]) ^ i * G i ω := by
    rw [Crit.smul_apply, crit_sum, Finset.mul_sum, e, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [Crit.smul_apply, ← mul_assoc, ← map_mul, ← hD, hH i hi, map_sub, map_pow, map_pow, map_natCast, Polynomial.aeval_X, sub_mul]
  rw [Crit.sub_apply, this, ← sub_add]
  refine norm_add_le_of_le₉ (l ω) ?_
  choose F hF using fl
  simpa only [e, hF, mul_left_comm _ (pw _ _), ← Finset.mul_sum, norm_mul, norm_weightPow_prod_eq_one hp w1, norm_weightPow_prod_eq_one hp ω.le] using k

variable (K s 𝒱) in
theorem near_low : ∃ k : ℕ, ∀ z : Kˣ, ‖z.val‖ ≤ 1 → ∀ f : Crit K s 𝒱, ∃ r : _ → (NormalClosureIntegers K)[X], ∀ ω : AffinoidPoint K N,
    ‖(p : ℂ_[p]) ^ k * f (ω.mul (dg N 1 z)) - ∑ u, (r u).aeval ω.w * gen s 𝒱 u 0 ω.w (clear .univ ω.y)‖ ≤ ‖z.val‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) := by
  obtain ⟨k, H⟩ := series K s 𝒱 hp
  generalize hE : Module.finrank ℚ_[p] K * _ = E
  refine ⟨k * (E + 1 + 1), fun z hz f => ?_⟩
  rw [pow_mul, pow_succ _ (E + 1)]
  obtain big | sm := le_total ‖(p : ℂ_[p]) ^ k‖ ‖z.val‖
  · refine ⟨fun _ => 0, fun ω => ?_⟩
    simp only [Polynomial.aeval_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    exact nmul (nmul (by rw [norm_pow]; gcongr) (norm_prime_pow_le_one p k)) (crit_le ..)
  obtain ⟨g, hg, le, l⟩ := approx f (pow_pos (norm_pos_iff.2 z.ne_zero) (E + 1))
  obtain ⟨Q, e⟩ := H .univ g (Submodule.span_mono (by rintro f ⟨k, u, m, -, h⟩; exact ⟨k, u, m, by simp, h⟩) hg) le
  obtain ⟨c, hc⟩ : ∃ c : NormalClosureIntegers K, io c = ((p : ℂ_[p]) ^ k) ^ (E + 1) * (∏ σ, embIn ℂ_[p] σ z.val) ^ ∑ i with i ≠ 0, 𝒱.hw i :=
    ⟨(p ^ k) ^ (E + 1) * (∏ σ, integralEmbedding σ z.val) ^ ∑ i with i ≠ 0, 𝒱.hw i, by simp only [map_mul, map_pow, map_natCast, map_prod, io_embO_eq_embIn _ hz]⟩
  refine ⟨fun u => .C c * (Q u).constantCoeff, fun ω => ?_⟩
  have h := isDiagonalScaling_mul_stepDiagonal hz ω
  generalize ω.mul _ = ω' at h ⊢
  refine norm_sub_le_trans₂ (b := ((p : ℂ_[p]) ^ k) ^ (E + 1) * (p : ℂ_[p]) ^ k * g ω') (by rw [← mul_sub]; exact WeightCharacter.mul_le (nmul (npow (norm_prime_pow_le_one p k) _) (norm_prime_pow_le_one p k)) (l _)) ?_
  rw [mul_assoc, e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le₇ (by positivity) fun u _ => ?_
  have sc' : gen s 𝒱 u 0 ω'.w (clear .univ ω'.y) = (∏ σ, embIn ℂ_[p] σ z.val) ^ (∑ i with i ≠ 0, 𝒱.hw i) * gen s 𝒱 u 0 ω.w (clear .univ ω.y) := by
    simp only [gen_zero_eq_weightPow_mul, clear, Finset.mem_univ, if_true, clr_apply_zero_row, tv, h.1, h.2, hv_clr_sc_mul_eq_pow_smul 𝒱 (y_spec ω _).1, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow]
    simp only [sc, Matrix.diagonal_mul, if_true, one_mul]
    ring
  obtain ⟨L, mem, hL⟩ := exists_low (K := K) s 𝒱 u
  have alg (P a b n x : ℂ_[p]) : P ^ (E + 1) * (a * (n * x)) - P ^ (E + 1) * n * b * x = n * ((a - b) * P) * P ^ E * x := by ring
  rw [sc', ← hL, Polynomial.aeval_mul, Polynomial.aeval_C, ← io, hc, alg, pow_succ, h.1]
  refine nmul (nmul (norm_mul_le_of_le ?_ ?_) (npow (norm_prime_pow_le_one p k) _)) (rows_norm hp mem ω)
  · simp only [norm_pow, norm_prod, norm_embedding₂, Finset.prod_const, Finset.card_univ, AlgHom.card, ← pow_mul, hE, le_rfl]
  rw [norm_mul, ← le_div_iff₀ (norm_pos_iff.2 (prime_pow_ne_zero₅ k))]
  refine eval_sub (f := (Polynomial.aeval (R := NormalClosureIntegers K) ω.w).toRingHom) (norm_aeval · ω.le) (by positivity) (div_le_one_of_le₀ sm (norm_nonneg _)) (fun i => ?_) _
  rw [norm_div, show RatioSeries.rat .univ ω'.y i = embIn ℂ_[p] i.1.1 z.val * RatioSeries.rat .univ ω.y i by simp [RatioSeries.rat, h.2, sc, i.2.2, mul_div_assoc]]
  gcongr
  exact nmul (norm_embedding₂ _ _).le (cc_le i.1.1 i.1.2 ω)

section
variable (hw : ∀ σ, (𝒲 σ).hw = 𝒱.hw + Pi.single 0 (ell s w σ))
include hw

theorem norm_sub_sum_algebraicCoefficient_le : ∀ᶠ k : ℕ in atTop, ∀ z : Kˣ, ‖z.val‖ ≤ 1 → ∀ f : Crit K s 𝒱, ∃ r : _ → NormalClosureIntegers K, ∀ ω : AffinoidPoint K N, ω.w = w →
    ‖(p : ℂ_[p]) ^ k * f (ω.mul (dg N 1 z)) - ∑ u, io (r u) * cf s w 𝒲 ω.y u‖ ≤ ‖z.val‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) := by
  obtain ⟨k₀, H⟩ := near_low K s 𝒱 hp
  rw [← map_add_atTop_eq_nat k₀, eventually_map]
  filter_upwards [eventually_all.2 fun u : Emb p K → 𝒱.d => prod_int (eventually_exists_integersInclusion_eq_pow_mul_rat K) fun σ => low_mem (fun ω : AffinoidPoint K N => ω.y σ) (hw σ) (fun ω => (y_spec ω σ).1) (u σ)] with k h z hz f
  choose n v c h using h
  obtain ⟨r, l⟩ := H z hz f
  have key {O F α β : Type} [CommRing O] [CommRing F] [Fintype α] [Fintype β] (i : O →+* F) (v : α → β) (c : α → O) : ∃ r : β → O, ∀ t : β → F, ∑ u, i (r u) * t u = ∑ a, i (c a) * t (v a) :=
    ⟨fun u => ∑ a, if v a = u then c a else 0, fun t => by simp only [map_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp [apply_ite i]⟩
  refine (key io (fun a : Σ u, Fin (n u) => v a.1 a.2) fun a => (r a.1).eval (w : NormalClosureIntegers K) * c a.1 a.2).imp fun r' e ω hω => le_of_eq_of_le (congrArg _ ?_) (WeightCharacter.mul_le (norm_prime_pow_le_one p k) (l ω))
  rw [e, mul_sub, pow_add, mul_assoc, Fintype.sum_sigma, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
  simp only [mul_one] at h
  simp only [gen_zero_eq_weightPow_mul, clear, Finset.mem_univ, if_true, clr_apply_zero_row, tv, mul_left_comm ((p : ℂ_[p]) ^ k), h, Finset.mul_sum, hω]
  exact Finset.sum_congr rfl fun m _ => by rw [cf, nu_prod, io.map_mul, io_eval_eq_aeval]; ring

theorem norm_nu_mul_tn_le_one (ω : AffinoidPoint K N) (u v) : ‖nu s w ω.y * tn 𝒲 ω.y u v‖ ≤ 1 := by
  rw [tn, Matrix.of_apply, nu_prod, norm_mul, norm_weightPow_prod_eq_one hp (IsUltrametricDist.norm_natCast_le_one _ w), one_mul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun σ _ => ?_
  have ne := (y_spec ω σ).1
  have e := (𝒲 σ).ρ_smul (ω.y σ 0 0) ((ω.y σ 0 0)⁻¹ • ω.y σ)
  simp only [smul_inv_smul₀ ne, hw, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', pow_add] at e
  rw [e, Matrix.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel_right₀ (pow_ne_zero _ ne)]
  exact nmul (npow (y_le ..) _) (ρ_mem (C.Rec.padicComplexIntegers₄ p) (fun i j => by rw [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]; exact RatioSeries.div_le ω σ i j) _ _)

theorem exists_crit_eq_algebraicCoefficient (u) : ∃ F : Crit K s 𝒱, ∀ ω : AffinoidPoint K N, ω.w = w → F ω = cf s w 𝒲 ω.y u := by
  refine (Crit.exists_of_cl (φ := fun ω => pw ω.w (∏ σ ∈ cmType K !s, ω.y σ 0 0) * ∏ σ, hv (𝒲 σ) (ω.y σ) (u σ) * (ω.y σ 0 0 ^ ell s w σ)⁻¹) (fun ω => ?_) ?_).imp
    fun F h ω e => by rw [h, e, cf, nu_prod]
  · rw [norm_mul, norm_weightPow_prod_eq_one hp ω.le]
    nth_rw 1 [← norm_weightPow_prod_eq_one hp (IsUltrametricDist.norm_natCast_le_one _ w) ω (!s)]
    rw [← norm_mul, ← nu_prod, ← cf, algebraicCoefficient_eq_mulVec]
    exact norm_sum_le_of_forall_le₇ zero_le_one fun v _ => nmul (norm_nu_mul_tn_le_one hp hw ω u v) (IsUltrametricDist.norm_intCast_le_one ..)
  obtain ⟨k, n, v, c, h⟩ := (prod_int (eventually_exists_integersInclusion_eq_pow_mul_rat K) fun σ => up_mem (fun ω : AffinoidPoint K N => ω.y σ) (hw σ) (u σ)).exists
  have mem (m) : ∏ σ, (∑ i, ((v m σ).2 i : AffinoidPoint K N → ℂ_[p]) * cc σ i) ^ ell s w σ ∈ multiplierSubring s 𝒱 (cmType K !s) fun _ => True := Subring.prod_mem _ fun σ _ => by
    rw [ell]; split_ifs with h
    exacts [Subring.pow_mem _ (Subring.sum_mem _ fun i _ => Subring.mul_mem _ (intCast_mem ..) (cc_mem h i)) _, by rw [pow_zero]; exact Subring.one_mem _]
  refine (const_mem (inv_mem (pow_mem (natCast_mem _ p) k)) _ (IsUniformLimitOn.sum .univ fun m => const_mem (algebraMap_normalClosureIntegers_mem (c m)) _ (mem m _ (cl_gen (m := 0) (fun σ => (v m σ).1) fun _ _ => rfl)))).congr fun ω _ => ?_
  rw [inv_mul_eq_iff_eq_mul₀ (prime_pow_ne_zero₅ k), mul_left_comm, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.prod_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, cc, gen_zero_eq_weightPow_mul, tv, Finset.prod_mul_distrib, io]
  ring
end

variable (dv : (p : ℤ) ^ 2 - 1 ∣ (w : ℤ))
include dv

theorem weightPow_natCast {t : ℂ_[p]} (h : IsInPowerDomain t) : pw w t = (t * (p : ℂ_[p]) ^ Int.log p ‖t‖) ^ w := by simpa only [Int.cast_natCast, zpow_natCast] using weightPow_intCast hp h dv

theorem weightPow_mul_inv_pow_eq_one {t : ℂ_[p]} (h : IsInPowerDomain t) (e : ‖t‖ = 1) : pw w t * (t ^ w)⁻¹ = 1 := by
  rw [weightPow_natCast hp dv h, e, Int.log_one_right, zpow_zero, mul_one, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.1 (e ▸ one_ne_zero)))]

theorem power_mem_aux {ω : AffinoidPoint K N} (h : ∀ σ i j, ω.y σ i j ∈ NormalClosureCoefficientField K) : pw w (∏ σ ∈ cmType K !s, ω.y σ 0 0) ∈ NormalClosureCoefficientField K := by
  rw [weightPow_natCast hp dv (ω.isPw_prod_entry_zero_zero _)]; exact pow_mem (mul_mem (prod_mem fun _ _ => h ..) (zpow_mem (natCast_mem _ p) _)) _

theorem nu_one {ω : AffinoidPoint K N} (h : ∀ σ, ‖ω.y σ 0 0‖ = 1) : nu s w ω.y = 1 := weightPow_mul_inv_pow_eq_one hp dv (ω.isPw_prod_entry_zero_zero _) (by simp only [norm_prod, h, Finset.prod_const_one])

theorem nu_mul {x} (hx : x ∈ mon K N) (ω : AffinoidPoint K N) : nu s w (mats x.val * ω.y) • tn 𝒲 (mats x.val * ω.y) = nu s w (mats x.val) • tn 𝒲 (mats x.val) * nu s w ω.y • tn 𝒲 ω.y := by
  have col := weightPow_prod_mul_apply_zero_zero hp hx ⟨w, ω.y, IsUltrametricDist.norm_natCast_le_one _ w, ω.mem⟩ !s
  rw [AffinoidPoint.mul_y _ hx] at col
  dsimp only at col
  rw [← ω.mul_y hx] at col
  rw [tensorRepresentation_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ω.mul_y hx, ← one_mul (nu s w _ * _), ← weightPow_mul_inv_pow_eq_one hp dv (WeightCharacter.isPw_of_norm_sub_one_le (prod_lin hx ω !s)) (eq_one ((prod_lin hx ω !s).trans_lt p1)), nu, col]
  congr 1
  simp only [nu, mul_col hx, Finset.prod_mul_distrib, mats, Matrix.map_apply, mul_pow, mul_inv, CritCl.lin, cc]
  ring

theorem exists_B (hw : ∀ σ, (𝒲 σ).hw = 𝒱.hw + Pi.single 0 (ell s w σ)) : ∃ B, IsExtendedAlgebraicAction 𝒲 B ∧ ∀ x ∈ mon K N, ∀ ω : AffinoidPoint K N, cf s w 𝒲 (ω.mul x).y = (B x).map io *ᵥ cf s w 𝒲 ω.y := by
  have (x) (hx : x ∈ mon K N) : ∃ B : Matrix _ _ (NormalClosureIntegers K), B.map io = nu s w (mats x.val) • tn 𝒲 (mats x.val) := by
    obtain ⟨ω, e⟩ := exists_pt hx
    have m (σ i j) : ω.y σ i j ∈ NormalClosureCoefficientField K := e ▸ emb_mem σ _
    choose B h using fun u v => exists_integersInclusion_eq_of_norm_le_one (K := K) (a := nu s w ω.y * tn 𝒲 ω.y u v) (mul_mem (mul_mem (power_mem_aux hp dv m) (inv_mem (pow_mem (prod_mem fun _ _ => m ..) _)))
      (prod_mem fun σ _ => ρ_mem (NormalClosureCoefficientField K).toSubring (m σ) _ _)) (norm_nu_mul_tn_le_one hp hw ω u v)
    exact ⟨.of B, e ▸ Matrix.ext h⟩
  choose! B h using this
  refine ⟨B, ⟨fun x a y b => (Matrix.map_injective integersInclusion_injective).eq_iff.1 ?_, fun x a => (Matrix.map_injective integersInclusion_injective).eq_iff.1 ?_⟩, fun x a ω => ?_⟩
  · obtain ⟨ω, e⟩ := exists_pt b
    rw [Matrix.map_mul, h x a, h y b, h _ (mul_mem a b), mats_mul, ← e, nu_mul hp dv a]
  · obtain ⟨ω, e⟩ := exists_pt (iwahori_le_monoid a)
    rw [h x (iwahori_le_monoid a), map_tensorRepresentation, map_embO_map_io_eq_mats (iwahori_le_monoid a), ← e, nu_one hp dv fun σ => e ▸ (norm_embedding₂ σ _).trans (norm_diag a 0), one_smul]
  · rw [algebraicCoefficient_eq_mulVec, algebraicCoefficient_eq_mulVec, h x a, ω.mul_y a, nu_mul hp dv a, Matrix.mulVec_mulVec]

theorem exists_val {ω : AffinoidPoint K N} (e : ω.w = w) (h : ∀ σ i j, ω.y σ i j ∈ NormalClosureCoefficientField K) (f : Crit K s 𝒱) : ∃ b : NormalClosureIntegers K, io b = f ω := by
  have c : Continuous (io (K := K)) := (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp continuous_subtype_val
  refine (isCompact_range c).isClosed.closure_subset ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_)
  obtain ⟨g, m, le, l⟩ := approx f pos
  refine ⟨g ω, exists_integersInclusion_eq_of_norm_le_one ?_ (le ω), mem_closedBall_iff_norm'.2 (l ω)⟩
  refine CritCl.ind (P := fun g => g ω ∈ NormalClosureCoefficientField K) m (fun k u m _ => div_mem ?_ (pow_mem (natCast_mem _ p) k)) (zero_mem _) (fun _ _ => add_mem) fun Q _ => mul_mem (by rw [e, ← io_eval_eq_aeval]; exact algebraMap_normalClosureIntegers_mem _)
  rw [e]
  exact mul_mem (power_mem_aux hp dv h) (prod_mem fun σ _ => mul_mem (sum_mem fun v _ => (NormalClosureCoefficientField K).mul_mem (ρ_mem (NormalClosureCoefficientField K).toSubring (h σ) _ _) (intCast_mem ..)) (prod_mem fun i _ => pow_mem (div_mem (h ..) (h ..)) _))

theorem exists_form {F : _ → Crit K s 𝒱} (hF : ∀ u (ω : AffinoidPoint K N), ω.w = w → F u ω = cf s w 𝒲 ω.y u) (u) : ∀ᶠ k : ℕ in atTop, ∃ Λ : Crit K s 𝒱 → NormalClosureIntegers K,
    (∀ f g, Λ (f + g) = Λ f + Λ g) ∧ (∀ (Q : (NormalClosureIntegers K)[X]) f, Λ (Q • f) = Q.eval (w : NormalClosureIntegers K) * Λ f) ∧ ∀ v, Λ (F v) = (if v = u then p ^ k else 0 : ℕ) := by
  obtain ⟨e, sm⟩ := exists_small K
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, n ≠ 0 ∧ ∀ a : ℤ, ‖((n * a : ℤ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ (e + 1) :=
    ⟨p ^ (e + 1), pow_ne_zero _ (by omega), fun a => by push_cast; exact nmul (norm_prime_pow_padicComplex₂ _).le (IsUltrametricDist.norm_intCast_le_one ..)⟩
  have (m : Emb p K → Matrix (Fin N) (Fin N) ℤ) : ∃ ω : AffinoidPoint K N, ω.w = w ∧ nu s w ω.y = 1 ∧ ∀ σ, ω.y σ = (1 + n • m σ).map (Int.castRingHom _) := by
    have L : Lam fun σ => (n • m σ).map (Int.castRingHom ℂ_[p]) := ⟨fun _ _ _ => (hn _).trans (inv_prime_pow_le_one₂ ..), fun i => sm _ fun σ => (hn _).trans (inv_prime_pow_anti p e.le_succ)⟩
    refine ⟨L.pt (IsUltrametricDist.norm_natCast_le_one _ w), rfl, nu_one hp dv fun σ => eq_one ?_, fun σ => ?_⟩
    · simp only [Lam.pt, Pi.add_apply, Pi.one_apply, Matrix.add_apply, Matrix.one_apply_eq, add_sub_cancel_left]
      exact (hn _).trans_lt (inv_prime_pow_succ_lt_one p e)
    · rw [← RingHom.mapMatrix_apply, RingHom.map_add, RingHom.map_one]; rfl
  choose ω hω one hy using this
  choose b hb using fun m => exists_val (s := s) (𝒱 := 𝒱) hp dv (hω m) fun σ i j => by rw [hy]; exact intCast_mem _ _
  filter_upwards [prod_int (eventually_exists_integersInclusion_eq_pow_mul_rat K) fun σ => single_mem (𝒲 σ) n0 (fun v : ∀ σ, (𝒲 σ).d => v σ) (u σ)] with k ⟨r, m, c, h⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Crit K s 𝒱 → NormalClosureIntegers K, ∀ f, io (Λ f) = ∑ i, io (c i) * f (ω (m i)) := ⟨fun f => ∑ i, c i * b (m i) f, fun f => by simp only [map_sum, RingHom.map_mul, hb]⟩
  refine ⟨Λ, fun f g => integersInclusion_injective ?_, fun Q f => integersInclusion_injective ?_, fun v => integersInclusion_injective ?_⟩
  · simp only [RingHom.map_add, hΛ, Crit.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [RingHom.map_mul, hΛ, Crit.smul_apply, hω, io_eval_eq_aeval, Finset.mul_sum, mul_left_comm (io _)]
  · simp only [hΛ, hF _ _ (hω _), cf, one, one_mul, hy, ← h, map_natCast]
    simp [Finset.prod_boole, funext_iff]

end ArtinAllFields.EF.An.SmallSlope

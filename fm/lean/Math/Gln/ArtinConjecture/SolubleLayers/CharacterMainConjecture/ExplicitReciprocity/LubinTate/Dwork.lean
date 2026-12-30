import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Leg.Dwork₂
open Ser Disc
variable {p : ℕ} [hp : Fact p.Prime] {π z w : ℂ_[p]} {Q : ℕ} {ι X : Type} [Fintype ι] {D : Disc p ι X} {R F : Subring ℂ_[p]}
  {f g q : X → ℂ_[p]} {ρ ε r : ℝ} {o : X}

theorem ulim {g : ℕ → X → ℂ_[p]} {S : X → Prop} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, S x → ‖g (n + 1) x - g n x‖ ≤ ε) :
    TendstoUniformlyOn g (fun x => limUnder atTop (g · x)) atTop {x | S x} := by
  suffices c : UniformCauchySeqOn g atTop {x | S x} from c.tendstoUniformlyOn_of_tendsto fun u h => (c.cauchySeq h).tendsto_limUnder
  refine Metric.uniformCauchySeqOn_iff.2 fun ε e => ?_
  obtain ⟨N, h⟩ := eventually_atTop.1 (h _ (half_pos e))
  have k (x) (hx : S x) (n) (l : N ≤ n) : ‖g n x - g N x‖ < ε := by
    induction n, l using Nat.le_induction with
    | base => simpa
    | succ n l ih => simpa using add_lt' ((h n l x hx).trans_lt (half_lt_self e)) ih
  exact ⟨N, fun m a n b x hx => by simpa [dist_eq_norm] using sub_lt' (k x hx m a) (k x hx n b)⟩

theorem mem_holIn_of_tendstoUniformlyOn {g : ℕ → X → ℂ_[p]} (m : ∀ n, g n ∈ D.holIn R) (h : ∀ ρ < 1, TendstoUniformlyOn g f atTop {x | D.rad x ≤ ρ}) :
    f ∈ D.holIn R := Approx.mem fun ρ l ε e =>
  let ⟨n, h⟩ := (Metric.tendstoUniformlyOn_iff.1 (h ρ l) ε e).exists
  ⟨_, m n, fun x hx => (dist_eq_norm _ _).ge.trans (h x hx).le⟩

theorem lt_one (h : f ∈ D.int) (l : ‖f o‖ < 1) (x) : ‖f x‖ < 1 :=
  let ⟨_, l, b⟩ := exists_bound_lt h l (D.rad_lt x); (b x le_rfl).trans_lt l

theorem tendsto_origin (ho : D.rad o = 0) (h : f ∈ D.hol) : Tendsto f (comap D.rad (𝓝 0)) (𝓝 (f o)) := tendsto_of_T h fun i a => by
  obtain rfl | n := eq_or_ne a 0
  · simp only [AddChar.map_zero_eq_one, tendsto_const_nhds]
  have n : ((a : ℚ) : ℝ) ≠ 0 := by simpa
  rw [show D.T o i a = 0 by rw [← norm_eq_zero, norm_addChar, ((norm_T_le o i).trans ho.le).antisymm (norm_nonneg _), Real.zero_rpow n],
    tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← norm_addChar, Real.zero_rpow n] using
    (squeeze_zero (fun _ => norm_nonneg _) (norm_T_le (D := D) · i) tendsto_comap).rpow_const (.inr (exponent_nonneg₂ a))

theorem exists_rad {P : X → Prop} (h : ∀ᶠ x in comap D.rad (𝓝 0), P x) : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ x, D.rad x ≤ ρ → P x := by
  obtain ⟨ρ, l, h⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 h
  exact ⟨min ρ (1 / 2), by positivity, min_lt_of_right_lt (by norm_num), fun x hx =>
    h (mem_closedBall_zero_iff.2 ((norm_norm _).trans_le (hx.trans (min_le_left _ _))))⟩

theorem identity (hf : f ∈ D.hol) (hg : g ∈ D.hol) (h0 : 0 < ρ) (h1 : ρ < 1) (h : ∀ x, D.rad x ≤ ρ → f x = g x) (x) : f x = g x :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| (Disc.norm_le_iff (sub_mem hf hg)).2 (fun a => nonpos_of_mul_nonpos_left
    ((norm_le_iff_on (sub_mem hf hg) h0 h1).1 (fun x l => by simp [h x l]) a) (Real.rpow_pos_of_pos h0 _)) x

variable (π Q) in
def ff (z : ℂ_[p]) : ℂ_[p] := π * z + z ^ Q
variable (π Q) in
def pp (n : ℕ) (z : ℂ_[p]) : ℂ_[p] := ∏ i ∈ .range n, (1 + π⁻¹ * (ff π Q)^[i] z ^ (Q - 1))
variable (π Q) in
def quo (z : ℂ_[p]) : ℂ_[p] := limUnder atTop (pp π Q · z)
variable (π Q) in
def lg (z : ℂ_[p]) : ℂ_[p] := z * quo π Q z

@[simp] theorem lubinTateLog_zero : lg π Q 0 = 0 := zero_mul _

variable (π Q) in
structure Par : Prop where
  ne : π ≠ 0
  lt : ‖π‖ < 1
  two : 2 ≤ Q
  le : ‖(Q : ℂ_[p])‖ ≤ ‖π‖

namespace Par
variable (P : Par π Q)
include P

theorem pos : 0 < ‖π‖ := norm_pos_iff.2 P.ne
theorem Q0 : Q ≠ 0 := by have := P.two; omega
theorem Q1 : Q - 1 ≠ 0 := by have := P.two; omega
theorem lubinTatePoly_eq : ff π Q z = (π + z ^ (Q - 1)) * z := by rw [add_mul, pow_sub_one_mul P.Q0, ff]
theorem lubinTatePoly_zero : ff π Q 0 = 0 := by rw [P.lubinTatePoly_eq, mul_zero]
theorem pow_le (h : ‖z‖ ≤ r) (l : r ≤ 1) : ‖z ^ (Q - 1)‖ ≤ r := by
  rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (h.trans l) P.Q1).trans h

theorem iter_le (a : ‖π‖ ≤ r) (l : r ≤ 1) (h : ‖z‖ ≤ r) (n) : ‖(ff π Q)^[n] z‖ ≤ r ^ (n + 1) := by
  have r0 := P.pos.le.trans a
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', P.lubinTatePoly_eq, pow_succ']
    exact norm_mul_le_of_le (add_le' a (P.pow_le (ih.trans (pow_le_of_le_one r0 l n.succ_ne_zero)) l)) ih

theorem iter_lt (h : ‖z‖ < 1) (n) : ‖(ff π Q)^[n] z‖ < 1 :=
  (P.iter_le (le_max_left _ _) (max_lt P.lt h).le (le_max_right _ _) n).trans_lt (pow_lt_one₀ (by positivity) (max_lt P.lt h) n.succ_ne_zero)

theorem iter_tendsto (h : ‖z‖ < 1) : Tendsto ((ff π Q)^[·] z) atTop (𝓝 0) :=
  squeeze_zero_norm (P.iter_le (le_max_left _ _) (max_lt P.lt h).le (le_max_right _ _))
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt P.lt h)).comp (tendsto_add_atTop_nat 1))

theorem uniform (l : r < 1) : TendstoUniformlyOn (pp π Q) (quo π Q) atTop {z | ‖z‖ ≤ r} := by
  wlog a : ‖π‖ ≤ r generalizing r
  · exact (this P.lt le_rfl).mono fun z (h : ‖z‖ ≤ r) => h.trans (le_of_not_ge a)
  have r0 := P.pos.le.trans a
  obtain ⟨u, s, u0, b⟩ : ∃ u : ℕ → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧ ∀ z, ‖z‖ ≤ r → ∀ i, ‖π⁻¹ * (ff π Q)^[i] z ^ (Q - 1)‖ ≤ u i :=
    ⟨_, ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one r0 l)).mul_left ‖π⁻¹‖, fun _ => by positivity,
      fun z h i => norm_mul_le_of_le le_rfl (P.pow_le (P.iter_le a l.le h i) (pow_le_one₀ r0 l.le))⟩
  refine ulim fun ε e => ((s.tendsto_atTop_zero.const_mul (Real.exp (∑' i, u i))).eventually_le_const (u := ε) (by simpa)).mono
    fun n hn z h => le_trans ?_ hn
  rw [pp, pp, Finset.prod_range_succ, mul_one_add, add_sub_cancel_left]
  refine norm_mul_le_of_le (le_trans ?_ (Real.exp_le_exp.2 (s.sum_le_tsum (.range n) fun i _ => u0 i))) (b z h n)
  rw [norm_prod, Real.exp_sum]
  gcongr with i
  exact (norm_add_le_of_le norm_one.le (b z h i)).trans (by linarith [Real.add_one_le_exp (u i)])

theorem quo_zero : quo π Q 0 = 1 := by
  simpa [quo, pp, Function.iterate_fixed P.lubinTatePoly_zero, P.Q1] using tendsto_const_nhds.limUnder_eq

theorem tendsto (h : ‖z‖ < 1) : Tendsto (fun n => (ff π Q)^[n] z / π ^ n) atTop (𝓝 (lg π Q z)) := by
  refine (((P.uniform h).tendsto_at (x := z) (le_refl ‖z‖)).const_mul z).congr fun n => ?_
  induction n with
  | zero => simp [pp]
  | succ n ih =>
    have := P.ne
    rw [pp, Finset.prod_range_succ, ← pp, ← mul_assoc, ih, Function.iterate_succ_apply', P.lubinTatePoly_eq]; field_simp; ring

theorem lubinTateLog_ff_eq_mul (h : ‖z‖ < 1) : lg π Q (ff π Q z) = π * lg π Q z :=
  tendsto_nhds_unique (P.tendsto (P.iter_lt h 1)) ((((P.tendsto h).comp (tendsto_add_atTop_nat 1)).const_mul π).congr fun n => by
    have := P.ne; simp [pow_succ]; field_simp)

theorem norm_ff_sub_linear_le (l : r ≤ 1) (hw : ‖w‖ ≤ r) (h : ‖z - w‖ ≤ ‖π‖ * r) : ‖ff π Q z - ff π Q w - π * (z - w)‖ ≤ r * ‖π * (z - w)‖ := by
  obtain ⟨c, e⟩ := sq_dvd_add_pow_sub_sub (⟨z - w, h.trans (mul_le_one₀ P.lt.le ((norm_nonneg _).trans hw) l)⟩ : padicComplexIntegers₄ p) ⟨w, hw.trans l⟩ Q
  have e := congrArg (padicComplexIntegers₄ p).subtype e
  simp only [map_sub, map_pow, map_mul, map_add, map_natCast, Subring.subtype_apply, add_sub_cancel] at e
  rw [show ff π Q z - ff π Q w - π * (z - w) = (Q * w ^ (Q - 1) + (z - w) * c) * (z - w) by rw [ff, ff]; linear_combination e,
    norm_mul π, ← mul_assoc, mul_comm r]
  exact norm_mul_le_of_le (add_le' (norm_mul_le_of_le P.le (P.pow_le hw l)) (by simpa using norm_mul_le_of_le h c.2)) le_rfl

theorem near (l : r ≤ 1) (w1 : ‖w‖ < 1) (hw : ‖w‖ ≤ r) (h : ‖z - w‖ ≤ ‖π‖ * r) : ‖lg π Q z - lg π Q w - (z - w)‖ ≤ r * ‖z - w‖ := by
  have z1 : ‖z‖ < 1 := by simpa using add_lt' ((h.trans (mul_le_of_le_one_right P.pos.le l)).trans_lt P.lt) w1
  refine le_of_tendsto' (((P.tendsto z1).sub (P.tendsto w1)).sub_const _).norm fun n => ?_
  have r0 := (norm_nonneg _).trans hw
  clear z1 w1
  induction n generalizing z w with
  | zero => simp; positivity
  | succ n ih =>
    have a := P.norm_ff_sub_linear_le l hw h
    have b := add_le' (a.trans (mul_le_of_le_one_left (norm_nonneg _) l)) le_rfl
    rw [sub_add_cancel] at b
    have c := add_le' ((ih (by rw [P.lubinTatePoly_eq, ← one_mul r]; exact norm_mul_le_of_le (add_le' P.lt.le ((P.pow_le hw l).trans l)) hw)
      (b.trans ((norm_mul_le_of_le P.lt.le h).trans (one_mul _).le))).trans (mul_le_mul_of_nonneg_left b r0)) a
    rw [norm_mul, mul_left_comm, ← div_le_iff₀' P.pos, ← norm_div] at c
    rwa [sub_add_sub_cancel, sub_div, sub_div, div_div, div_div, mul_div_cancel_left₀ _ P.ne, ← pow_succ] at c

theorem inj (hz : ‖z‖ ≤ ‖π‖ / 2) (hw : ‖w‖ ≤ ‖π‖ / 2) (h : lg π Q z = lg π Q w) : z = w := by
  have l := P.lt
  have := P.near (r := 2⁻¹) (by norm_num) (by linarith) (by linarith) (sub_le' hz hw)
  rw [h, sub_self, zero_sub, norm_neg] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

theorem torsion (h : ‖z‖ < 1) (e : lg π Q z = 0) : ∃ n, (ff π Q)^[n] z = 0 :=
  ((P.iter_tendsto h).norm.eventually_le_const (u := ‖π‖ / 2) (by simpa using P.ne)).exists.imp fun n l => P.inj l (by simp; positivity) <| by
    clear l
    induction n with
    | zero => simpa
    | succ n ih => rw [Function.iterate_succ_apply', P.lubinTateLog_ff_eq_mul (P.iter_lt h n), ih]; simp

omit P in
theorem lubinTatePoly_mem_holIn (a : π ∈ R) (h : g ∈ D.holIn R) : (fun x => ff π Q (g x)) ∈ D.holIn R :=
  add_mem (mul_mem (const_mem a) h) (pow_mem h Q)

theorem quo_mem (a : π ∈ F) (b : π⁻¹ ∈ F) (h : g ∈ D.holIn (F ⊓ padicComplexIntegers₄ p)) (l : ‖g o‖ < 1) : (fun x => quo π Q (g x)) ∈ D.holIn F := by
  have it (n) : (fun x => (ff π Q)^[n] (g x)) ∈ D.holIn F := by
    induction n with
    | zero => exact holIn_mono inf_le_left h
    | succ n ih => simp only [Function.iterate_succ_apply']; exact lubinTatePoly_mem_holIn a ih
  refine mem_holIn_of_tendstoUniformlyOn (g := fun n x => pp π Q n (g x)) (fun n => ?_) fun ρ hρ => ?_
  · simp only [pp, ← Finset.prod_fn]
    exact prod_mem fun i _ => add_mem (one_mem _) (mul_mem (const_mem b) (pow_mem (it i) _))
  · obtain ⟨B, l, b⟩ := exists_bound_lt (holIn_mono inf_le_right h) l hρ
    exact ((P.uniform l).comp g).mono b

theorem lubinTateLog_mem_holIn (a : π ∈ F) (b : π⁻¹ ∈ F) (h : g ∈ D.holIn (F ⊓ padicComplexIntegers₄ p)) (l : ‖g o‖ < 1) : (fun x => lg π Q (g x)) ∈ D.holIn F :=
  mul_mem (holIn_mono inf_le_left h) (P.quo_mem a b h l)

theorem rigid (ho : D.rad o = 0) (hf : f ∈ D.hol) (hg : g ∈ D.hol) (f0 : f o = 0) (g0 : g o = 0) (h : ∀ x, lg π Q (f x) = lg π Q (g x)) :
    ∀ x, f x = g x :=
  let ⟨_, a, b, c⟩ := exists_rad (((tendsto_origin ho hf).norm.eventually_le_const (u := ‖π‖ / 2) (by simp [f0, P.ne])).and
    ((tendsto_origin ho hg).norm.eventually_le_const (u := ‖π‖ / 2) (by simp [g0, P.ne])))
  identity hf hg a b fun x l => P.inj (c x l).1 (c x l).2 (h x)

end Par

theorem three_circles (h0 : 0 < ρ) (h1 : ρ < 1) (l : r < 1) (e : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ D.int, (∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ δ) → ∀ x, D.rad x ≤ r → ‖f x‖ ≤ ε := by
  obtain ⟨s, s0, s1, le⟩ := exists_rho l
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h0 s1
  have m0 : m ≠ 0 := by rintro rfl; linarith
  refine ⟨_, pow_pos e m, fun f hf b x hx => (norm_le_iff_on (mem_hol hf) s0 s1).2 (fun a => le_of_pow_le_pow_left₀ m0 e.le
    (le_trans ?_ ((norm_le_iff_on (mem_hol hf) h0 h1).1 b a))) x (hx.trans le)⟩
  rw [mul_pow, Real.rpow_pow_comm s0.le]
  exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) ((Disc.norm_le_iff (mem_hol hf)).1 (mem_int.1 hf).2 a) m0)
    (Real.rpow_le_rpow (by positivity) hm.le (Finset.sum_nonneg fun _ _ => exponent_nonneg₂ _)) (by positivity) (norm_nonneg _)

variable {φ : X → X} (hφ : ∀ x i b, D.T (φ x) i b = D.T x i b ^ Q)
include hφ

theorem frob_mor : D.IsMor D R φ := fun i a => by simp only [hφ]; exact pow_mem (T_mem i a) Q

theorem frob_rad (x) : D.rad (φ x) ≤ D.rad x ^ Q := (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) _)).2 fun i => by
  rw [hφ, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_T_le x i) _

theorem frob_lift {n : ℕ} (hQ : Q = p ^ n) (hR : R ≤ padicComplexIntegers₄ p) (hπ : ‖(p : ℂ_[p])‖ ≤ ‖π‖) (fr : ∀ r ∈ R, ‖r - r ^ Q‖ ≤ ‖π‖) (h : g ∈ D.holIn R) (x) :
    ‖g (φ x) - g x ^ Q‖ ≤ ‖π‖ := by
  have dv : ∀ a b : padicComplexIntegers₄ p, a ∣ b → ‖b.1‖ ≤ ‖a.1‖ := by rintro a _ ⟨b, rfl⟩; simpa using norm_mul_le_of_le (le_refl ‖a.1‖) b.2
  obtain ⟨f, hf, b⟩ := mem_holIn.1 h _ (max_lt (D.rad_lt x) (D.rad_lt (φ x))) _ (norm_p_pos.trans_le hπ)
  have k : ‖f x‖ ≤ 1 ∧ ‖f (φ x) - f x ^ Q‖ ≤ ‖π‖ := by
    refine poly_ind (P := fun f => ‖f x‖ ≤ 1 ∧ ‖f (φ x) - f x ^ Q‖ ≤ ‖π‖) (fun r hr a => ?_) (fun f g a b => ⟨add_le' a.1 b.1, ?_⟩) hf
    · have m := (mem_int.1 (mon_mem (D := D) a)).2 x
      refine ⟨(padicComplexIntegers₄ p).mul_mem (hR hr) m, ?_⟩
      convert norm_mul_le_of_le (fr r hr) ((padicComplexIntegers₄ p).pow_mem m Q) using 1
      · simp [mon, hφ, Finset.prod_pow, mul_pow, sub_mul]
      · simp
    · let u : padicComplexIntegers₄ p := ⟨_, a.1⟩
      let v : padicComplexIntegers₄ p := ⟨_, b.1⟩
      obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out u v n
      convert sub_le' (add_le' a.2 b.2) ((dv p ((u + v) ^ Q - u ^ Q - v ^ Q) ⟨u * v * r, by rw [hQ, e]; ring⟩).trans hπ) using 2
      simp [u, v]; ring
  convert sub_le' (add_le' (b _ (le_max_right _ _)) k.2)
    ((dv _ _ (sub_dvd_pow_sub_pow (⟨_, (mem_int.1 (holIn_mono hR h)).2 x⟩ : padicComplexIntegers₄ p) ⟨_, k.1⟩ Q)).trans (b x (le_max_left _ _))) using 2
  simp

theorem Par.int_part (P : Par π Q) (hF : IsClosed (F : Set ℂ_[p])) (hf : f ∈ D.holIn F) (h0 : 0 < ρ) (h1 : ρ < 1) (e0 : 0 ≤ ε) (e : ε ≤ (‖π‖ / 2) ^ 2)
    (b : ∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ ε) (c : ∀ x, ‖π * f x - f (φ x)‖ ≤ ‖π‖) :
    ∃ g ∈ D.holIn (F ⊓ padicComplexIntegers₄ p), ∀ x, D.rad x ≤ ρ → ‖f x - g x‖ ≤ ε / 2 := by
  have m := mem_hol hf
  have S := isSeries_coeff m
  obtain ⟨g, hg⟩ := D.exists_isSeries (c := fun a => if ‖D.coeff f a‖ ≤ 1 then D.coeff f a else 0) fun ρ h0 h1 =>
    squeeze_zero (fun _ => by positivity) (fun a => by gcongr; split_ifs <;> simp) (S.conv ρ h0 h1)
  refine ⟨g, hg.mem fun a => by split_ifs with h; exacts [⟨coeff_mem hF hf a, h⟩, zero_mem _], fun x hx =>
    hasSum_norm_le ((S.sum x).sub (hg.sum x)) (by positivity) fun a => ?_⟩
  split_ifs with h
  · simp; positivity
  rw [zero_mul, sub_zero]
  refine (norm_term_le hx _ a).trans ?_
  have m' := (frob_mor hφ).comp_mem m
  have m'' : π • f - f ∘ φ ∈ D.hol := sub_mem (mul_mem (const_mem (Subring.mem_top π)) m) m'
  have a1 := (norm_le_iff_on m h0 h1).1 b a
  obtain ⟨s, s0, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = ρ := ⟨_, Real.sqrt_pos.2 h0, Real.sq_sqrt h0.le⟩
  have s1 : s < 1 := by nlinarith
  have a2 := (norm_le_iff_on m' s0 s1).1 (fun x l => b _ ((frob_rad hφ x).trans
    ((pow_le_pow_left₀ (norm_nonneg _) l _).trans (pow_le_pow_of_le_one s0.le s1.le P.two)))) a
  have a3 := IsUltrametricDist.norm_add_le_max (D.coeff (π • f - f ∘ φ) a) (D.coeff (f ∘ φ) a)
  rw [← Pi.add_apply, ← coeff_add m'' m', sub_add_cancel, coeff_smul _ m, Pi.smul_apply, norm_smul, le_max_iff] at a3
  have a3 := a3.resolve_left fun l => h ((mul_le_iff_le_one_right P.pos).1 (l.trans ((Disc.norm_le_iff m'').1 c a)))
  rw [← Real.rpow_pow_comm s0.le] at a1 ⊢
  have t0 := Real.rpow_pos_of_pos s0 (deg a)
  have a4 : s ^ deg a ≤ ‖π‖ / 2 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    ((le_mul_of_one_le_left (by positivity) (le_of_not_ge h)).trans (a1.trans e))
  nlinarith [mul_le_mul_of_nonneg_right a3 t0.le, mul_le_mul_of_nonneg_left a4 (mul_nonneg (norm_nonneg (D.coeff f a)) t0.le)]

theorem Par.exists_exp (P : Par π Q) (hF : IsClosed (F : Set ℂ_[p])) (πF : π ∈ F) (iF : π⁻¹ ∈ F) (ho : D.rad o = 0)
    (fr : ∀ g ∈ D.holIn (F ⊓ padicComplexIntegers₄ p), ∀ x, ‖g (φ x) - g x ^ Q‖ ≤ ‖π‖) (hq : q ∈ D.holIn F) (q0 : q o = 0) (e : ∀ x, q (φ x) = π * q x) :
    ∃ Z ∈ D.holIn (F ⊓ padicComplexIntegers₄ p), Z o = 0 ∧ ∀ x, lg π Q (Z x) = q x := by
  have π0 := P.pos
  have π1 := P.lt
  obtain ⟨ρ, h0, h1, b⟩ := exists_rad ((tendsto_origin ho (mem_hol hq)).norm.eventually_le_const (u := (‖π‖ / 2) ^ 2) (by rw [q0, norm_zero]; positivity))
  let I (ε : ℝ) (g : X → ℂ_[p]) := g ∈ D.holIn (F ⊓ padicComplexIntegers₄ p) ∧ ∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ‖π‖ / 2 ∧ ‖q x - lg π Q (g x)‖ ≤ ε
  have oρ := ho.trans_le h0.le
  have lip {z w} (w1 : ‖w‖ < 1) (h : ‖z - w‖ ≤ ‖π‖) : ‖lg π Q z - lg π Q w‖ ≤ ‖z - w‖ := by
    simpa using add_le' ((P.near (z := z) le_rfl w1 w1.le (by simpa)).trans (one_mul _).le) le_rfl
  have step (ε g) (e0 : 0 ≤ ε) (e1 : ε ≤ (‖π‖ / 2) ^ 2) (i : I ε g) : ∃ h, I (ε / 2) (g + h) ∧ h ∈ D.int ∧ ∀ x, D.rad x ≤ ρ → ‖h x‖ ≤ ε := by
    have g1 := lt_one (o := o) (holIn_mono inf_le_right i.1) (by linarith [(i.2 o oρ).1])
    obtain ⟨h, m, l⟩ := P.int_part hφ hF (sub_mem hq (P.lubinTateLog_mem_holIn πF iF i.1 (g1 o))) h0 h1 e0 e1 (fun x l => (i.2 x l).2) fun x => by
      have : ‖g (φ x) - ff π Q (g x)‖ ≤ ‖π‖ := by
        rw [ff, sub_add_eq_sub_sub_swap]; exact sub_le' (fr g i.1 x) ((norm_mul_le_of_le le_rfl (g1 x).le).trans (mul_one _).le)
      refine (congrArg norm ?_).trans_le ((lip (w := ff π Q (g x)) (P.iter_lt (g1 x) 1) this).trans this)
      simp only [Pi.sub_apply, e, P.lubinTateLog_ff_eq_mul (g1 x)]; ring
    have hb (x) (hx : D.rad x ≤ ρ) : ‖h x‖ ≤ ε := by simpa using sub_le' (i.2 x hx).2 ((l x hx).trans (by linarith))
    refine ⟨h, ⟨add_mem i.1 m, fun x hx => ?_⟩, holIn_mono inf_le_right m, hb⟩
    have s : ‖h x‖ ≤ ‖π‖ / 2 := by nlinarith [hb x hx]
    have n := P.near (r := 2⁻¹) (z := g x + h x) (by norm_num) (g1 x) (by linarith [(i.2 x hx).1])
    rw [add_sub_cancel_left] at n
    refine ⟨add_le' (i.2 x hx).1 s, ?_⟩
    simpa using sub_le' (l x hx) ((n s).trans (by linarith [hb x hx]))
  choose! h step using step
  let E (n : ℕ) := (‖π‖ / 2) ^ 2 / 2 ^ n
  have tE : Tendsto E atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨g, g0, gs⟩ : ∃ g : ℕ → X → ℂ_[p], g 0 = 0 ∧ ∀ n, g (n + 1) = g n + h (E n) (g n) :=
    ⟨fun n => n.rec 0 fun n g => g + h (E n) g, rfl, fun _ => rfl⟩
  have step (n) := step (E n) (g n) (by positivity) (div_le_self (by positivity) (one_le_pow₀ one_le_two))
  have i (n) : I (E n) (g n) := by
    induction n with
    | zero => rw [g0]; exact ⟨zero_mem _, fun x l => ⟨by simp; positivity, by simpa [E] using b x l⟩⟩
    | succ n ih => rw [gs, show E (n + 1) = E n / 2 by simp only [E]; ring]; exact (step n ih).1
  obtain ⟨Z, u⟩ : ∃ Z, ∀ r < 1, TendstoUniformlyOn g Z atTop {x | D.rad x ≤ r} := ⟨_, fun r l => ulim fun ε e =>
    let ⟨δ, d, k⟩ := three_circles (D := D) h0 h1 l e
    (tE.eventually_le_const d).mono fun n l => by simpa [gs] using k _ (step n (i n)).2.1 fun x hx => ((step n (i n)).2.2 x hx).trans l⟩
  have m := mem_holIn_of_tendstoUniformlyOn (fun n => (i n).1) u
  have s (x) (hx : D.rad x ≤ ρ) : ‖Z x‖ ≤ ‖π‖ / 2 := le_of_tendsto' ((u ρ h1).tendsto_at hx).norm fun n => ((i n).2 x hx).1
  have k : ∀ x, lg π Q (Z x) = q x := identity (mem_hol (P.lubinTateLog_mem_holIn (o := o) πF iF m (by linarith [s o oρ]))) (mem_hol hq) h0 h1 fun x hx => by
    have t := tendsto_iff_norm_sub_tendsto_zero.1 ((u ρ h1).tendsto_at hx)
    exact tendsto_nhds_unique (f := fun n => lg π Q (g n x))
      (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ((t.eventually_le_const π0).mono fun n => lip (by linarith [s x hx])) t))
      (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (norm_sub_rev _ _).trans_le ((i n).2 x hx).2) tE))
  exact ⟨Z, m, P.inj (s o oρ) (by simp; positivity) (by simp [k, q0]), k⟩

end ArtinSoluble.C.Rec.Leg.Dwork₂

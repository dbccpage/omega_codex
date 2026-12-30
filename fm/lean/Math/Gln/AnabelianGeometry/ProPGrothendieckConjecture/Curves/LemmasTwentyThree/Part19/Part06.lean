import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  {L L' : IntermediateField (Qb p) F} {s ω a b g : F} {ρ : ℝ} (sm : IsSmoothWithCoordinate v D L s)
theorem mul_logDeriv_mul (a0 : a ≠ 0) (b0 : b ≠ 0) (c : F) : c * D (a * b) / (a * b) = c * D a / a + c * D b / b := by rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; ring
include cv
theorem abv_prime_eq_inv_pos_lt_one : v p = (p : ℝ)⁻¹ ∧ 0 < v p ∧ v p < 1 := by
  rw [s0_nat cv, Padic.norm_p]; exact ⟨rfl, inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)⟩
include na
theorem cl_r1 (h : v (g ^ p - 1) < 1) : v (g - 1) < 1 := by
  have g1 : v g = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (by rw [← v.map_pow]; exact HasSameResidue.one na ⟨by simp, h⟩ v.map_one)
  have := (cg_fr na (abv_prime_eq_inv_pos_lt_one cv).2.2 (a := g - 1) (b := 1) (by rw [sub_eq_add_neg]; exact st_le na g1.le (by simp)) (by simp) 1).2
  rw [sub_add_cancel, pow_one, one_pow] at this
  exact (pow_lt_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (by rw [← v.map_pow]; simpa using K.absoluteValue_sub_lt_of_lt₂ na h this)
include sm
theorem abv_prime_mul_logDeriv_lt (m : g ∈ L) (g0 : g ≠ 0) (h : v p < ρ ∨ v p ≤ ρ ∧ v (g - 1) < 1) : v (p * D g / g) < ρ * v (D s) := by
  have s0 := v.pos sm.2.2.2.1
  rw [mul_div_assoc, v.map_mul, map_div₀]
  rcases h with h | ⟨h, k⟩
  · exact (mul_le_mul_of_nonneg_left ((div_le_iff₀' (v.pos g0)).2 (sm.2.2.2.2 g m).2) (v.nonneg _)).trans_lt (mul_lt_mul_of_pos_right h s0)
  · have := (sm.2.2.2.2 _ (sub_mem m (one_mem _))).2
    rw [map_sub, D.map_one_eq_zero, sub_zero] at this
    rw [HasSameResidue.one na ⟨by simp, k⟩ v.map_one, div_one]
    exact mul_lt_mul' h (this.trans_lt (mul_lt_of_lt_one_left s0 k)) (v.nonneg _) ((abv_prime_eq_inv_pos_lt_one cv).2.1.trans_le h)
theorem exists_unit_root_same_logDeriv_leadingTerm (o : p ≠ 2) {θ : Qb p} (z : IsPrimitiveRoot θ p) (pz : v p = ‖θ - 1‖ ^ (p - 1)) (sm' : IsSmoothWithCoordinate v D L' s) (le : L' ≤ L) {Y h : F} (m : h ∈ L) (h0 : h ≠ 0) (y : (Y * h) ^ p ∈ L') (r : v p ≤ ρ) (r1 : ρ < 1) (a : v (Y ^ p - 1) ≤ ρ) (b : v (p * D Y / Y) = ρ * v (D s)) :
    ∃ g ∈ L', g ≠ 0 ∧ v (Y * h / g) = 1 ∧ v ((Y * h / g) ^ p - 1) ≤ ρ ∧ HasSameLeadingTerm₂ v (p * D (Y * h / g) / (Y * h / g)) (p * D Y / Y) := by
  have Y1 := cl_r1 na cv (a.trans_lt r1)
  have Y2 := HasSameResidue.one na ⟨by simp, Y1⟩ v.map_one
  have Y0 : Y ≠ 0 := v.pos_iff.1 (Y2 ▸ one_pos)
  obtain ⟨g, mg, G, mG, η, e, G1, c⟩ := kummerNormalForm_of s0_holds p F v D L' o na cv s θ sm' z _ y (pow_ne_zero _ (mul_ne_zero Y0 h0))
  have g0 : g ≠ 0 := fun q => pow_ne_zero p (mul_ne_zero Y0 h0) (by rw [e, q, zero_pow hp.out.ne_zero, zero_mul])
  replace e : (Y * (h / g)) ^ p = 1 + η ^ p • G := by rw [← mul_div_assoc, div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  refine ⟨g, mg, g0, ?_⟩
  rw [mul_div_assoc]
  have k := div_mem m (le mg)
  have k0 := div_ne_zero h0 g0
  generalize h / g = k' at e k k0
  have l : ‖η‖ ^ p ≤ ρ := not_lt.1 fun l => by
    rcases c with rfl | ⟨-, c1, c⟩
    · exact l.not_ge (((pow_le_pow_of_le_one (norm_nonneg _) (norm_sub_one_pos_and_lt_one z).2.le (Nat.sub_le p 1)).trans_eq pz.symm).trans r)
    have u := et_alt na (b.trans_lt (mul_lt_mul_of_pos_right l (v.pos sm.2.2.2.1))) (abv_prime_mul_logDeriv_lt na cv sm k k0 (.inl (r.trans_lt l)))
    have n := mul_ne_zero Y0 k0
    have w := congrArg v (derivation_pow_eq_mul_logDeriv (D := D) n p)
    rw [v.map_mul, e, map_add, D.map_one_eq_zero, zero_add, D.map_smul, abv_smul_eq_norm_mul cv, norm_pow, (((s0_holds p F v D L' o na cv s sm').2 G mG).2.1 G1).1 c, mul_logDeriv_mul Y0 k0] at w
    exact u.not_ge (w.trans_le (mul_le_of_le_one_left (v.nonneg _) (st_le na (by simp) (by rw [abv_smul_eq_norm_mul cv, norm_pow]; exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) c1) (v.nonneg _) G1))))
  have q : v ((Y * k') ^ p - 1) ≤ ρ := by rw [e, add_sub_cancel_left, abv_smul_eq_norm_mul cv, norm_pow]; exact (mul_le_of_le_one_right (by positivity) G1).trans l
  have q1 := cl_r1 na cv (q.trans_lt r1)
  refine ⟨HasSameResidue.one na ⟨by simp, q1⟩ v.map_one, q, ?_⟩
  rw [HasSameLeadingTerm₂, mul_logDeriv_mul Y0 k0, add_sub_cancel_left, b]
  exact abv_prime_mul_logDeriv_lt na cv sm k k0 (.inr ⟨r, by have := K.absoluteValue_sub_lt_of_lt₂ na q1 Y1; rwa [sub_sub_sub_cancel_right, ← mul_sub_one, v.map_mul, Y2, one_mul] at this⟩)
variable (mω : ω ∈ L) (vω : v ω = v (D s))
include mω vω
omit na cv in
theorem cl_th (m : a ∈ L) (m' : b ∈ L) (h : HasSameResidue v a b) : D b / ω ∈ L ∧ HasSameResidue v (D a / ω) (D b / ω) := by
  have s0 := v.pos sm.2.2.2.1
  have k c (m : c ∈ L) : v (D c / ω) ≤ v c := by rw [map_div₀, vω, div_le_iff₀ s0]; exact (sm.2.2.2.2 c m).2
  exact ⟨div_mem (sm.2.2.2.2 b m').1 mω, (k b m').trans h.1, by rw [← sub_div, ← map_sub]; exact (k _ (sub_mem m m')).trans_lt h.2⟩
theorem iterate_difference_of_unit {σ : F ≃+* F} {ϖ : Qb p} (w0 : ϖ ≠ 0) (w1 : ‖ϖ‖ < 1) (li : ∀ (c : Qb p) a, σ (c • a) = c • σ a) (st : ∀ a ∈ L, σ a ∈ L) (fo : ∀ a ∈ L, v a ≤ 1 → HasSameResidue v (ϖ⁻¹ • (σ a - a)) (D a / ω)) (m : a ∈ L) (a1 : v a = 1) (n : ℕ) :
    ∃ G ∈ L, (fun y => σ y / y)^[n + 1] a = 1 + ϖ ^ (n + 1) • G ∧ (fun c => D c / ω)^[n] (D a / ω / a) ∈ L ∧ HasSameResidue v G ((fun c => D c / ω)^[n] (D a / ω / a)) := by
  have e {f G : F} (f0 : f ≠ 0) {c : Qb p} (q : σ f - f = c • (σ G - G)) : σ f / f = 1 + (c * ϖ) • (ϖ⁻¹ • (σ G - G) * f⁻¹) := by
    rw [← smul_mul_assoc, smul_smul, mul_inv_cancel_right₀ w0, ← q]; field_simp; ring
  have mm {f G : F} (f0 : f ∈ L) (G0 : G ∈ L) : ϖ⁻¹ • (σ G - G) * f⁻¹ ∈ L := mul_mem (SMulMemClass.smul_mem _ (sub_mem (st G G0) G0)) (inv_mem f0)
  induction n with
  | zero => exact ⟨_, mm m m, by simpa using e (v.pos_iff.1 (a1 ▸ one_pos)) (one_smul _ _).symm, div_mem (cl_th sm mω vω m m (HasSameResidue.rf a1.le)).1 m, (div_eq_mul_inv (D a / ω) a).symm ▸ (fo a m a1.le).mul na (HasSameResidue.rf (by simp [a1]))⟩
  | succ n ih =>
    obtain ⟨G, mG, q, mT, c⟩ := ih
    have u : HasSameResidue v (1 + ϖ ^ (n + 1) • G) 1 := ⟨by simp, by rw [add_sub_cancel_left, abv_smul_eq_norm_mul cv, norm_pow]; exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) w1 n.succ_ne_zero) (c.le na)⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ n (D a / ω / a), q]
    exact ⟨_, mm (add_mem (one_mem _) (SMulMemClass.smul_mem _ mG)) mG, pow_succ ϖ (n + 1) ▸ e (v.pos_iff.1 ((u.one na v.map_one).symm ▸ one_pos)) (by rw [map_add, map_one, li, smul_sub]; ring), (cl_th sm mω vω mG mT c).1,
      by simpa using ((fo G mG (c.le na)).tr na (cl_th sm mω vω mG mT c).2).mul na (u.inv na v.map_one)⟩
end ProPGrothendieck.CurveTowers.W

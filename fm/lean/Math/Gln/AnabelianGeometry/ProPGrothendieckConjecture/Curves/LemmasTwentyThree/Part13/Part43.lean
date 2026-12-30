import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup ProPGrothendieck.CurveTowers.T.K
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem val_pow_sub_pow_lt_pow {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} {r : ℝ} (h : v (a - b) < r) (k : v b ≤ r) {n : ℕ} : v (a ^ n - b ^ n) < r ^ n := by
  have r0 := (v.nonneg _).trans_lt h
  exact (absoluteValue_pow_sub_pow_le na (c := v (a - b) / r) (div_nonneg (v.nonneg _) r0.le) (absoluteValue_le_of_sub_le na h.le k) k (div_mul_cancel₀ _ r0.ne').ge n).trans_lt
    (mul_lt_of_lt_one_left (pow_pos r0 n) ((div_lt_one r0).2 h))
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {b c : ℝ} {θ : Qb p}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (t : IsPrimitiveRoot θ p) (c0 : 99 / 100 ≤ c) (c1 : c ≤ 1)
include vc t c0
theorem val_prime_eq_norm_sub_one_pow_and_lt : v p = ‖θ - 1‖ ^ (p - 1) ∧ v p < c * ‖θ - 1‖ := by
  have e : v p = ‖θ - 1‖ ^ (p - 1) := by rw [← map_natCast (algebraMap (Qb p) T.KK), vc, ProPGrothendieck.CurveTowers.C.norm_prime_eq_norm_primitiveRoot_sub_one_pow t]
  obtain ⟨t0, t1⟩ := norm_sub_one_pos_and_lt_one t
  have h := (absoluteValue_prime_pos_le_half vc).2
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 2 := ⟨p - 3, by have := hp.out.two_le; have := Y.odd; omega⟩
  refine ⟨e, ?_⟩
  rw [e, hk] at h ⊢
  rw [pow_succ]
  refine mul_lt_mul_of_pos_right (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_) t0
  rw [← pow_mul]
  exact ((pow_le_pow_of_le_one t0.le t1.le (by omega)).trans h).trans_lt (by nlinarith)
include na c1
theorem logDeriv_pow_sub_norm_lt_radicial_step {O : Subgroup Y.Q} {s y : T.KK} (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) {σ : T.KK ≃ₐ[fx (Qb p) T.af O] T.KK} (e : σ y = θ • y) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af O)
    (lo : c * ‖θ - 1‖ * v (D s) ≤ v (p * D y / y)) {L : IntermediateField (Qb p) T.KK} (hL : ∀ g ∈ fx (Qb p) T.af O, ∀ x, y = g * x → L = (fx (Qb p) T.af O)⟮x⟯.restrictScalars (Qb p))
    (b0 : 0 ≤ b) (bc : b < c) (mp : ∀ η G y z r, IsRadicialStep v D (fx _ T.af O) θ η G y z σ → v (D G) ^ 20 * ‖θ - 1‖ ^ 20 ≤ r ^ 20 * p →
      ∀ f ∈ (fx (Qb p) T.af O)⟮y⟯, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (b * r) ^ p) :
    ∃ w, IsSmoothWithCoordinate v D L w ∧ v p * v (D w) ≤ v (D s) ∧ ∀ ρ > 0, c * ρ ≤ v (p * D y / y) → c * v (p * D y / y) ≤ ρ → ∀ f ∈ L, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ ρ →
      v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) < v (p * D y / y) ^ (p - 1) * ρ := by
  have pp := hp.out
  obtain ⟨p0, -⟩ := absoluteValue_prime_pos_le_half vc
  obtain ⟨t0, t1⟩ := norm_sub_one_pos_and_lt_one t
  obtain ⟨pe, pl⟩ := val_prime_eq_norm_sub_one_pow_and_lt vc t c0
  have S0 := v.pos sm.2.2.2.1
  have pS := (mul_lt_mul_of_pos_right pl S0).trans_le lo
  obtain ⟨g, gL, G, Gm, η, e1, G1, o⟩ := kummerNormalForm_of s0_holds p _ v D _ Y.odd na vc s _ sm t _ h (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun a => pow_ne_zero p y0 (by rw [e1, a, zero_pow pp.ne_zero, zero_mul])
  obtain ⟨x, rfl⟩ : ∃ x, y = g * x := ⟨y / g, (mul_div_cancel₀ _ g0).symm⟩
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e1
  rw [map_mul, show σ g = g from σ.commutes ⟨g, gL⟩, ← mul_smul_comm, mul_right_inj' g0] at e
  have k : v (p * D x / x - p * D (g * x) / (g * x)) < v (p * D (g * x) / (g * x)) := by
    rw [mul_div_assoc, mul_div_assoc, derivation_mul_div_mul_eq_add D g0 (right_ne_zero_of_mul y0), mul_add, sub_add_cancel_right, v.map_neg, ← mul_add, ← derivation_mul_div_mul_eq_add D g0 (right_ne_zero_of_mul y0), ← mul_div_assoc _ (D (g * x))]
    exact ((abv_mul_logDeriv_le_abv_mul_deriv sm gL p).trans_eq (map_mul _ _ _)).trans_lt pS
  generalize p * D (g * x) / (g * x) = ξ at k lo pS ⊢
  have kx := abv_eq_of_abv_sub_lt₂ na k
  have GS : v (D G) ≤ v (D s) := (sm.2.2.2.2 G Gm).2.trans (mul_le_of_le_one_left (v.nonneg _) G1)
  obtain ⟨o1, o2, o3⟩ := o.resolve_left fun a => by
    subst a
    have x1 : v (x ^ p) = 1 := g2_one na (by
      rw [e1, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) G1).trans_lt (pow_lt_one₀ t0.le t1 pp.ne_zero)) v.map_one
    rw [← m2_dp D x pp.ne_zero, map_div₀, x1, div_one, e1, map_add, D.map_one_eq_zero, zero_add, D.map_smul, abv_smul_eq_norm_mul vc, norm_pow] at kx
    refine pS.not_ge (kx.ge.trans (mul_le_mul ?_ GS (v.nonneg _) p0.le))
    exact pe ▸ pow_le_pow_of_le_one t0.le t1.le (Nat.sub_le _ _)
  have η0 := t0.trans o1
  have sp : IsRadicialStep v D (fx _ T.af O) θ η G x (η⁻¹ • (x - 1)) σ := ⟨t, o1, o2, ((s0_holds p _ v D _ Y.odd na vc s sm).2 G Gm).2.2 o3, e1, by simp [norm_pos_iff.1 η0], e⟩
  obtain ⟨a1, -, a2, -⟩ := st_of s0_holds p _ v D _ Y.odd na vc θ η G x _ σ L _ sp (hL g gL x rfl) rfl
  refine ⟨_, a1, le_trans (mul_le_mul_of_nonneg_right (le_div_self p0.le (pow_pos η0 _) (pow_le_one₀ η0.le o2)) (v.nonneg _)) (a2.ge.trans GS), fun ρ ρ0 l1 l2 f m n hn nr => ?_⟩
  have R0 := (mul_pos p0 S0).trans pS
  have c2 : 0 < c := by linarith
  have r0 := lt_max_of_lt_left (c := ρ) R0
  have m1 : c * max (v ξ) ρ ≤ v ξ := by rw [mul_max_of_nonneg _ _ c2.le]; exact max_le (mul_le_of_le_one_left R0.le c1) l1
  have m2 : c * max (v ξ) ρ ≤ ρ := by rw [mul_max_of_nonneg _ _ c2.le]; exact max_le l2 (mul_le_of_le_one_left ρ0.le c1)
  have M := mp η G x _ (max (v ξ) ρ) sp (by
    have a : c * (v (D G) * ‖θ - 1‖) ≤ max (v ξ) ρ := le_max_of_le_left (le_trans (by rw [mul_comm (v _), mul_assoc]; gcongr) lo)
    have a' := pow_le_pow_left₀ (by positivity) a 20
    have q : (1 : ℝ) ≤ c ^ 20 * p := le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) c0 20) (Nat.ofNat_le_cast.2 pp.two_le) (by norm_num) (by positivity))
    rw [← mul_pow]
    calc _ ≤ (v (D G) * ‖θ - 1‖) ^ 20 * (c ^ 20 * p) := le_mul_of_one_le_right (by positivity) q
      _ = (c * (v (D G) * ‖θ - 1‖)) ^ 20 * p := by ring
      _ ≤ _ := by gcongr) f ((hL g gL x rfl).le m) n hn (le_max_of_le_right nr) (le_max_of_le_left kx.le)
  rw [← sub_add_sub_cancel _ ((p * D x / x) ^ (p - 1) * (D n / n)), ← sub_mul]
  refine et_alt na (M.trans_lt ((pow_lt_pow_left₀ (mul_lt_mul_of_pos_right bc r0) (by positivity) pp.ne_zero).trans_le ?_)) ?_
  · rw [← pow_sub_one_mul pp.ne_zero (c * _)]
    gcongr
  · rw [map_mul]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (val_pow_sub_pow_lt_pow na k le_rfl) nr (v.nonneg _) ρ0
end ProPGrothendieck.CurveTowers.W

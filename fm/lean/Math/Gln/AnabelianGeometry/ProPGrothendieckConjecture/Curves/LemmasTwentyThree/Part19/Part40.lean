import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff isOpen_Lk)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
section
variable {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {J : Finset Y.Q}
theorem conj_cusp_mem_Kf_of_not_Kp {B : Subgroup Y.Q} {i q x} (m : q * S.c i x * q⁻¹ ∈ B) (n : ¬ CuspIsIndexedIn S B J i q) : q * S.c i x * q⁻¹ ∈ Kf S B J 0 := le_topologicalClosure _ (subset_closure ⟨m, i, q, x, n, by simp⟩)
theorem Kl_Kf_of_trivial_on_conj_cusps {B : OpenSubgroup Y.Q} {e : B.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous e) (h : ∀ (d : B.toSubgroup) i q x, ¬ CuspIsIndexedIn S B J i q → d = q * S.c i x * q⁻¹ → e d = 1) : ClassKillsSubgroup (Kf S B J 0) e :=
  have : Kf S B J 0 ≤ e.ker.map B.toSubgroup.subtype := topologicalClosure_minimal _ ((closure_le _).2 fun d ⟨m, i, q, x, n, o⟩ => ⟨⟨d, m⟩, h _ i q x n (by simpa using o), rfl⟩) (B.isClosed.isClosedMap_subtype_val _ (isClosed_eq c continuous_const))
  ⟨this.trans (map_subtype_le _), c, fun _ m => (mem_map_iff_mem (subtype_injective _)).1 (this m)⟩
theorem conj_cusp_ofAdd_mul_mem {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) {i q y} (m : q * S.c i (ofAdd y) * q⁻¹ ∈ H) (w) : q * S.c i (ofAdd (w * y)) * q⁻¹ ∈ H := PadicInt.denseRange_intCast.induction_on (p := fun a => q * S.c i (ofAdd (a * y)) * q⁻¹ ∈ H) w
  (c.preimage (by fun_prop)) fun k => by rw [← zsmul_eq_mul, ofAdd_zsmul, map_zpow, ← conj_zpow]; exact zpow_mem m k
theorem map_conj_cusp_eq_one_of_Re {t : Y.Q →* Y.Q} (re : RetractsOnUnramifiedPart S t) (i q x) : t (q * S.c i x * q⁻¹) = 1 := by simpa using conj_cusp_ofAdd_mul_mem (H := t.ker) (isClosed_eq re.2.1.1 continuous_const) (re.2.2.1 i q) x.toAdd
variable {B : Subgroup Y.Q} {e : B →* Multiplicative ℤ_[p]}
theorem mem_Lk_one_iff_toZMod_eq_zero (d : B) : d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ↔ PadicInt.toZMod (e d).toAdd = 0 := (mem_map_iff_mem (subtype_injective _)).trans (by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, pow_one]; rfl)
theorem exists_mul_pow_inv_mem_of_isUnit {d : B} (u : IsUnit (e d).toAdd) (b : B) : ∃ n : ℕ, b.1 * (d.1 ^ n)⁻¹ ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 := ⟨(PadicInt.toZMod (e b).toAdd / PadicInt.toZMod (e d).toAdd).val, (mem_Lk_one_iff_toZMod_eq_zero (b * (d ^ _)⁻¹)).2 (by simp [(u.map PadicInt.toZMod).ne_zero])⟩
theorem Kp_Lk_one_of_Rz (h : HasUnitResiduesAt S J e) {i q} (k : CuspIsIndexedIn S B J i q) : CuspIsIndexedIn S (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) J i q := by
  obtain ⟨a, z, m, u, o, b, rfl⟩ := k
  obtain ⟨d, x, f, g⟩ := h.2 z m
  obtain ⟨n, w⟩ := exists_mul_pow_inv_mem_of_isUnit g ⟨u, o⟩
  exact ⟨a, z, m, _, w, x ^ n * b, by rw [f, conj_pow]; simp [mul_assoc]⟩
end
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include na cv
theorem exists_kummerRoot_normalForm (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : OpenSubgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]} {s ξ} {ρ : ℝ} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) (l : IsLeadApproximation T v D ζ e ξ (v ξ)) (h : v ξ = ρ * v (D s)) (lo : ‖ζ 1 - 1‖ < ρ) :
    ∃ y, Km T ζ e 1 y ∧ v y = 1 ∧ v (y ^ p - 1) ≤ ρ ∧ IsLeadApproximation T v D ζ e (p * D y / y) (v (p * D y / y)) ∧ HasSameLeadingTerm₂ v (p * D y / y) ξ := by
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have ⟨π0, π1⟩ := norm_sub_one_pos_and_lt_one z1
  have s0 := v.pos sm.2.2.2.1
  have fx1 : ∀ {y}, Km T ζ e 1 y → y ^ p ∈ fx (Qb p) T.af O := fun k => (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, _root_.smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]
  obtain ⟨w, k⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 1
  obtain ⟨g, m, G, mG, η, f, G1, c⟩ := kummerNormalForm_of s0_holds p _ v D _ Y.odd na cv s _ sm z1 _ (fx1 k) (pow_ne_zero p k.1)
  have g0 : g ≠ 0 := fun o => pow_ne_zero p k.1 (by rw [f, o, zero_pow hp.1.ne_zero, zero_mul])
  obtain ⟨y, k, f⟩ : ∃ y, Km T ζ e 1 y ∧ y ^ p = 1 + η ^ p • G := ⟨w / g, ⟨div_ne_zero k.1 g0, fun d => by rw [map_div₀, k.2, (tower_mem_fixedField_iff T _ _).1 m d d.2, smul_div_assoc]⟩, by rw [div_pow, f, mul_div_cancel_left₀ _ (pow_ne_zero p g0)]⟩
  have vp : v (p ^ 1 * D s) < v ξ := by
    obtain ⟨κ, a, b, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na cv z1
    replace a := congrArg v a
    rw [abv_smul_eq_norm_mul cv, abv_smul_eq_norm_mul cv, b, mul_one, norm_pow, ← mul_pow_sub_one hp.1.ne_zero] at a
    rw [pow_one, map_mul, h, mul_left_cancel₀ π0.ne' a]
    exact mul_lt_mul_of_pos_right ((pow_le_of_le_one π0.le π1.le (Nat.sub_ne_zero_of_lt hp.1.one_lt)).trans_lt lo) s0
  have r : HasSameLeadingTerm₂ v (p * D y / y) ξ := by simpa only [pow_one, HasSameLeadingTerm₂] using abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm l k vp
  have b : v (y ^ p - 1) ≤ ‖η‖ ^ p := by rw [f, add_sub_cancel_left, abv_smul_eq_norm_mul cv, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
  suffices v (y ^ p) = 1 ∧ ‖η‖ ^ p ≤ ρ from ⟨y, k, (pow_eq_one_iff_of_nonneg (v.nonneg y) hp.1.ne_zero).1 (v.map_pow _ _ ▸ this.1), b.trans this.2,
    by simpa only [pow_one] using ((K.lu_holds₂ p Y T v D ζ O s na cv z sm).2.2.2 e 1 l.1).2 _ y k (vp.trans_eq (r.eq na).symm), r⟩
  obtain rfl | ⟨-, c, d⟩ := c
  · exact ⟨g2_one na (b.trans_lt (pow_lt_one₀ π0.le π1 hp.1.ne_zero)) v.map_one, ((pow_le_of_le_one π0.le π1.le hp.1.ne_zero).trans_lt lo).le⟩
  have y1 : v (y ^ p) ≤ 1 := K.absoluteValue_le_of_sub_le na (b.trans (pow_le_one₀ (norm_nonneg _) c)) v.map_one.le
  have r1 : ρ ≤ 1 := le_of_mul_le_mul_right (by rw [← h, ← r.eq na, one_mul]; exact K.absoluteValue_logDeriv_le_of_pow_mem sm hp.1.ne_zero (fx1 k)) s0
  have : ‖η‖ ^ p = ρ * v (y ^ p) := mul_right_cancel₀ s0.ne' (by
    rw [mul_right_comm, ← h, ← r.eq na, ← K.m2_dp D y hp.1.ne_zero, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero p k.1), f, map_add, D.map_one_eq_zero, zero_add, D.map_smul, abv_smul_eq_norm_mul cv, norm_pow,
      (((s0_holds p _ v D _ Y.odd na cv s sm).2 G mG).2.1 G1).1 d])
  have r0 := (π0.trans lo).le
  exact ⟨y1.eq_of_not_lt fun o => o.ne (g2_one na (b.trans_lt (this.trans_lt (mul_lt_one_of_nonneg_of_lt_one_right r1 (v.nonneg _) o))) v.map_one), this.trans_le (mul_le_of_le_one_right r0 y1)⟩
theorem Mo_succ_of_step {L W x a b ξ C m n} (pt : IsSpecialFibrePoint₂ p v W.W) (x1 : v x = 1) (x2 : v (D x) = 1) (h : HasSameLeadingTerm₂ v ((p * a) ^ p) (ξ ^ (p - 1) * b)) (k : HasPowerOrderAt T v D L W x ξ C m) (l : HasPowerOrderAt T v D L W x b C n) {N} (e : N = (p - 1 : ℕ) * m + n) : HasPowerOrderAt T v D L W x a (C + 1) N := by
  have u : ∀ (κ : Qb p) h (n : ℤ) (C : ℕ), W.valuation (h - 1) < 1 → v (κ • (h * x ^ n * D x ^ p ^ C)) = ‖κ‖ := fun κ h n C o => by
    have w : W.valuation h = 1 := by simpa using W.valuation.map_one_add_of_lt o
    have := pt.1 h⁻¹ ((W.W.valuation_le_one_iff _).1 (by simp [w]))
    rw [map_inv₀, inv_le_one₀ (v.pos fun o => by simp [o] at w)] at this
    simp [abv_smul_eq_norm_mul cv, x1, x2, le_antisymm (pt.1 h ((W.W.valuation_le_one_iff _).1 w.le)) this]
  have w : ∀ {f g}, W.valuation (f - 1) < 1 → W.valuation (g - 1) < 1 → W.valuation (f * g - 1) < 1 := fun {f g} a b => by
    rw [show f * g - 1 = (f - 1) * (g - 1) + (f - 1 + (g - 1)) by ring]
    exact W.valuation.map_add_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le a b.le)) (W.valuation.map_add_lt a b)
  obtain ⟨⟨κ, f, f1, f2, k⟩, κ', g, g1, g2, l⟩ := And.intro k l
  have o := w (f := f ^ (p - 1)) ((p - 1).rec (by simp) fun i q => pow_succ f i ▸ w q f2) g2
  have p0 : (p : T.KK) ≠ 0 := v.pos_iff.1 (K.absoluteValue_prime_pos_le_half cv).1
  have := (HasSameLeadingTerm₂.rf (inv_ne_zero (pow_ne_zero (p ^ (C + 1)) p0))).mul na ((h.pow na (p ^ C)).tr na (by
    rw [mul_pow, pow_right_comm]; exact (HasSameLeadingTerm₂.pow na (k.trans_eq (u _ _ _ _ f2).symm) _).mul na (l.trans_eq (u _ _ _ _ g2).symm)))
  refine ⟨((p : Qb p) ^ p ^ (C + 1))⁻¹ * (κ ^ (p - 1) * κ'), _, mul_mem (pow_mem f1 _) g1, o, LT.lt.trans_eq ?_ (u _ _ N (C + 1) o)⟩
  show HasSameLeadingTerm₂ v _ _
  convert this using 1
  · rw [← pow_mul, ← pow_succ', mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ p0)]
  · rw [e, zpow_add₀ (v.pos_iff.1 (x1 ▸ one_pos)), zpow_mul', zpow_natCast, show D x ^ p ^ (C + 1) = (D x ^ p ^ C) ^ (p - 1) * D x ^ p ^ C by rw [← pow_succ, Nat.sub_add_cancel hp.1.one_le, ← pow_mul, ← pow_succ]]
    simp only [Algebra.smul_def, map_mul, map_inv₀, map_pow, map_natCast]
    ring
end ProPGrothendieck.CurveTowers.W

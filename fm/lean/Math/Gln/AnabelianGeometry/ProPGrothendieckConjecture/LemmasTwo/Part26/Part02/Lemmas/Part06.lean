import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open ProPGrothendieck.CurveTowers.O (eq_Z eq_d1)
open AbsoluteGrothendieck.L0 (Qb)
theorem abv_pow_sub_pow_lt_one₂ {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {x y : F} (b : v y ≤ 1) (h : v (x - y) < 1) (k : ℕ) : v (x ^ k - y ^ k) < 1 := by
  have a : v x ≤ 1 := sub_add_cancel x y ▸ (na _ _).trans (max_le h.le b)
  induction k with
  | zero => simp
  | succ k i =>
    rw [show _ - _ = (x ^ k - y ^ k) * x + (x - y) * y ^ k by ring]
    exact (na _ _).trans_lt (max_lt (by rw [map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) a).trans_lt i) (by rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) b)).trans_lt h))
theorem absoluteValue_p_eq_inv {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) : v p = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
variable {p : ℕ} [hp : Fact p.Prime] {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {X : T.KK} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
  (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) X) (dx : D X = 1)
include na vc hζ sm dx
theorem leafData_of_abv_pow_sub_lt_norm (iso : ∀ d a, v (T.af d a) = v a) (inn : ∀ d, d ∈ CurveTowers.T.L.LocalGroupSubset T v) {y} {τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]} (c : Continuous τ) {ϱ : Qb p}
    (r1 : ‖ϱ‖ < 1) (r2 : (p : ℝ)⁻¹ < ‖ϱ‖) (ky : CurveTowers.T.L.Km T ζ τ 1 y) (h : v (y ^ p ^ 1 - 1 - ϱ • X) < ‖ϱ‖) : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ τ (algebraMap _ _ ϱ) ‖ϱ‖ := by
  refine ⟨c, ((CurveTowers.T.L.localKummerFormExists_holds p Y T v D X ζ ⊤ na vc sm dx iso inn hζ τ X 1 c sm).2 ‖ϱ‖ y ky (by rwa [dx, mul_one, pow_one, absoluteValue_p_eq_inv vc])).2.mono fun n o z kz => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ 1 * D y / y)]
  refine (na _ _).trans_lt (max_lt (o z kz) ?_)
  have f : y ^ p ^ 1 ∈ fx (Qb p) T.af ⊤ := (section12_lemma19 T _ _).2 fun d m => by rw [map_pow, ky.2 ⟨d, m⟩, smul_pow, pow_right_comm, (hζ 1).1.pow_eq_one, one_pow, one_smul]
  have d1 := (sm.2.2.2.2 _ (sub_mem (sub_mem f (one_mem _)) (IntermediateField.smul_mem _ sm.1.1 (x := ϱ)))).2
  rw [dx, map_one, mul_one] at d1
  have f1 : v (y ^ p ^ 1 - 1) < 1 := by
    rw [← sub_add_cancel (y ^ p ^ 1 - 1) (ϱ • X)]
    exact (na _ _).trans_lt (max_lt (h.trans r1) (by rw [Algebra.smul_def, map_mul, vc]; exact (mul_le_of_le_one_right (norm_nonneg _) sm.1.2.1).trans_lt r1))
  have f2 : v (y ^ p ^ 1) = 1 := g2_one na f1 v.map_one
  have y0 := ky.1
  have e : (p : T.KK) ^ 1 * D y / y - algebraMap _ _ ϱ = (D (y ^ p ^ 1 - 1 - ϱ • X) + -(algebraMap _ _ ϱ * (y ^ p ^ 1 - 1))) / y ^ p ^ 1 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 hp.out.pos
    rw [map_sub, map_sub, D.map_smul, dx, D.map_one_eq_zero, D.leibniz_pow, Algebra.smul_def ϱ, pow_one, pow_one]
    generalize algebraMap (Qb p) T.KK ϱ = w
    have : y ^ p = y ^ (p - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [this]
    field_simp
    ring
  rw [e, map_div₀, f2, div_one]
  exact (na _ _).trans_lt (max_lt (d1.trans_lt h) (by rw [v.map_neg, map_mul, vc]; exact mul_lt_of_lt_one_right ((inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).trans r2) f1))
theorem hy_comap_comp {N φ c} {b c₀ ω : Qb p} {n A C H E} (nm : ActsOnGroupBy T v N φ c) (b0 : b ≠ 0) (fb : φ (b • X) = b • X) (fc : v (φ (algebraMap _ _ (c₀ / b)) - algebraMap _ _ (c₀ / b)) < ‖c₀ / b‖) (o1 : ‖ω‖ = 1) (fo : φ (algebraMap _ _ ω) = algebraMap _ _ ω)
    (fx' : v (φ X - ω • X) < 1) (h : LeadingTermHasZeroOfOrder T v D ζ X c₀ 1 n A C H E) : LeadingTermHasZeroOfOrder T v D ζ X c₀ ω n A C (H.comap c.toMonoidHom) (E ∘ c) := by
  obtain ⟨cc, hc, ab, ru, -, g, cs⟩ := nm
  obtain ⟨h1, h2, h3, ξ, ⟨e, e1, e2, e3⟩, h4⟩ := h
  have cm : ∀ d a, T.af (c d) (φ a) = φ (T.af d a) := fun d a => (RingEquiv.congr_fun (hc d) a).symm
  have d1 := eq_d1 (tower_isAlgebraic_adjoin_transcendental T (transcendental_chart_coordinate na vc sm.1)) dx (⟨fun a => by simp only [section12_lemma24, c.surjective.forall (p := fun d => T.af d (φ a) = φ a), cm, φ.injective.eq_iff], ab, cs, isom_bar g⟩ : eq_Z v (fx (Qb p) T.af ⊤) φ g.toRingEquiv)
  have w := d1 (b • X)
  rw [fb, D.map_smul, dx, ← Algebra.algebraMap_eq_smul_one] at w
  obtain ⟨a, rfl⟩ : ∃ a, c₀ = a * b := ⟨_, (div_mul_cancel₀ _ b0).symm⟩
  rw [mul_div_cancel_right₀ _ b0, ← vc] at fc
  have w1 : v (D (φ X)) = 1 := mul_right_cancel₀ (norm_ne_zero_iff.2 b0) (by simpa [ab, vc] using (congrArg v w).symm)
  have a0 : φ (algebraMap _ _ a) ≠ 0 := fun o => by simp [o] at fc
  have u : v (algebraMap _ _ a / φ (algebraMap _ _ a) - 1) < 1 := by rwa [div_sub_one a0, map_div₀, div_lt_one (v.pos a0), v.map_sub, ab]
  have x1 : v (X ^ n - 1) ≤ 1 := sub_eq_add_neg (X ^ n) 1 ▸ (na _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) sm.1.2.1) (by simp))
  rw [inv_one, one_smul] at h4
  have x2 : v (ξ ^ p ^ C) ≤ 1 := sub_add_cancel (ξ ^ p ^ C) _ ▸ (na _ _).trans (max_le h4.le (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) x1))
  refine ⟨h1, h2, h3, φ.symm (algebraMap _ _ a / φ (algebraMap _ _ a) * ξ), ⟨e.comp (c.toMonoidHom.subgroupComap H), fun d => e1 _, e2.comp ((cc.comp continuous_subtype_val).subtype_mk _), e3.mono fun k f y ⟨y0, y1⟩ => ?_⟩, ?_⟩
  · have := f (φ y) ⟨by simpa using y0, fun ⟨d, m⟩ => by
      obtain ⟨d, rfl⟩ := c.surjective d
      rw [cm, y1 ⟨d, m⟩, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, ru _ k (by rw [← map_pow, (hζ k).1.pow_eq_one, map_one]), map_pow]; rfl⟩
    rw [← ab, ← one_mul (v _), ← w1, ← map_mul]
    refine (congrArg v ?_).trans_lt this
    simp only [d1 y, dx, Algebra.smul_def, map_sub, map_mul, map_div₀ φ, map_pow, map_natCast, φ.apply_symm_apply, mul_one]
    linear_combination (algebraMap _ _ a * ξ) * w - D (φ X) * φ (algebraMap _ _ b) * ξ * mul_div_cancel₀ (algebraMap _ _ a) a0
  rw [← ab, map_sub, map_pow, φ.apply_symm_apply, mul_pow, ← sub_add_sub_cancel _ (ξ ^ p ^ C), ← sub_add_sub_cancel (ξ ^ p ^ C) ((X ^ n - 1) ^ p ^ A)]
  refine (na _ _).trans_lt (max_lt (by rw [← sub_one_mul, map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) x2).trans_lt (by simpa using abv_pow_sub_pow_lt_one₂ na v.map_one.le u _)) ((na _ _).trans_lt (max_lt h4 ?_)))
  rw [v.map_sub, map_pow φ, map_sub φ, map_pow φ, map_one φ]
  refine abv_pow_sub_pow_lt_one₂ na x1 ((congrArg v (sub_sub_sub_cancel_right ..)).trans_lt (abv_pow_sub_pow_lt_one₂ na sm.1.2.1 ?_ _)) _
  have o0 := norm_pos_iff.1 (one_pos.trans_eq o1.symm)
  rwa [show φ (ω⁻¹ • X) - X = algebraMap _ _ ω⁻¹ * (φ X - ω • X) by rw [← Algebra.smul_def, smul_sub, inv_smul_smul₀ o0, Algebra.smul_def, Algebra.smul_def, map_mul, map_inv₀, map_inv₀, fo], map_mul, vc, norm_inv, o1, inv_one, one_mul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.L

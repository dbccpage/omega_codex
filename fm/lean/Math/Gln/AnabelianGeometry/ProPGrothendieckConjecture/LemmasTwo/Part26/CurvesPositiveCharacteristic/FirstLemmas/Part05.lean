import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x f : F} {g : ℕ}
theorem n1_nf (d0 : D0) (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (gn : IsFunctionFieldOfGenus (Qb p) L g) (ga : IsGalois L F) (dx : D x = 1) (gd : Gd v D L x)
    {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (du : DividesOrders L p f) {η : Qb p} {G : F} (G1 : v G ≤ 1) (e : f = 1 + η ^ p • G) (l : ‖η‖ < 1) {W : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) :
    v f = 1 ∧ ∃ t, IsParameterAt L W t ∧ t ≠ 0 ∧ v (D t) = 1 ∧ (∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a) ∧
      ∃ g ∈ L, ∃ G' ∈ ModelLocalRing L x W, ∃ μ : Qb p, f = g ^ p * (1 + μ ^ p • G') ∧ W.valuation (1 + μ ^ p • G') = 1 ∧ v g = 1 ∧ (μ = ζ - 1 ∨ ‖ζ - 1‖ < ‖μ‖ ∧ ‖μ‖ ≤ ‖η‖ ∧ ResidueNotPthPower v L G') := by
  have p0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨t, u, t0, t1, b, g, n, G', n', μ, k, w, o⟩ := n1_loc d0 p2 na vc gn ga dx gd z du pt
  have h : v f = 1 := by
    rw [e, abv_eq_of_abv_sub_lt₂ na (b := 1), v.map_one]
    rw [add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow, v.map_one]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) l p0) G1
  have h' := h
  rw [k, v.map_mul, a1_unit pt w, mul_one, v.map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) p0] at h'
  have g0 : g ≠ 0 := fun o => by simp [o] at h'
  exact ⟨h, t, u, t0, t1, b, g, n, G', n', μ, k, w, h', o.imp_right fun o => ⟨o.1, a1_le na vc z o.1 (inv_mem n) (by simp [h']) o.2.2 G1
    (by rw [← e, k, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p g0)]), o.2.2⟩⟩
end
theorem n1_of (d0 : D0) : N1 := by
  intro p hp F _ _ v D L p2 na vc g x gn ga dx gd f ζ du z
  have p0 := hp.out.ne_zero
  obtain ⟨f0, mf, -⟩ := id du
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  have z' := z.map_of_injective (algebraMap _ F).injective
  have zc : algebraMap _ F ζ - 1 = algebraMap _ _ (ζ - 1) := by rw [map_sub, map_one]
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have vp : v p < 1 := (abv_primitiveRoot_eq_one_and_abv_prime_le na z').2.trans_lt (pow_lt_one₀ (v.nonneg _) (by rw [zc, vc]; exact l1) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  have dp : ∀ a ∈ L, v a ≤ 1 → v (D (a ^ p)) < 1 := fun a n l => by
    rw [D.leibniz_pow, nsmul_eq_mul, mul_comm]
    exact (st_mul (st_mul (st_p1 l _) ((sm a n).2.trans l)) le_rfl).trans_lt vp
  have mv : ∀ {W : ValuationSubring F} {s t ξ : F}, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → IsParameterAt L W t → t ≠ 0 → v (D t) = 1 → (∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a) → ξ / D t ∈ W → ξ / D s ∈ W :=
    fun {W s t ξ} P u u' t0 t1 b' h => by
      have q := a1_par P gd dx u u' t0 t1 b'
      have dt : D t ≠ 0 := fun o => by simp [o] at t1
      rwa [← div_div_div_cancel_right₀ dt, ← W.valuation_le_one_iff, map_div₀, q, div_one, W.valuation_le_one_iff]
  refine ⟨⟨div_mem (sm f mf).1 mf, fun W s P u => ?_⟩, fun G m η G1 e => ⟨fun h h1 => ⟨(sm G m).1, fun W s P u => ?_⟩, fun h W P => ?_⟩⟩
  · obtain ⟨t, u', t0, t1, b', h, n, G, n', η, k, w, o⟩ := n1_loc d0 p2 na vc gn ga dx gd z du P
    refine mv P u u' t0 t1 b' ?_
    obtain ⟨a, aw, i⟩ := b' G n'
    have h0 : h ≠ 0 := by rintro rfl; exact f0 (by simpa [p0] using k)
    have w0 : 1 + η ^ p • G ≠ 0 := fun o => by simp [o] at w
    have η1 : ‖η‖ ≤ 1 := o.elim (fun o => o ▸ l1.le) fun o => o.2.1
    have dt : D t ≠ 0 := fun o => by simp [o] at t1
    have lp : D (h ^ p) = p * (D h / h) * h ^ p := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul p0 h]; field_simp
    have du' : D (1 + η ^ p • G) = algebraMap _ F (η ^ p) * (a * D t) := by rw [map_add, D.map_one_eq_zero, zero_add, D.map_smul, ← i, Algebra.smul_def]
    rw [k]
    generalize 1 + η ^ p • G = U at *
    rw [show D (h ^ p * U) / (h ^ p * U) / D t = p * (D h / h) / D t + algebraMap _ F (η ^ p) * a * U⁻¹ by
      rw [D.leibniz, lp, du', smul_eq_mul, smul_eq_mul]; field_simp; ring]
    refine add_mem (P.2.1 _ ?_) (mul_mem (mul_mem (P.2.2.1 _ ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) η1))) aw) (by rw [← W.valuation_le_one_iff, map_inv₀, w, inv_one]))
    rw [map_div₀, t1, div_one, map_mul, map_div₀]
    exact (mul_le_of_le_one_right (v.nonneg _) (div_le_one_of_le₀ (sm h n).2 (v.nonneg _))).trans_lt vp
  · obtain ⟨y1, t, u', t0, t1, b', g, n, G', n', μ, f', w, g1, o⟩ := n1_nf d0 p2 na vc gn ga dx gd z du G1 e h1 P
    refine mv P u u' t0 t1 b' ?_
    have dt : D t ≠ 0 := fun o => by simp [o] at t1
    by_cases r : ResidueNotPthPower v L G
    swap
    · obtain ⟨b, mb, lb⟩ : ∃ b ∈ L, v (G - b ^ p) < 1 := by
        by_contra! H
        exact r ⟨m, G1, H⟩
      have b1 : v b ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) p0).1 (by simpa using abv_sub_le_of_le_of_le na G1 lb.le)
      refine P.2.1 _ ?_
      rw [map_div₀, t1, div_one, ← sub_add_cancel G (b ^ p), map_add]
      exact st_lt na ((sm _ (sub_mem m (pow_mem mb p))).2.trans_lt lb) (dp b mb b1)
    obtain ⟨l1', l2⟩ := a1_lr P n'
    have k := a1_le na vc z h n g1.le r (P.1 _ l2) (e ▸ f')
    obtain ⟨-, k', r'⟩ := o.resolve_left fun o => (o ▸ h).not_ge k
    obtain ⟨a, aw, i⟩ := b' G' n'
    have f'' := e.symm.trans f'
    simp only [Algebra.smul_def, map_pow] at f''
    obtain ⟨j, j'⟩ := a1_key na z' (by rwa [zc, vc, vc]) (by rwa [vc, vc]) g1.le G1 r'.2.1 f''
    have ν : ‖μ / η‖ ≤ 1 := by rwa [norm_div, div_le_one ((norm_nonneg _).trans_lt h)]
    rw [← map_div₀] at j'
    have H := div_mem (sub_mem n (one_mem L)) (L.algebraMap_mem η)
    have K := mul_mem (L.algebraMap_mem (μ / η)) n
    have E := st_lt na (st_lt na ((sm _ (sub_mem (sub_mem m (pow_mem H p)) (mul_mem (pow_mem K p) l1'))).2.trans_lt j') (dp _ H j))
      ((st_mul r'.2.1 le_rfl).trans_lt (dp _ K (st_mul ((vc _).trans_le ν) g1.le)))
    rw [map_sub, map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, ← i, show ∀ a b c d : F, a - b - (c + d) + b + d = a - c from fun _ _ _ _ => by ring] at E
    have g0 : g ≠ 0 := fun o => by simp [o] at g1
    have w0 : 1 + μ ^ p • G' ≠ 0 := fun o => by simp [o] at w
    have fW : f ∈ W := (W.valuation_le_one_iff _).1 (by
      rw [e]
      exact (W.valuation.map_one_add_of_lt (a1_small P (by
        rw [abv_smul_eq_norm_mul vc, norm_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) h1 p0) G1))).le)
    have key : D G / f / D t ∈ W := by
      rw [show D G / f / D t = (D G - (algebraMap _ _ (μ / η) * g) ^ p * (a * D t)) / f / D t + algebraMap _ _ (μ / η) ^ p * a * (1 + μ ^ p • G')⁻¹ by
        rw [f', mul_pow]; field_simp; ring]
      refine add_mem (P.2.1 _ (by rwa [map_div₀, map_div₀, y1, t1, div_one, div_one])) (mul_mem (mul_mem (pow_mem (P.2.2.1 _ ν) p) aw) ?_)
      rw [← W.valuation_le_one_iff, map_inv₀, w, inv_one]
    have := mul_mem key fW
    rwa [div_right_comm, div_mul_cancel₀ _ f0] at this
  · subst h
    obtain ⟨-, -, -, -, -, -, g, n, G', n', μ, f', w, g1, o⟩ := n1_nf d0 p2 na vc gn ga dx gd z du G1 e l1 P
    obtain rfl := o.resolve_right fun o => o.1.not_ge o.2.1
    obtain ⟨-, l2⟩ := a1_lr P n'
    have E := e.symm.trans f'
    simp only [Algebra.smul_def, map_pow] at E
    have vΛ := vc (ζ - 1)
    have mΛ := L.algebraMap_mem (ζ - 1)
    have Λ0 : algebraMap _ F (ζ - 1) ≠ 0 := v.ne_zero_iff.1 (vΛ ▸ l0.ne')
    obtain ⟨κ, k1, k2, k3⟩ := exists_smul_p_eq_pow_smul_abv_eq_one (F := F) na vc z
    simp only [Algebra.smul_def, map_pow] at k1
    rw [← vΛ] at k3 l0 l1
    generalize algebraMap _ F (ζ - 1) = Λ at *
    have vq : v (g ^ p - 1) ≤ v Λ ^ p := by
      rw [show g ^ p - 1 = Λ ^ p * (G - g ^ p * G') by linear_combination -E, map_mul, map_pow]
      exact mul_le_of_le_one_right (by positivity) (abv_sub_le_of_le_of_le na G1 (st_mul (st_p1 g1.le p) (P.1 _ l2)))
    obtain ⟨j, hj⟩ : ∃ j : ℕ, v (g - algebraMap _ F ζ ^ j) ≤ v Λ := by
      by_contra! H
      have e2 := congrArg (eval g) (X_pow_sub_C_eq_prod z' hp.out.pos (rfl : (1 : F) ^ p = 1 ^ p))
      simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one, one_pow] at e2
      have := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.range p) (f := fun _ => v Λ) (g := fun i => v (g - algebraMap _ F ζ ^ i)) (fun _ _ => l0) (fun i _ => H i) ⟨0, Finset.mem_range.2 hp.out.pos⟩
      rw [Finset.prod_const, Finset.card_range, ← map_prod, ← e2] at this
      exact this.not_ge vq
    have ω1 : v (algebraMap _ F ζ ^ j) = 1 := by rw [map_pow, (abv_primitiveRoot_eq_one_and_abv_prime_le na z').1, one_pow]
    have ω0 : algebraMap _ F ζ ^ j ≠ 0 := v.ne_zero_iff.1 (ω1 ▸ one_ne_zero)
    obtain ⟨b, hb⟩ : ∃ b, b = (g / algebraMap _ F ζ ^ j - 1) / Λ := ⟨_, rfl⟩
    have mb : b ∈ L := hb ▸ div_mem (sub_mem (div_mem n (pow_mem (L.algebraMap_mem ζ) j)) (one_mem L)) mΛ
    have b1 : v b ≤ 1 := by rwa [hb, map_div₀, div_sub_one ω0, map_div₀, ω1, div_one, div_le_one l0]
    have gp : g ^ p = (1 + Λ * b) ^ p := by
      rw [hb, mul_div_cancel₀ _ Λ0, add_sub_cancel, div_pow, ← pow_mul, mul_comm j p, pow_mul, z'.pow_eq_one, one_pow, div_one]
    have Λb : v (Λ * b) ≤ v Λ := by rw [mul_comm]; exact st_mul b1 le_rfl
    obtain ⟨c, c1, eb⟩ := exists_one_add_pow_prime_eq₂ na hp.out (Λb.trans l1.le)
    have gB : g ^ p = 1 + Λ ^ p * (b ^ p + κ * b * (1 + Λ * b * c)) := by rw [gp, eb]; linear_combination (b * (1 + Λ * b * c)) * k1
    rw [gB] at E
    have key : G - (b ^ p - b) = (κ + 1) * b + κ * b * (Λ * b * c) + G' + (b ^ p + κ * b * (1 + Λ * b * c)) * (Λ ^ p * G') :=
      mul_left_cancel₀ (pow_ne_zero p Λ0) (by linear_combination E)
    have s1 : v (Λ * b * c) ≤ v Λ := by rw [mul_comm]; exact st_mul c1 Λb
    have κb : v (κ * b) ≤ 1 := st_mul k2.le b1
    refine ⟨b, mb, b1, key ▸ add_mem (add_mem (P.2.1 _ (st_lt na ?_ ?_)) l2) (P.2.1 _ ?_)⟩
    · rw [mul_comm]; exact (st_mul b1 k3).trans_lt l1
    · exact (st_mul κb s1).trans_lt l1
    · refine (st_mul (st_le na (st_p1 b1 p) (st_mul κb (st_le na v.map_one.le (s1.trans l1.le)))) ?_).trans_lt (pow_lt_one₀ (v.nonneg _) l1 p0)
      rw [mul_comm, ← map_pow]; exact st_mul (P.1 _ l2) le_rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.Bracket

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open scoped Classical
theorem g1_f {k I J : Type} [Field k] [CharZero k] [Fintype I] [Fintype J] {β : k} {μ : I → k} {ν : J → k} {η : I → PolynomialPowerSeries k⟦X⟧} {p : Matrix I J (PolynomialPowerSeries k⟦X⟧)} (η1 : ∀ b, D0 (-1) β (η b) = -μ b • η b) (r3 : ∀ a c, D0 (-1) β (p a c) = (ν c - μ a) • p a c)
    {T : (k → PolynomialPowerSeries k⟦X⟧ → PolynomialPowerSeries k⟦X⟧) → Matrix I I (PolynomialPowerSeries k⟦X⟧) → Matrix I I (PolynomialPowerSeries k⟦X⟧)} (hT : ∀ O M a b, T O M a b = O (μ a - μ b - 1) (M a b)) {B : Matrix I I (PolynomialPowerSeries k⟦X⟧)} {m n : ℕ} {a b : I}
    (H : ∀ c, X ^ n ∣ ((T (g1L β))^[m] B * p) a c * η b - ((T (g1L β))^[m] B * p) b c * η a) (x : J → PolynomialPowerSeries k⟦X⟧) {z} (hz : z = (B * p) *ᵥ x - (T (g1P β) B * p) *ᵥ x) : X ^ n ∣ z a * η b - z b * η a := by
  obtain ⟨W, hW⟩ : ∃ W : J → Matrix I I (PolynomialPowerSeries k⟦X⟧) → PolynomialPowerSeries k⟦X⟧, ∀ c M, W c M = (M * p) a c * η b - (M * p) b c * η a := ⟨_, fun _ _ => rfl⟩
  have wO : ∀ O : k → PolynomialPowerSeries k⟦X⟧ → PolynomialPowerSeries k⟦X⟧, (∀ κ f e, O κ (f + e) = O κ f + O κ e) → (∀ κ (τ : k) f e, D0 (-1) β e = τ • e → O κ (f * e) = O (κ + τ) f * e) → ∀ c M, W c (T O M) = O (μ a + μ b - ν c - 1) (W c M) := fun O u v c M => by
    have : ∀ a b, O (μ a + μ b - ν c - 1) ((M * p) a c * η b) = (T O M * p) a c * η b := fun a b => by
      rw [v _ _ _ _ (η1 b), mul_apply, mul_apply]
      refine congrArg (· * _) ((map_sum (AddMonoidHom.mk' _ (u _)) _ _).trans (Finset.sum_congr rfl fun d _ => (v _ _ _ _ (r3 d c)).trans ?_))
      rw [hT]
      exact congrArg (O · _ * _) (by ring)
    rw [hW, hW, ← this, ← this, add_comm (μ b)]
    exact (map_sub (AddMonoidHom.mk' _ (u _)) _ _).symm
  have wP := wO (g1P β) (fun _ _ _ => polynomialPowerSeries_coeff_ext fun _ _ _ => by simp [g1P, mul_add]) fun _ _ _ _ => g1_P
  have wL := wO (g1L β) (fun _ _ _ => polynomialPowerSeries_coeff_ext fun _ _ _ => by simp [g1L]; ring) fun _ _ _ _ => g1_L
  have w1 : ∀ c, X ^ n ∣ W c B - W c (T (g1P β) B) := fun c => X_pow_dvd_iff.2 fun j l => Polynomial.ext fun d => PowerSeries.ext fun i => by
    show cf i d j _ = 0
    rw [wP, polynomialPowerSeries_coeff_sub, g1P, cf_mu_eq_mul]
    split_ifs with o
    · simp
    rw [zero_mul, sub_zero]
    refine g1_z o m (fun d => ?_) d
    rw [← (Function.Semiconj.iterate_right (f := W c) (ga := T (g1L β)) (gb := g1L β _) (wL c) m).eq B, cf, hW, X_pow_dvd_iff.1 (H c) j l]
    simp
  refine (Finset.dvd_sum (s := .univ) fun c _ => (w1 c).mul_left (x c)).trans (dvd_of_eq ?_)
  simp only [hz, hW, Pi.sub_apply, mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem g1_w {R I : Type} [CommRing R] [Fintype I] {d : R} (M : Matrix I I R) {u v : I → R} (h : ∀ a b, d ∣ u a * v b - u b * v a) (a b) : d ∣ (M *ᵥ u) a * (M *ᵥ v) b - (M *ᵥ u) b * (M *ᵥ v) a := by
  rw [mul_comm _ ((M *ᵥ v) a)]
  simp only [mulVec, dotProduct, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun c _ => Finset.dvd_sum fun e _ => by convert (h c e).mul_left (M a c * M b e) using 1; ring
set_option maxHeartbeats 400000 in
theorem g1_of (gb : ExistsEigenbasis) (st : ST) : G1 := by
  intro k _ _ _ h P β n hβ ⟨o1, o2, _, m, o4⟩ ⟨x0, x1, c1, c2⟩ a1
  replace x0 : ∀ a, cf 0 0 0 (P.ξ a) = 0 := congrFun x0
  have e0 : (1 - β) * β = 0 := by rcases hβ with rfl | rfl <;> simp
  obtain ⟨μ, g, u, hg⟩ := exists_isUnit_graded_eigenframe (β := β) gb P.A fun a b i n => (o1 a b i n).1
  have th : ∀ b, P.th β (g · b) = μ b • (g · b) := fun b => funext fun a => hg a b
  have tg := operator_mulVec_eigenbasis_eq P β th
  obtain ⟨G, gG⟩ := u.exists_right_inv
  have Gg : ∀ y, G *ᵥ (g *ᵥ y) = y := fun y => by rw [mulVec_mulVec, mul_eq_one_comm.1 gG, one_mulVec]
  have gg : ∀ y, g *ᵥ (G *ᵥ y) = y := fun y => by rw [mulVec_mulVec, gG, one_mulVec]
  have mr : ∀ y, SurfaceGroupOuterActions.mu P.ξ (g *ᵥ y) = (mv P.ξ ᵥ* g) ⬝ᵥ y := fun y => (mu_eq_dotProduct ..).trans (dotProduct_mulVec ..)
  have dv : ∀ y q, mv P.ξ ᵥ* g = y • q → ∃ ζ, P.ξ = (y : PolynomialPowerSeries k⟦X⟧) • ζ := fun y q o => by
    have := congrArg (· ᵥ* G) o
    simp only [vecMul_vecMul, gG, vecMul_one, smul_vecMul] at this
    exact ⟨-mv (q ᵥ* G), funext fun a => a.rec (fun a => by simpa [mv] using congrFun this (.inr a)) fun a => by simpa [mv, neg_eq_iff_eq_neg] using congrFun this (.inl a)⟩
  obtain ⟨s, ν, p, y, q, ω, r1, r2, r3, r4⟩ := g1_st (β := β) st μ (ρ := mv P.ξ ᵥ* g) (fun o => (dv 0 0 (by simp [o])).elim fun ζ e => x1 (funext fun a => by simp [e])) fun y o => by
    rw [← mr] at o ⊢
    exact tg y ▸ (o4 _ o).1
  obtain ⟨ζ, hζ⟩ := dv y q r1
  obtain ⟨η, hη⟩ : ∃ η, η = G *ᵥ P.ξ := ⟨_, rfl⟩
  have gη : g *ᵥ η = P.ξ := hη ▸ gg _
  have η1 : ∀ b, D0 (-1) β (η b) = -μ b • η b := fun b => by
    have := congrArg (G *ᵥ ·) ((tg η).symm.trans (gη ▸ o2))
    simp only [Gg, mulVec_zero] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (congrFun this b)
  have η0 : ∀ b, cf 0 0 0 (η b) = 0 := fun b => by simp [hη, mulVec, dotProduct, (g1_c _ _).1, x0]
  have y0 : cf 0 0 0 y ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ : ∃ b, cf 1 0 0 (η b) ≠ 0 := by_contra fun o => x1 (funext fun a => by rw [← gη]; simp [mulVec, dotProduct, (g1_c _ _).2.1, η0, not_exists_not.1 o])
    obtain ⟨c, hc⟩ : ∃ b, cf 0 0 1 (η b) ≠ 0 := by_contra fun o => a1 (funext fun a => by rw [← gη]; simp [mulVec, dotProduct, (g1_c _ _).2.2, η0, not_exists_not.1 o])
    have e : ∀ b, η b = y * (G *ᵥ ζ) b := fun b => by rw [hη, hζ, mulVec_smul]; rfl
    have u := (weight_eq_of_D0_eigenvector (β := β) (c := -μ b) (fun i m => by rw [η1, polynomialPowerSeries_coeff_smul]) hb).1
    rw [e, (g1_c _ _).2.1, z, zero_mul, zero_add] at hb
    rw [e, (g1_c _ _).2.2, z, zero_mul, zero_add] at hc
    have v := (weight_eq_of_D0_eigenvector (β := β) (c := -μ b) (i := 0) (m := 0) (j := 1) (fun i m => by rw [η1, polynomialPowerSeries_coeff_smul]) (by rw [e, (g1_c _ _).2.2, z, zero_mul, zero_add]; exact mul_ne_zero (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hb))).1
    rcases hβ with rfl | rfl <;> norm_num [← u] at v
  obtain ⟨a, ha⟩ := Function.ne_iff.1 x1
  have yl : ∀ i m, cf i (m + 1) 0 y = 0 := fun i m => by
    have := Polynomial.natDegree_le_of_dvd (show coeff 0 y ∣ coeff 0 (P.ξ a) by simp [hζ]) fun o => ha (by simp only [Function.comp, cf, o]; simp)
    rw [cf, Polynomial.coeff_eq_zero_of_natDegree_lt (this.trans_lt (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l o => ?_))), map_zero]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt o)
    exact PowerSeries.ext fun i => (o1 a a i l).2.2
  obtain rfl : ω = -1 := by
    let z : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧ := Pi.single a.swap 1
    have z0 : ∀ i n b, cf i (n + 1) 0 (z b) = 0 := fun i n b => by by_cases o : b = a.swap <;> simp [z, o, cf, Polynomial.coeff_one]
    have m1 : ∀ w, cf 1 0 0 (SurfaceGroupOuterActions.mu P.ξ w) = SurfaceGroupOuterActions.mu (cf 1 0 0 ∘ P.ξ) (cf 0 0 0 ∘ w) := fun w => by simp [SurfaceGroupOuterActions.mu, (g1_c _ _).2.1, x0]
    have m2 : SurfaceGroupOuterActions.mu P.ξ z = y * q ⬝ᵥ (G *ᵥ z) := by rw [← smul_eq_mul, ← smul_dotProduct, ← r1, ← mr, gg]
    have m3 : D0 (-1) β (SurfaceGroupOuterActions.mu P.ξ z) = D0 (-1) β y * q ⬝ᵥ (G *ᵥ z) + SurfaceGroupOuterActions.mu P.ξ (P.th β z) - ω • SurfaceGroupOuterActions.mu P.ξ z := by
      rw [m2, ← gg z, tg, mr, r1, Gg, D0_mul, smul_dotProduct, ← a0_eq_D0 (_ ⬝ᵥ _)]
      simp only [dotProduct, map_sum, a0_eq_D0, D0_mul, r2, Finset.mul_sum, smul_eq_mul, add_sub_assoc, ← Finset.sum_sub_distrib, Algebra.smul_def, map_sub]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have m4 : cf 0 0 0 (q ⬝ᵥ (G *ᵥ z)) = 0 := (mul_eq_zero.1 (by rw [← (g1_c _ _).1, ← m2]; simp [SurfaceGroupOuterActions.mu, (g1_c _ _).1, x0])).resolve_left y0
    have m5 : cf 1 1 0 (SurfaceGroupOuterActions.mu P.ξ z) = 0 := by simp [SurfaceGroupOuterActions.mu, polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ, z0, show ∀ i b, cf i 1 0 (P.ξ b) = 0 from fun i b => (o1 b b i 0).2.2]
    have m6 : c0 P.A *ᵥ (cf 1 0 0 ∘ P.ξ) = -(cf 1 0 0 ∘ P.ξ) := funext fun b => by
      have := congrArg (cf 1 0 0) (congrFun o2 b)
      simp only [GeneratorValueData.th, Pi.sub_apply, Function.comp, polynomialPowerSeries_coeff_sub, cf_D0_eq_weight_mul_add, mulVec, dotProduct, polynomialPowerSeries_coeff_sum, (g1_c _ _).2.1, x0, (o1 b b 1 0).2.2, Pi.zero_apply, polynomialPowerSeries_coeff_zero, map_apply, Pi.neg_apply, mul_zero, add_zero] at this ⊢
      linear_combination -this
    have m7 : cf 0 0 0 ∘ P.th β z = -(c0 P.A *ᵥ (cf 0 0 0 ∘ z)) := funext fun b => by simp [GeneratorValueData.th, mulVec, dotProduct, (g1_c _ _).1, z0]
    have m8 : SurfaceGroupOuterActions.mu (cf 1 0 0 ∘ P.ξ) (cf 0 0 0 ∘ z) ≠ 0 := by
      rw [← m1, mu_eq_dotProduct, dotProduct_single, mul_one]
      cases a <;> simpa [mv] using ha
    have := congrArg (cf 1 0 0) m3
    have c := (c2 (cf 1 0 0 ∘ P.ξ) (cf 0 0 0 ∘ z)).1
    rw [polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_add, polynomialPowerSeries_coeff_smul, cf_D0_eq_weight_mul_add, (g1_c _ _).2.1, cf_D0_eq_weight_mul_add, yl, m4, m5, m1, m1, m7] at this
    rw [m6] at c
    simp only [mu_eq_dotProduct, dotProduct_neg, show ∀ x : Fin h ⊕ Fin h → k, mv (-x) = -mv x from fun x => funext fun a => by cases a <;> simp [mv], neg_dotProduct] at this c m8
    exact mul_right_cancel₀ m8 (by linear_combination this - c)
  obtain ⟨v, hv⟩ := (isUnit_of_cf_ne_zero_of_cf_succ_eq_zero y0 yl).exists_right_inv
  obtain ⟨B, hB⟩ : ∃ B, g * B = (1 - β) • g.map aw - P.B * g := ⟨G * _, by rw [← mul_assoc, gG, one_mul]⟩
  have de : ∀ y, P.de β (g *ᵥ y) = g *ᵥ ((1 - β) • aw.compLeft _ y + B *ᵥ y) := fun y => by
    show (1 - β) • aw.compLeft _ _ - _ = _
    simp only [g1_d _ aw_mul, mulVec_add, mulVec_mulVec, hB, sub_mulVec, smul_mulVec, mulVec_smul]
    module
  obtain ⟨T, hT⟩ : ∃ T : (k → PolynomialPowerSeries k⟦X⟧ → PolynomialPowerSeries k⟦X⟧) → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧) → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧), ∀ O M a b, T O M a b = O (μ a - μ b - 1) (M a b) :=
    ⟨fun O M => of fun a b => O (μ a - μ b - 1) (M a b), fun _ _ _ _ => rfl⟩
  have sp : ∀ (ε : k) M Φ, ε * β = 0 → (∀ y, Φ (g *ᵥ y) = g *ᵥ (ε • aw.compLeft _ y + M *ᵥ y)) → ∀ y, (P.th β ∘ Φ - Φ ∘ P.th β - Φ) (g *ᵥ y) = g *ᵥ (T (g1L β) M *ᵥ y) := fun ε M Φ e H y => by
    simp only [Pi.sub_apply, Function.comp, H, tg, ← mulVec_sub]
    refine congrArg _ ((g1_E e (-diagonal (algebraMap k _ ∘ μ)) (-M) (fun y b => D0 (-1) β (y b) + μ b • y b) (fun y => ε • aw.compLeft _ y + M *ᵥ y) (fun y => funext fun b => ?_) (fun y => by simp [neg_mulVec]) y).trans (congrArg (· *ᵥ y) (Matrix.ext fun a b => ?_)))
    · simp [mulVec_diagonal, a0_eq_D0, Algebra.smul_def]
    · have : aw (diagonal (algebraMap k (PolynomialPowerSeries k⟦X⟧) ∘ μ) a b) = 0 := by rw [diagonal_apply, apply_ite aw, map_zero, Function.comp, g1_1 _ aw_mul, ite_self]
      simp only [hT, g1L, neg_mul_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, diagonal_mul, mul_diagonal, map_apply, Matrix.smul_apply, map_neg, this, a0_eq_D0, Function.comp, neg_zero, smul_zero]
      simp only [Algebra.smul_def, map_sub, map_one]; ring
  have it : ∀ m y, (fun T => P.th β ∘ T - T ∘ P.th β - T)^[m + 1] (P.de β) (g *ᵥ y) = g *ᵥ ((T (g1L β))^[m + 1] B *ᵥ y) := fun m => m.rec (sp _ _ _ e0 de) fun m i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (T _)]
    exact sp 0 _ _ (zero_mul _) fun y => by rw [i, zero_smul, zero_add]
  have cm : ∀ M N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧), c0 (M * N) = c0 M * c0 N := fun M N => Matrix.ext fun a b => by simp only [mul_apply, map_apply, polynomialPowerSeries_coeff_sum, (g1_c _ _).1]
  refine ⟨μ, g, T (g1P β) B, cf 0 0 0 y • v, u, by rw [polynomialPowerSeries_coeff_smul, ← (g1_c _ _).1, hv]; simp [cf], fun b => ⟨th b, ?_⟩, fun a b i m j o => ?_, ?_, fun x o a b z hz => ?_⟩
  · rw [show SurfaceGroupOuterActions.mu P.ξ (g · b) = y * q b from (mu_eq_dotProduct ..).trans (congrFun r1 b), smul_mul_assoc, ← mul_assoc, mul_comm v, hv, one_mul, ← a0_eq_D0, map_smul, a0_eq_D0, r2, smul_comm, sub_neg_eq_add]
  · rw [hT, g1P, cf_mu_eq_mul] at o
    linear_combination (ite_ne_right_iff.1 (left_ne_zero_of_mul o)).1
  · rw [show c0 (T (g1P β) B) = c0 B from Matrix.ext fun a b => ?_, ← cm, hB, neg_mul, ← cm]
    · exact Matrix.ext fun a b => by simp [aw_eq_X_mul_dw]
    show cf 0 0 0 (T _ B a b) = cf 0 0 0 (B a b)
    rw [hT, g1P, cf_mu_eq_mul]
    split_ifs with o
    · exact one_mul _
    refine (zero_mul _).trans (g1_z o 1 (fun l => ?_) 0).symm
    have := congrArg (G *ᵥ ·) ((it 0 (Pi.single b 1)).symm.trans (g1_E e0 P.A P.B (P.th β) (P.de β) (fun _ => rfl) (fun _ => rfl) _))
    simp only [Gg, mulVec_single_one] at this
    rw [Function.iterate_one, ← hT (g1L β) B a b, show T (g1L β) B a b = _ from congrFun this a]
    refine (show _ ∈ oI k 1 from sum_mem fun c _ => Ideal.mul_mem_left _ _ (sum_mem fun d _ => Ideal.mul_mem_right _ _ fun i l j w => ?_)) 0 l 0 one_pos
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    cases l
    · have := congrFun₂ c1 c d
      rw [← cm, ← cm] at this
      simp [aw_eq_X_mul_dw, a0_eq_D0, (o1 _ _ _ _).2.1] at this ⊢
      linear_combination -this
    · simp [(cf_aw 0 _ 0).2, a0_eq_D0, mul_apply, polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ, (o1 _ _ _ _).2.1, (o1 _ _ _ _).1]
  obtain ⟨x, rfl⟩ := (r4 x).1 ((mr x).symm.trans o)
  have e : z = g *ᵥ ((B * p) *ᵥ x - (T (g1P β) B * p) *ᵥ x) := by
    rw [hz, de, ← mulVec_sub, ← mulVec_mulVec x B, ← mulVec_mulVec x (T _ B), show (fun i => (1 - β) • (X * dw ((p *ᵥ x) i))) = (1 - β) • aw.compLeft _ (p *ᵥ x) from rfl, add_sub_add_left_eq_sub]
  rw [e, ← gη]
  refine g1_w g (u := (B * p) *ᵥ x - (T (g1P β) B * p) *ᵥ x) (v := η) (fun a b => g1_f (B := B) (m := m + 1) η1 r3 hT (fun c => ?_) x rfl) a b
  have q0 : SurfaceGroupOuterActions.mu P.ξ (g *ᵥ (p *ᵥ Pi.single c 1)) = 0 := (mr _).trans ((r4 _).2 ⟨Pi.single c 1, rfl⟩)
  have := g1_w G (u := g *ᵥ ((T (g1L β))^[m + 1] B *ᵥ (p *ᵥ Pi.single c 1))) (v := P.ξ) (fun a b => (o4 _ q0).2.2 a b _ (it m _).symm) a b
  rw [Gg, ← hη, mulVec_mulVec, mulVec_single_one, col_apply, col_apply] at this
  exact this
end ProPGrothendieck.SO.F

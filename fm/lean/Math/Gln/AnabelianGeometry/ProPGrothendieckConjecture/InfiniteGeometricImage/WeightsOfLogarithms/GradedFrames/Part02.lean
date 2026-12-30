import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.WeightRaisingMap

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem mulVec_mem_Nx_of_dvd_mu {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (f : R →+* S) {ξ : Fin h ⊕ Fin h → R} {i} (u : IsUnit (f (ξ i))) {x : S} {Ξ} (T : Matrix (Fin h ⊕ Fin h) _ S) (H : ∀ y, mu ξ y = 0 → T *ᵥ (f ∘ y) ∈ MultiplesModulo x Ξ) {z}
    (o : x ∣ mu (f ∘ ξ) z) : T *ᵥ z ∈ MultiplesModulo x Ξ := by
  obtain ⟨t, o⟩ := o
  obtain ⟨c, e⟩ := (show IsUnit (mv (f ∘ ξ) i.swap) by cases i <;> simpa [mv] using u).exists_right_inv
  have := (MultiplesModulo x Ξ).add_mem (mem_of_mu_map_eq_zero_of_isUnit f u ((MultiplesModulo x Ξ).comap T.mulVecLin) H (z := z - x • Pi.single i.swap (c * t)) (by
    rw [mu_eq_dotProduct, dotProduct_sub, ← mu_eq_dotProduct, o, dotProduct_smul, dotProduct_single, ← mul_assoc, e, one_mul, smul_eq_mul, sub_self])) (show T.mulVecLin (x • Pi.single i.swap (c * t)) ∈ _ from ⟨0, fun a => by simp⟩)
  rwa [← map_add, sub_add_cancel] at this
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {h n n' : ℕ} {P P' : GeneratorValueData k h} {μ μ' : Fin h ⊕ Fin h → k} {g g' B s s' B₂ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {φ φ' : PolynomialPowerSeries k⟦X⟧}
theorem weight_eq_add_of_coeff_mul_ne_zero (G : WeightRaisingCondition n 0 P μ g g' B φ) (G' : WeightRaisingCondition n' 1 P' μ' s s' B₂ φ') (o : cf 0 0 0 ∘ P.ξ = 0) (e : P.AgreeAfterMaps P' constantCoeff constantCoeff) (a b) (i m : ℕ) (w : μ b = -1 + i) (z : cf m 0 0 ((s' * g) a b) ≠ 0) : μ' a = μ b + m := by
  have c : ∀ {f f' : PolynomialPowerSeries k⟦X⟧}, constantCoeff f = constantCoeff f' ↔ ∀ i m, cf i m 0 f = cf i m 0 f' := by
    simp only [cf, coeff_zero_eq_constantCoeff_apply]
    exact ⟨fun e i m => by rw [e], fun e => Polynomial.ext fun m => PowerSeries.ext (e · m)⟩
  have c1 : constantCoeff (mu P.ξ (g · b)) = 0 := (mul_eq_zero.1 ((map_mul _ φ _).symm.trans ((c.2 fun t l => by_contra fun v => by
    have v' := fun o => v (Eq.trans o (map_zero (cl t l 0)).symm)
    have := weight_eq_of_D0_eigenvector (c := μ b + 1) (fun i m => by rw [(G.2.2.1 b).2, cf_eq_cl, map_smul]; rfl) v'
    obtain rfl := (eq_zero_and_eq_zero_of_natCast_add_eq_zero (k := k) (a := i) (b := t) (by linear_combination -this.1 - w)).2
    exact v' (this.2 ▸ (G.r0 o b).1)).trans (map_zero _)))).resolve_left fun v => by simpa [cf, v] using G.2.1
  have c2 := (e.2 _ ((mu_comp_comp_eq_map_mu ..).trans c1)).1
  have c3 : constantCoeff ∘ P'.th 1 (g · b) = constantCoeff ∘ (μ b • (g · b)) := by
    rw [← (G.2.2.1 b).1]
    rw [← ringHom_comp_mulVec_eq_map_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec] at c2
    exact funext fun d => (map_sub _ _ _).trans ((congrArg₂ _ ((c (f := D0 (-1) 1 (g d b)) (f' := D0 (-1) 0 (g d b))).2 fun i m => by simp [cf_D0₂]) (congrFun c2 d).symm).trans (map_sub _ _ _).symm)
  have c4 := congrFun (congrArg (s'.map constantCoeff *ᵥ ·) c3) a
  have : (g · b) = s *ᵥ (s' *ᵥ (g · b)) := by rw [mulVec_mulVec, G'.1.1, one_mulVec]
  rw [← ringHom_comp_mulVec_eq_map_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec, mulVec_smul, this, operator_mulVec_eigenbasis_eq P' 1 fun b => (G'.2.2.1 b).1, mulVec_mulVec, G'.1.2, one_mulVec, ← this] at c4
  have := (weight_eq_of_D0_eigenvector (β := 1) (c := μ b - μ' a) (fun i m => by
    have := c.1 c4 i m
    simp only [cf_eq_cl, map_add, map_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact (eq_sub_of_add_eq this).trans (sub_mul ..).symm) z).1
  push_cast at this
  linear_combination this
omit [CharZero k] in
theorem sum_mu_column_mul_eq_mu_mulVec (x : Fin h ⊕ Fin h → k) (T : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) k) (y) : ∑ b, mu x (T · b) * y b = mu x (T *ᵥ y) := by simp only [mu_eq_dotProduct, dotProduct_mulVec]; rfl
set_option maxHeartbeats 800000 in
theorem secondPlaneStatement_of_secondPlaneAtGoodPoint (lz : ResidueMapsRaiseWeight) (g1 : G1) (gt : GradedCohomologyBasis) (dq : SecondPlaneAtGoodPoint) : SecondPlaneStatement := by
  intro k Ω _ _ _ _ _ j j' h P Q j0 jj oP oQ o go eq P' Q' oP' oQ' eA eB eP eQ eq'
  classical
  have an : ∀ x y : Fin h ⊕ Fin h → k, mu x y = -mu y x := fun x y => by simp [mu, mul_comm]
  by_contra ne
  have a0 : cf 0 0 1 ∘ P.ξ ≠ 0 := fun z => ne (by rw [z]; simp [mu])
  have x' : ∀ i, cf i 0 0 ∘ P'.ξ = cf i 0 0 ∘ P.ξ := fun i => funext fun a => by simpa [cf] using congrArg (fun t => coeff i (t.coeff 0)) (congrFun eP.1 a).symm
  have o' : P'.O1 := by rwa [GeneratorValueData.O1, x', x', eA, eB]
  obtain ⟨μ, g, g', B, φ, G⟩ := exists_graded_frame_of_linear_coeff_ne_zero g1 (.inl rfl) oP o a0
  obtain ⟨μ', s, s', B₂, φ', G'⟩ := exists_graded_frame_of_linear_coeff_ne_zero g1 (.inr rfl) oP' o' fun z => ne (by rw [z]; simp [mu])
  obtain ⟨r, ν, p, q, B', H⟩ := gt k h Q 0 _ (.inl rfl) oQ go.1
  obtain ⟨-, b2, b3, -⟩ := intertwining_at_origin_and_exists_smul_eq_sub lz j0 jj oP oQ o.1 go.1 eq G H rfl rfl
  obtain ⟨c1, -, -⟩ := G.cc
  obtain ⟨d1, d2, d3⟩ := G'.cc
  obtain ⟨c, hc, -⟩ := exists_ringHom_constant_coeff_leibniz (k := k)
  have cm : c0 (s' * g) = c0 s' * c0 g := by simp only [c0, ← hc, Matrix.map_mul]
  let π : PolynomialPowerSeries Ω →+* Ω⟦X⟧ := PowerSeries.map Polynomial.constantCoeff
  obtain ⟨F, hF⟩ : ∃ F, F = π.comp (mp j.toRingHom) := ⟨_, rfl⟩
  have f0 : ∀ a, constantCoeff (F a) = ez j a := fun a => hF ▸ eval_origin_map_eq a
  have f1 : ∀ a, (∀ i, cf i 0 1 a ≠ 0 → i = 0) → coeff 1 (F a) = algebraMap k Ω (cf 0 0 1 a) := fun a w => hF ▸ (Polynomial.coeff_map ..).trans ((map_eq_coeff_mul_X_pow_of_monomial w).trans (by rw [pow_zero, mul_one]; rfl))
  have ld := fun m y (u : Up μ m y) (w : ∃ i : ℕ, m = -1 + i) => weightRaising_leading_part (j := j) (ν := μ') (m' := m) (T := s' * g) u fun a b i t e z => w.elim fun l v => (weight_eq_add_of_coeff_mul_ne_zero G G' o.1 eP a b (l + i) t (by rw [e, v]; push_cast; ring) z).trans (by rw [e])
  obtain ⟨u1, u2⟩ := ld 0 (algebraMap k Ω ∘ cf 0 0 1 ∘ (g' *ᵥ P.ξ)) (fun a w => ⟨0, by simpa using G.xi oP.2.1 (show cf 0 0 1 ((g' *ᵥ P.ξ) a) ≠ 0 by simpa using w)⟩) ⟨1, by simp⟩
  have u3 : s.map (ez j) *ᵥ ((s' * g).map (ez j) *ᵥ (algebraMap k Ω ∘ cf 0 0 1 ∘ (g' *ᵥ P.ξ))) = g.map (ez j) *ᵥ (algebraMap k Ω ∘ cf 0 0 1 ∘ (g' *ᵥ P.ξ)) := by rw [mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, G'.1.1, Matrix.one_mul]
  rw [← mulVec_mulVec, ← u3] at b2
  replace u2 : ∀ a, μ' a = 0 → _ = algebraMap k Ω ((c0 s' *ᵥ (cf 0 0 1 ∘ P.ξ)) a) := fun a w => (u2 a w).trans (by
    rw [← one_mulVec (cf 0 0 1 ∘ P.ξ), ← c1, ← mulVec_mulVec, ← (low_coeff_comp_mulVec_eq_constant_mulVec g' o.1).2.1, mulVec_mulVec, ← cm, mulVec, dotProduct, map_sum]; exact Finset.sum_congr rfl fun b _ => (map_mul _ _ _).symm)
  generalize (s' * g).map (ez j) *ᵥ (algebraMap k Ω ∘ _) = v at u1 u2 b2
  clear u3
  have sv : ∀ t : _ → k, (∀ b, t b ≠ 0 → μ' b = 0) → ∑ b, algebraMap k Ω (t b) * v b = algebraMap k Ω (∑ b, t b * (c0 s' *ᵥ (cf 0 0 1 ∘ P.ξ)) b) := fun t w => by
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => (eq_or_ne (t b) 0).elim (fun z => by simp [z]) fun z => by rw [u2 b (w b z), map_mul]
  have xs : cf 1 0 0 ∘ (s' *ᵥ P'.ξ) = c0 s' *ᵥ (c0 P'.B *ᵥ (cf 0 0 1 ∘ P.ξ)) := by rw [eB, constant_mulVec_linear_coeff_eq oP o.1, (low_coeff_comp_mulVec_eq_constant_mulVec s' o'.1).2.2, x']
  obtain ⟨b₀, n0⟩ : ∃ b, mu (cf 1 0 0 ∘ P.ξ) (c0 s · b) ≠ 0 := by_contra fun n => o.2.1 (funext fun a => by
    have := sum_mu_column_mul_eq_mu_mulVec (cf 1 0 0 ∘ P.ξ) (c0 s) (c0 s' *ᵥ Pi.single a.swap 1)
    rw [mulVec_mulVec, d1, one_mulVec, Finset.sum_eq_zero fun b _ => by rw [not_not.1 (not_exists.1 n b), zero_mul], mu_eq_dotProduct] at this
    cases a <;> simpa [mv] using this.symm)
  have r0 := G'.r0 o'.1
  rw [x'] at r0
  have m0 : μ' b₀ = -2 := by have := G'.rh ((r0 b₀).2.2.trans_ne n0); push_cast at this; linear_combination this
  obtain ⟨t, ht⟩ : ∃ t, t * (algebraMap k Ω (mu (cf 1 0 0 ∘ P.ξ) (c0 s · b₀)) * j X) = algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (cf 0 0 1 ∘ P'.ξ)) := ⟨_, div_mul_cancel₀ _ (mul_ne_zero ((map_ne_zero _).2 n0) j0)⟩
  let y : _ → Ω⟦X⟧ := fun b => C (v b) + X * C (Pi.single (M := fun _ => Ω) b₀ t b)
  have co : ∀ a : _ → PolynomialPowerSeries k⟦X⟧, coeff 0 (∑ b, F (a b) * y b) = ∑ b, ez j (a b) * v b ∧ coeff 1 (∑ b, F (a b) * y b) = ∑ b, coeff 1 (F (a b)) * v b + t * ez j (a b₀) := fun a => by
    simp [y, coeff_one_mul, f0, Finset.sum_add_distrib, Pi.single_apply, coeff_C, -AlgHom.toRingHom_eq_coe, -Fintype.sum_sum_type]
  have dn : Up μ' (-1) v := fun a w => (u1 a w).elim fun i e => ⟨i + 1, by rw [e]; push_cast; ring⟩
  have cy : X ^ 2 ∣ mu (F ∘ P'.ξ) (s.map F *ᵥ y) := (show IsUnit (F φ') from isUnit_iff_constantCoeff.2 ((f0 _).symm.subst G'.un)).dvd_mul_left.1 (by
    rw [map_mul_mu_mulVec_eq_sum, X_pow_dvd_iff]
    rintro (_ | _ | m) w
    · rw [(co _).1, ← map_mul_mu_mulVec_eq_sum, G'.cy o'.1 dn, mul_zero]
    · rw [(co _).2, eval_origin_eq_coeff_mul_X_pow (i := 1) fun m z => by have := G'.rh z; exact Nat.cast_eq_one.1 (by push_cast at this; linear_combination this - m0 : (m : k) = 1), (r0 _).2.2, pow_one, ht,
        Finset.sum_congr rfl fun b _ => (eq_or_ne (v b) 0).elim (fun z => by rw [z, mul_zero, mul_zero]) fun z => (u1 b z).elim fun i e => congrArg (· * v b) (f1 _ fun l w => by
          have := G'.rh w; exact (eq_zero_and_eq_zero_of_natCast_add_eq_zero (k := k) (a := i) (by push_cast at this; linear_combination this - e)).2), sv _ fun b w => by simpa using G'.rh w]
      simp only [(r0 _).2.1]
      rw [sum_mu_column_mul_eq_mu_mulVec, mulVec_mulVec, d1, one_mulVec, an, map_neg, neg_add_cancel]
    omega)
  obtain ⟨i, un⟩ := Function.ne_iff.1 go.1
  replace un : IsUnit (mp j.toRingHom (P'.ξ i)) := (congrFun eq'.1 i).symm.subst ((isUnit_of_cf_ne_zero_of_cf_succ_eq_zero (by rwa [show cf 0 0 0 (Q'.ξ i) = cf 0 0 0 (Q.ξ i) by simpa [cf] using congrArg (fun t => coeff 0 (t.coeff 0)) (congrFun eQ.1 i).symm]) fun a m => (oQ'.1 i i a m).2.2).map _)
  have ex : (π.comp (mp j'.toRingHom)) ∘ Q'.ξ = F ∘ P'.ξ := hF ▸ congrArg (π ∘ ·) eq'.1.symm
  obtain ⟨d, w, w1, w2⟩ := dq k Ω j' h r Q Q' _ ν p q B' _ oQ go H oQ' eQ rfl _ (ex ▸ cy) (by
    rwa [ringHom_comp_mulVec_eq_map_mulVec, show (s.map F).map constantCoeff = s.map (ez j) from ext fun _ _ => f0 _, show constantCoeff ∘ y = v from funext fun b => by simp [y]])
  have k1 := mulVec_mem_Nx_of_dvd_mu π (ξ := mp j.toRingHom ∘ P'.ξ) (un.map π) (Ξ := F ∘ P'.ξ) (Q'.B.map (π.comp (mp j'.toRingHom)) - P'.B.map F) (fun z a => by
    rw [sub_mulVec, hF, RingHom.coe_comp, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_map, ← ringHom_comp_mulVec_eq_map_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec, (eq'.2 z a).2, sub_self]; exact zero_mem _) (by rwa [hF] at cy ⊢ : X ^ 2 ∣ mu _ (s.map F *ᵥ y))
  have uF : IsUnit (F (P'.ξ i)) := hF ▸ un.map π
  have k2 := mulVec_mem_Nx_of_dvd_mu F uF (Ξ := F ∘ P'.ξ) ((-P'.B - s * B₂ * s').map F) (fun z a => by
    have e : s *ᵥ (s' *ᵥ z) = z := by rw [mulVec_mulVec, G'.1.1, one_mulVec]
    rw [← ringHom_comp_mulVec_eq_map_mulVec]
    refine mem_multiplesModulo_of_dvd_minors uF fun b => ?_
    have := map_dvd F (G'.2.2.2.2.2 (s' *ᵥ z) (e.symm ▸ a) b i ((-P'.B - s * B₂ * s') *ᵥ z) (by rw [e, GeneratorValueData.de, sub_self, sub_mulVec, neg_mulVec]; simp [← Pi.zero_def, Matrix.mul_assoc]))
    rwa [map_pow, show F X = X from hF ▸ (congrArg π (map_X _)).trans (map_X _), map_sub, map_mul, map_mul] at this) cy
  have k3 : Q'.B.map (π.comp (mp j'.toRingHom)) *ᵥ (s.map F *ᵥ y) - (X : Ω⟦X⟧) • C ∘ (p.map (ez j') *ᵥ w) ∈ MultiplesModulo (X ^ 2) (F ∘ P'.ξ) := ⟨d, fun a => by rw [← ex, Pi.sub_apply, sub_right_comm]; exact w2 a⟩
  obtain ⟨e, k4⟩ := mulVec_mem_Nx (s'.map F) (sub_mem (sub_mem k1 k3) k2)
  have ss : s'.map F * s.map F = 1 := by rw [← Matrix.map_mul, G'.1.2, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← ringHom_comp_mulVec_eq_map_mulVec, Matrix.map_sub _ (map_sub F), Matrix.map_neg _ (map_neg F), sub_mulVec, sub_mulVec, neg_mulVec, show ∀ a b c d : _ → Ω⟦X⟧, a - b - (a - c) - (-b - d) = d + c from fun _ _ _ _ => by abel, mulVec_add, Matrix.map_mul, Matrix.map_mul,
    mulVec_mulVec y, Matrix.mul_assoc, ss, Matrix.mul_one, mulVec_mulVec, ← Matrix.mul_assoc, ss, Matrix.one_mul, mulVec_smul] at k4
  have xi := fun b i m l => G'.xi oP'.2.1 (b := b) (i := i) (m := m) (j := l)
  have e0 : constantCoeff e * j X = -1 := by
    obtain ⟨a, n⟩ := Function.ne_iff.1 (show cf 1 0 0 ∘ (s' *ᵥ P'.ξ) ≠ 0 from fun z => o'.2.1 (by rw [← one_mulVec (_ ∘ _), ← d1, ← mulVec_mulVec, ← (low_coeff_comp_mulVec_eq_constant_mulVec s' o'.1).2.2, z, mulVec_zero]))
    have m1 : μ' a = 1 := by simpa using xi a 1 0 0 n
    have := X_pow_dvd_iff.1 (k4 a) 0 two_pos
    rw [map_sub, Pi.add_apply, map_add, show coeff 0 ((B₂.map F *ᵥ y) a) = _ from (co (B₂ a)).1, show ∑ b, ez j (B₂ a b) * v b = _ from (G'.ld u1 (zero_add 1).symm).2 a m1, sv _ fun b z => by have := G'.2.2.2.1 a b 0 0 0 z; push_cast at this; linear_combination m1 - this,
      show ∑ b, cf 0 0 0 (B₂ a b) * (c0 s' *ᵥ (cf 0 0 1 ∘ P.ξ)) b = _ from congrFun (d3 _) a, ← xs, coeff_zero_eq_constantCoeff_apply (e * _), map_mul, Function.comp_apply, f0, eval_origin_eq_coeff_mul_X_pow (i := 1) fun m z => Nat.cast_eq_one.1 (by simpa [m1] using (xi a m 0 0 z).symm : (m : k) = 1)] at this
    exact mul_left_cancel₀ ((map_ne_zero (algebraMap k Ω)).2 n) (by simp at this ⊢; linear_combination -this)
  obtain ⟨t1, t2⟩ := (b3 w).2 w1
  have e1 : ∀ a, μ' a = -1 → t * algebraMap k Ω (c0 B₂ a b₀) + ∑ b, algebraMap k Ω (c0 (s' * g) a b) * ((g'.map (ez j) * p.map (ez j')) *ᵥ w) b = constantCoeff e * algebraMap k Ω (cf 0 0 1 ((s' *ᵥ P'.ξ) a)) := fun a m1 => by
    have := X_pow_dvd_iff.1 (k4 a) 1 one_lt_two
    have z1 : ∀ i : ℕ, μ' a ≠ i := fun i e => one_ne_zero (eq_zero_and_eq_zero_of_natCast_add_eq_zero (k := k) (a := 1) (b := i) (by push_cast; linear_combination m1 - e)).1
    rw [map_sub, Pi.add_apply, map_add, show coeff 1 ((B₂.map F *ᵥ y) a) = _ from (co (B₂ a)).2, Finset.sum_eq_zero fun b _ => (eq_or_ne (v b) 0).elim (fun z => by rw [z, mul_zero]) fun z => (u1 b z).elim fun i e => by
        have : ∀ l, cf l 0 1 (B₂ a b) = 0 := fun l => by_contra fun w => z1 (i + l) (by have := G'.2.2.2.1 a b l 0 1 w; push_cast at this ⊢; linear_combination this + e)
        rw [f1 _ fun l w => (w (this l)).elim, this, map_zero, zero_mul],
      eval_origin_eq_coeff_mul_X_pow (i := 0) fun l z => Nat.cast_eq_zero.1 (by have := G'.2.2.2.1 a b₀ l 0 0 z; push_cast at this; linear_combination m1 - m0 - this : (l : k) = 0), Pi.smul_apply, smul_eq_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, RingHom.map_mulVec,
      coeff_one_mul, Function.comp_apply, f0, f1 _ fun l z => Nat.cast_eq_zero.1 (by have := xi a l 0 1 z; push_cast at this; linear_combination m1 - this : (l : k) = 0), eval_origin_eq_coeff_mul_X_pow (i := 0) fun l z => (z1 l (by simpa using xi a l 0 0 z)).elim,
      show cf 0 0 0 ((s' *ᵥ P'.ξ) a) = 0 from congrFun (low_coeff_comp_mulVec_eq_constant_mulVec s' o'.1).1 a, show (s'.map F).map constantCoeff = s'.map (ez j) from ext fun _ _ => f0 _, show constantCoeff ∘ C ∘ (p.map (ez j') *ᵥ w) = p.map (ez j') *ᵥ w from rfl] at this
    rw [← show _ = ∑ b, algebraMap k Ω (c0 (s' * g) a b) * _ from (ld _ _ t1 ⟨0, by simp⟩).2 a m1, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc s', G.1.1, Matrix.mul_one, ← mulVec_mulVec]
    simp only [map_zero, zero_mul, mul_zero, zero_add, pow_zero, mul_one] at this
    exact (sub_eq_zero.1 this).trans (mul_comm _ _)
  generalize (g'.map (ez j) * p.map (ez j')) *ᵥ w = τ at t1 t2 e1
  have sm : ∀ x : _ → k, (∀ a, x a ≠ 0 → μ' a = -1) → ∑ a with μ' a = -1, algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (c0 s · a)) * algebraMap k Ω (x a) = algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (c0 s *ᵥ x)) := fun x w => by
    rw [Finset.sum_filter_of_ne fun a _ z => w a ((map_ne_zero _).1 (right_ne_zero_of_mul z)), ← sum_mu_column_mul_eq_mu_mulVec, map_sum]; simp only [map_mul]
  have := Finset.sum_congr (s₁ := Finset.univ.filter (μ' · = -1)) rfl fun a m => congrArg (algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (c0 s · a)) * ·) (e1 a (Finset.mem_filter.1 m).2)
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ t, mul_left_comm _ (constantCoeff e)] at this
  rw [← Finset.mul_sum, ← Finset.mul_sum, sm (c0 B₂ · b₀) fun a z => by have := G'.2.2.2.1 a b₀ 0 0 0 z; push_cast at this; linear_combination this + m0, sm _ fun a z => by simpa using xi a 0 0 1 z,
    show (fun a => cf 0 0 1 ((s' *ᵥ P'.ξ) a)) = _ from (low_coeff_comp_mulVec_eq_constant_mulVec s' o'.1).2.1, mulVec_mulVec, d1, one_mulVec, show c0 s *ᵥ (c0 B₂ · b₀) = -(c0 P'.B *ᵥ (c0 s · b₀)) from funext fun a => (congrFun₂ G'.2.2.2.2.1 a b₀).trans (by rw [Matrix.neg_mul]; rfl), mu_eq_dotProduct, dotProduct_neg, ← mu_eq_dotProduct,
    eB, ← eq_neg_of_add_eq_zero_left (o.2.2.2 _ _).2, constant_mulVec_linear_coeff_eq oP o.1, show ∑ a with μ' a = -1, algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (c0 s · a)) * ∑ b, algebraMap k Ω (c0 (s' * g) a b) * τ b = 0 from Eq.trans ?_ t2] at this
  · exact ne (add_self_eq_zero.1 ((map_eq_zero (algebraMap k Ω)).1 (by rw [map_add]; linear_combination j X * this - ht + algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (cf 0 0 1 ∘ P'.ξ)) * e0)))
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => (eq_or_ne (τ b) 0).elim (fun z => by simp [z]) fun z => (t1 b z).elim fun i e => ?_
  have hh := fun a z => weight_eq_add_of_coeff_mul_ne_zero G G' o.1 eP a b i 0 e z
  rw [← Finset.sum_mul]
  by_cases m : μ b = -1
  · rw [sm (c0 (s' * g) · b) fun a z => by simpa [m] using hh a z, show c0 s *ᵥ (c0 (s' * g) · b) = (c0 g · b) from funext fun a => congrFun₂ (show c0 s * c0 (s' * g) = _ by rw [cm, ← Matrix.mul_assoc, d1, Matrix.one_mul]) a b]
  rw [← (G.r0 o.1 b).2.1, show cf 0 0 1 (φ * mu P.ξ (g · b)) = 0 from by_contra fun z => m (by simpa using G.rh z), Finset.sum_eq_zero fun a w => by
    rw [show c0 (s' * g) a b = 0 from by_contra fun z => m (by simpa [(Finset.mem_filter.1 w).2] using (hh a z).symm), map_zero, mul_zero], map_zero]
end ProPGrothendieck.SO.F

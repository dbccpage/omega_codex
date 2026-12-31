import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.WeightRaisingLemmas

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {h r n : ℕ} {β : k} {P Q : GeneratorValueData k h} {μ : Fin h ⊕ Fin h → k} {g g' B : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {φ : PolynomialPowerSeries k⟦X⟧} {j j' : k⟦X⟧ →ₐ[k] Ω}
abbrev ez (j : k⟦X⟧ →ₐ[k] Ω) : PolynomialPowerSeries k⟦X⟧ →+* Ω := j.toRingHom.comp (e0 _)
theorem eval_origin_map_eq (a) : e0 Ω (mp j.toRingHom a) = ez j a := Polynomial.coeff_map j.toRingHom 0
theorem map_eq_coeff_mul_X_pow_of_monomial {a : k⟦X⟧} {i} (H : ∀ m, coeff m a ≠ 0 → m = i) : j a = algebraMap k Ω (coeff i a) * j X ^ i := by
  rw [← j.commutes, ← map_pow, ← map_mul]
  exact congrArg j (PowerSeries.ext fun m => by
    rw [← Algebra.smul_def, coeff_smul, coeff_X_pow]
    split_ifs with o
    · simp [o]
    · simpa using mt (H m) o)
theorem eval_origin_eq_coeff_mul_X_pow {a : PolynomialPowerSeries k⟦X⟧} {i} (H : ∀ m, cf m 0 0 a ≠ 0 → m = i) : ez j a = algebraMap k Ω (cf i 0 0 a) * j X ^ i := by
  rw [show ez j a = j ((coeff 0 a).coeff 0) by rw [coeff_zero_eq_constantCoeff_apply]; rfl]
  exact map_eq_coeff_mul_X_pow_of_monomial (a := (coeff 0 a).coeff 0) H
theorem eval_origin_eq_zero_of_X_dvd {a : PolynomialPowerSeries Ω} (H : X ∣ a) : e0 Ω a = 0 := by obtain ⟨b, rfl⟩ := H; simp [e0]
def e1 (A : Type) [CommRing A] : PolynomialPowerSeries A →+ A := .mk' (fun a => (coeff 1 a).coeff 0) (by simp)
theorem linear_coeff_map_mul_eq {a : PolynomialPowerSeries k⟦X⟧} (H : ∀ i m l, cf i m l a ≠ 0 → i = 0) (o : cf 0 0 0 a = 0) (y) : e1 Ω (mp j.toRingHom a * y) = algebraMap k Ω (cf 0 0 1 a) * e0 Ω y := by
  have a0 := map_eq_coeff_mul_X_pow_of_monomial (j := j) (H · 0 0)
  have a1 := map_eq_coeff_mul_X_pow_of_monomial (j := j) (H · 0 1)
  simp only [e1, e0, mp, AddMonoidHom.mk'_apply, coeff_one_mul, Polynomial.coeff_add, Polynomial.mul_coeff_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, RingHom.comp_apply, Polynomial.constantCoeff_apply]
  rw [show j.toRingHom _ = _ from a1, show j.toRingHom _ = _ from a0, show coeff 0 _ = _ from o]
  simp [cf]
theorem linear_coeff_eq_zero_of_X_sq_dvd {a : PolynomialPowerSeries Ω} (H : X ^ 2 ∣ a) : e1 Ω a = 0 := by simp [e1, X_pow_dvd_iff.1 H 1]
theorem weight_filtration_mulVec {I J A : Type} [Fintype I] [CommRing A] {μ : I → k} {ν : J → k} {m m' : k} {T : Matrix J I A} {y} (u : Up μ m y) (H : ∀ a b (i : ℕ), μ b = m + i → T a b ≠ 0 → ∃ i : ℕ, ν a = m' + i) : Up ν m' (T *ᵥ y) := fun a n =>
  let ⟨b, _, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero n; let ⟨i, e⟩ := u b (right_ne_zero_of_mul o); H a b i e (left_ne_zero_of_mul o)
theorem weight_filtration_sub {I A : Type} [AddGroup A] {μ : I → k} {m : k} {x y : I → A} (u : Up μ m x) (v : Up μ m y) : Up μ m (x - y) := fun a n => by_contra fun c => n (by
  rw [Pi.sub_apply, by_contra fun o => c (u a o), by_contra fun o => c (v a o), sub_zero])
theorem exists_ringHom_constant_coeff_leibniz : ∃ c : PolynomialPowerSeries k⟦X⟧ →+* k, ⇑c = cf 0 0 0 ∧ ∀ a b : PolynomialPowerSeries k⟦X⟧, cf 0 0 1 (a * b) = cf 0 0 1 a * c b + cf 0 0 1 b * c a ∧ cf 1 0 0 (a * b) = cf 1 0 0 a * c b + cf 1 0 0 b * c a :=
  ⟨constantCoeff.comp (e0 _), funext fun a => by simp [cf, e0], fun a b => by simp [cf, e0, coeff_one_mul]⟩
theorem low_coeff_comp_mulVec_eq_constant_mulVec {I J : Type} [Fintype I] (T : Matrix J I (PolynomialPowerSeries k⟦X⟧)) {y} (o : cf 0 0 0 ∘ y = 0) : cf 0 0 0 ∘ (T *ᵥ y) = 0 ∧ cf 0 0 1 ∘ (T *ᵥ y) = T.map (cf 0 0 0) *ᵥ (cf 0 0 1 ∘ y) ∧ cf 1 0 0 ∘ (T *ᵥ y) = T.map (cf 0 0 0) *ᵥ (cf 1 0 0 ∘ y) := by
  obtain ⟨c, e, l⟩ := exists_ringHom_constant_coeff_leibniz (k := k)
  rw [← e] at o ⊢
  have o' : ∀ b, c (y b) = 0 := congrFun o
  exact ⟨(ringHom_comp_mulVec_eq_map_mulVec c T y).trans (by rw [o, mulVec_zero]), funext fun a => (map_sum (cl 0 0 1) _ _).trans (Finset.sum_congr rfl fun b _ => (l _ _).1.trans (by simp [o', mul_comm])),
    funext fun a => (map_sum (cl 1 0 0) _ _).trans (Finset.sum_congr rfl fun b _ => (l _ _).2.trans (by simp [o', mul_comm]))⟩
theorem map_mul_mu_mulVec_eq_sum (ξ) (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) (φ : PolynomialPowerSeries k⟦X⟧) {S : Type} [CommRing S] (f : PolynomialPowerSeries k⟦X⟧ →+* S) (y) : f φ * mu (f ∘ ξ) (g.map f *ᵥ y) = ∑ b, f (φ * mu ξ (g · b)) * y b := by
  simp only [map_mul, ← mu_comp_comp_eq_map_mu]
  simp only [mu_eq_dotProduct, dotProduct_mulVec, mul_assoc, ← Finset.mul_sum]; rfl
variable [CharZero k] {ν : Fin r → k} {p q B'}
theorem WeightRaisingCondition.r0 (G : WeightRaisingCondition n β P μ g g' B φ) (o : cf 0 0 0 ∘ P.ξ = 0) (b) : cf 0 0 0 (φ * mu P.ξ (g · b)) = 0 ∧ cf 0 0 1 (φ * mu P.ξ (g · b)) = mu (cf 0 0 1 ∘ P.ξ) (c0 g · b) ∧ cf 1 0 0 (φ * mu P.ξ (g · b)) = mu (cf 1 0 0 ∘ P.ξ) (c0 g · b) := by
  obtain ⟨c, e, l⟩ := exists_ringHom_constant_coeff_leibniz (k := k)
  have o' : ∀ b, c (P.ξ b) = 0 := congrFun (e ▸ o)
  have z : c (mu P.ξ (g · b)) = 0 := by simp [mu, o']
  have u : c φ = 1 := e ▸ G.2.1
  rw [(l _ _).1, (l _ _).2, z, u, ← e, map_mul, z]
  simp only [mu, cf_eq_cl, map_sum, map_sub]
  simp [← cf_eq_cl, l, o', e]
omit [CharZero k] in
theorem WeightRaisingCondition.un (G : WeightRaisingCondition n β P μ g g' B φ) : IsUnit (ez j φ) := IsUnit.map j (isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ (by simpa [cf, e0] using G.2.1.trans_ne one_ne_zero)))
theorem WeightRaisingCondition.cy (G : WeightRaisingCondition n β P μ g g' B φ) (o : cf 0 0 0 ∘ P.ξ = 0) {y} (u : Up μ (-1) y) : mu (ez j ∘ P.ξ) (g.map (ez j) *ᵥ y) = 0 := by
  refine (mul_eq_zero.1 ((map_mul_mu_mulVec_eq_sum P.ξ g φ (ez j) y).trans (Finset.sum_eq_zero fun b _ => by_contra fun z => ?_))).resolve_left G.un.ne_zero
  obtain ⟨i, e⟩ := u b (right_ne_zero_of_mul z)
  refine left_ne_zero_of_mul z ((eval_origin_eq_coeff_mul_X_pow (i := 0) fun m a => ?_).trans (by rw [(G.r0 o b).1, map_zero, zero_mul]))
  have : ((i + m : ℕ) : k) = 0 := by push_cast; linear_combination G.rh a - e
  rw [Nat.cast_eq_zero] at this; omega
theorem intertwining_at_origin_and_exists_smul_eq_sub (lz : ResidueMapsRaiseWeight) (j0 : j X ≠ 0) (jj : j' X = j X) (oP : P.IsCocycleOperatorPair 0 (8 * h + 8)) (oQ : Q.IsCocycleOperatorPair 0 (8 * h + 8)) (o : cf 0 0 0 ∘ P.ξ = 0) (go : cf 0 0 0 ∘ Q.ξ ≠ 0) (eq : P.AgreeAfterMaps Q (mp j.toRingHom) (mp j'.toRingHom))
    (G : WeightRaisingCondition (8 * h + 8) 0 P μ g g' B φ) (H : Q.IsGradedCohomologyBasis 0 (8 * h + 8) ν p q B') {u u'} (hu : u = q.map (ez j') * g.map (ez j)) (hu' : u' = g'.map (ez j) * p.map (ez j')) : (∀ y, Up μ 1 y → Up ν 1 (u *ᵥ y)) ∧
    Up ν 1 (u *ᵥ (algebraMap k Ω ∘ cf 0 0 1 ∘ (g' *ᵥ P.ξ))) ∧ (∀ x, (Up ν 0 x → Up μ 0 (u' *ᵥ x)) ∧ (Up ν (-1) x → Up μ (-1) (u' *ᵥ x) ∧ ∑ b, algebraMap k Ω (mu (cf 0 0 1 ∘ P.ξ) (c0 g · b)) * (u' *ᵥ x) b = 0)) ∧ u * u' = 1 ∧
    Up μ 1 (ez j ∘ (g' *ᵥ P.ξ)) ∧ ∀ y, mu (ez j ∘ P.ξ) (g.map (ez j) *ᵥ y) = 0 → B'.map (ez j') *ᵥ (u *ᵥ y) = u *ᵥ (B.map (ez j) *ᵥ y) ∧ ∃ c : Ω, c • (ez j ∘ (g' *ᵥ P.ξ)) = y - u' *ᵥ (u *ᵥ y) := by
  obtain ⟨l1, l2, ⟨i, un⟩, l3⟩ := X_dvd_intertwining_defect_mulVec lz j0 jj oP oQ go rfl rfl eq G H
  have m : ∀ (j : k⟦X⟧ →ₐ[k] Ω) {I J : Type} (T : Matrix I J _), T.map (ez j) = (T.map (mp j.toRingHom)).map (e0 Ω) := fun j _ _ T => ext fun _ _ => (eval_origin_map_eq _).symm
  have m' : ∀ (j : k⟦X⟧ →ₐ[k] Ω) (ξ : Fin h ⊕ Fin h → _), ez j ∘ ξ = e0 Ω ∘ mp j.toRingHom ∘ ξ := fun j ξ => funext fun _ => (eval_origin_map_eq _).symm
  have gg : ∀ {S : Type} [CommRing S] (f : PolynomialPowerSeries k⟦X⟧ →+* S), g.map f * g'.map f = 1 ∧ g'.map f * g.map f = 1 := fun f => by simp [← Matrix.map_mul, G.1]
  have x2 : ∀ {a : PolynomialPowerSeries Ω}, X ^ 2 ∣ a → e0 Ω a = 0 := fun a => eval_origin_eq_zero_of_X_dvd ((dvd_pow_self _ two_ne_zero).trans a)
  have h1 := hu
  have h2 := hu'
  rw [m, m, ← Matrix.map_mul] at h1 h2
  have xi := fun b i m l => G.xi oP.2.1 (b := b) (i := i) (m := m) (j := l)
  simp only [mul_zero, sub_zero] at xi
  have η0 := (low_coeff_comp_mulVec_eq_constant_mulVec g' o).1
  have lo : ∀ {a b} {t : k}, (∀ i : ℕ, ∃ l : ℕ, (i : k) = t + l) → ∀ i : ℕ, ν b = t + i → (¬ ∃ i : ℕ, μ a = t + i) → X ^ 2 ∣ (g'.map (mp j.toRingHom) * p.map (mp j'.toRingHom)) a b := fun s i e c =>
    (l2 _ _ fun ⟨l, d⟩ => c (d ▸ s l)).resolve_right fun ⟨l, d⟩ => c ⟨i + l, by rw [d, e, Nat.cast_add, add_assoc]⟩
  have s1 : ∀ i : ℕ, ∃ l : ℕ, (i : k) = -1 + l := fun i => ⟨i + 1, by simp⟩
  refine ⟨fun y a => weight_filtration_mulVec a fun a b i e z => ((l1 a b ⟨1 + i, by simp [e]⟩).resolve_left fun d => z (h1 ▸ x2 d)).elim fun l d => ⟨i + l, by rw [d, e, Nat.cast_add, add_assoc]⟩, fun a z => by_contra fun c => z ?_,
    fun x => ⟨fun a => weight_filtration_mulVec a fun a b i e z => by_contra fun c => z (h2 ▸ x2 (lo (fun i => ⟨i, by simp⟩) i e c)), fun w => ⟨weight_filtration_mulVec w fun a b i e z => by_contra fun c => z (h2 ▸ x2 (lo s1 i e c)), ?_⟩⟩, ?_, fun b z => by_contra fun c => z ?_, fun y w => ⟨?_, ?_⟩⟩
  · have := congrArg (e1 Ω) (show ((q.map (mp j'.toRingHom) * g.map (mp j.toRingHom)) *ᵥ (mp j.toRingHom ∘ (g' *ᵥ P.ξ))) a = 0 by
      rw [ringHom_comp_mulVec_eq_map_mulVec, mulVec_mulVec, Matrix.mul_assoc, (gg _).1, Matrix.mul_one, eq.1, ← ringHom_comp_mulVec_eq_map_mulVec, H.2.2.1]; exact map_zero _)
    rw [map_zero, mulVec, dotProduct, map_sum] at this
    rw [mulVec, dotProduct]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) this
    by_cases d : μ b = 0
    · rw [mul_comm, mul_comm (_ : PolynomialPowerSeries Ω), Function.comp_apply (f := mp j.toRingHom), linear_coeff_map_mul_eq (fun i m l z => Nat.cast_eq_zero.1 ((xi b i m l z).symm.trans d)) (congrFun η0 b), h1]; rfl
    rw [Function.comp_apply, Function.comp_apply, by_contra fun z => d ((xi b 0 0 1 z).trans Nat.cast_zero), map_zero, mul_zero]
    by_cases t : (g' *ᵥ P.ξ) b = 0
    · simp [t]
    obtain ⟨i, e⟩ : ∃ i : ℕ, μ b = i := by_contra fun s => t (polynomialPowerSeries_ext_cf fun i m l => by_contra fun z => s ⟨i, xi b i m l fun o => z (o.trans (map_zero (cl i m l)).symm)⟩)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i) (by rintro rfl; exact d (e.trans Nat.cast_zero))
    exact (linear_coeff_eq_zero_of_X_sq_dvd (((l1 a b ⟨_, e⟩).resolve_right fun ⟨l, s⟩ => c ⟨i + l, by rw [s, e]; push_cast; ring⟩).mul_right _)).symm
  · have := congrArg (e1 Ω) (map_mul_mu_mulVec_eq_sum P.ξ g φ (mp j.toRingHom) ((g'.map (mp j.toRingHom) * p.map (mp j'.toRingHom)) *ᵥ (algebraMap Ω _ ∘ x)))
    rw [mulVec_mulVec, ← Matrix.mul_assoc, (gg _).1, Matrix.one_mul, eq.1, mu_eq_dotProduct, dotProduct_mulVec, show mv (mp j'.toRingHom ∘ Q.ξ) ᵥ* p.map (mp j'.toRingHom) = 0 from funext fun b => (mu_eq_dotProduct _ (mp j'.toRingHom ∘ (p · b))).symm.trans ((mu_comp_comp_eq_map_mu ..).trans (by rw [(H.2.2.2.2.2 b).1, map_zero]; rfl)),
      zero_dotProduct, mul_zero, map_zero, map_sum] at this
    refine (Finset.sum_congr rfl fun b _ => ?_).trans this.symm
    have rh := fun i m l => G.rh (b := b) (i := i) (m := m) (j := l)
    by_cases d : ∃ i : ℕ, μ b = -1 + i
    · obtain ⟨i, d⟩ := d
      rw [linear_coeff_map_mul_eq (fun s m l z => by have : ((i + s : ℕ) : k) = 0 := (by push_cast; linear_combination rh s m l z - d); rw [Nat.cast_eq_zero] at this; omega) (G.r0 o b).1, (G.r0 o b).2.1, (e0 Ω).map_mulVec, h2]
      congr 2
      exact funext fun c => by simp [e0, PowerSeries.algebraMap_apply]
    rw [← (G.r0 o b).2.1, show cf 0 0 1 (φ * mu P.ξ (g · b)) = 0 from by_contra fun z => d ⟨0, by simpa using rh 0 0 1 z⟩, map_zero, zero_mul]
    refine (linear_coeff_eq_zero_of_X_sq_dvd (Dvd.dvd.mul_left ?_ _)).symm
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun c _ => ?_
    by_cases t : x c = 0
    · simp [t]
    exact (w c t).elim fun i e => (lo s1 i e d).mul_right _
  · rw [hu, hu', Matrix.mul_assoc, ← Matrix.mul_assoc (g.map _), (gg _).1, Matrix.one_mul, ← Matrix.map_mul, H.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  · refine (eval_origin_eq_coeff_mul_X_pow (i := 0) fun m a => by_contra fun s => c ?_).trans (by rw [show cf 0 0 0 ((g' *ᵥ P.ξ) b) = 0 from congrFun η0 b, map_zero, zero_mul])
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero s
    exact ⟨m, by rw [xi b _ _ _ a]; push_cast; ring⟩
  · have := mem_of_mu_map_eq_zero_of_isUnit (e0 Ω) (ξ := mp j.toRingHom ∘ P.ξ) (un.map _) (LinearMap.ker ((B'.map (ez j') * u - u * B.map (ez j)) * g'.map (ez j)).mulVecLin) (fun z a => funext fun c => by
      have := eval_origin_eq_zero_of_X_dvd (l3 (g'.map (mp j.toRingHom) *ᵥ z) (by rwa [mulVec_mulVec, (gg _).1, one_mulVec]) c)
      rw [mulVec_mulVec, (e0 Ω).map_mulVec, Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul (M := B.map _), ← h1, ← m, ← m, ← m] at this
      exact this) (m' j _ ▸ w)
    rwa [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, (gg _).2, Matrix.mul_one, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec] at this
  have e : ez j ∘ P.ξ = ez j' ∘ Q.ξ := by rw [m', m', eq.1]
  obtain ⟨c, t⟩ := Submodule.mem_span_singleton.1 (mem_of_mu_map_eq_zero_of_isUnit (ez j') (i := i) ((congrFun e i).subst ((eval_origin_map_eq (j := j) (P.ξ i)).subst (un.map (e0 Ω)))) (Submodule.comap (.id - (p.map (ez j')).mulVecLin ∘ₗ (q.map (ez j')).mulVecLin) (Ω ∙ ez j' ∘ Q.ξ))
    (fun y a => (H.2.2.2.1 y a).elim fun c e => Submodule.mem_span_singleton.2 ⟨ez j' c, show _ = ez j' ∘ y - p.map (ez j') *ᵥ (q.map (ez j') *ᵥ (ez j' ∘ y)) by
      rw [← ringHom_comp_mulVec_eq_map_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec]
      exact funext fun a => eq_sub_of_add_eq' ((congrArg _ (map_mul _ _ _).symm).trans ((map_add _ _ _).symm.trans (congrArg (ez j') (congrFun e a).symm)))⟩) (e ▸ w))
  refine ⟨c, ?_⟩
  rw [ringHom_comp_mulVec_eq_map_mulVec, ← mulVec_smul, e, t, hu, hu', ← mulVec_mulVec, ← mulVec_mulVec]
  exact (mulVec_sub ..).trans (congrArg (· - _) (show _ *ᵥ (_ *ᵥ y) = y by rw [mulVec_mulVec, (gg _).2, one_mulVec]))
end ProPGrothendieck.SO.F

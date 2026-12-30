import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors

set_option linter.unusedSimpArgs false
noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {h r n : ℕ} {β : k} {P Q : GeneratorValueData k h} {μ : Fin h ⊕ Fin h → k} {g g' B : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {φ : PolynomialPowerSeries k⟦X⟧}
variable (P β n μ g g' B φ) in
def WeightRaisingCondition : Prop := (g * g' = 1 ∧ g' * g = 1) ∧ cf 0 0 0 φ = 1 ∧ (∀ b, P.th β (g · b) = μ b • (g · b) ∧ D0 (-1) β (φ * mu P.ξ (g · b)) = (μ b + 1) • (φ * mu P.ξ (g · b))) ∧
  IsMatrixOfWeight β 1 μ μ B ∧ c0 g * c0 B = -c0 P.B * c0 g ∧ ∀ y, mu P.ξ (g *ᵥ y) = 0 → ∀ a b z, z = P.de β (g *ᵥ y) - g *ᵥ ((fun i => (1 - β) • (X * dw (y i))) + B *ᵥ y) → X ^ n ∣ z a * P.ξ b - z b * P.ξ a
theorem WeightRaisingCondition.xi (G : WeightRaisingCondition n β P μ g g' B φ) (o : P.th β P.ξ = 0) {b i m j} (z : cf i m j ((g' *ᵥ P.ξ) b) ≠ 0) : μ b = i - j * β := by
  have := congrArg (g' *ᵥ ·) (operator_mulVec_eigenbasis_eq P β (fun b => (G.2.2.1 b).1) (g' *ᵥ P.ξ))
  simp only [mulVec_mulVec, G.1.1, G.1.2, one_mulVec, o, mulVec_zero] at this
  have := (weight_eq_of_D0_eigenvector (c := -μ b) (fun i m => by rw [eq_neg_of_add_eq_zero_left (congrFun this b).symm, ← neg_smul, cf_eq_cl, map_smul]; rfl) z).1
  linear_combination this
theorem WeightRaisingCondition.rh (G : WeightRaisingCondition n β P μ g g' B φ) {b i m j} (z : cf i m j (φ * mu P.ξ (g · b)) ≠ 0) : μ b = j * β - i - 1 := by
  have := (weight_eq_of_D0_eigenvector (c := μ b + 1) (fun i m => by rw [(G.2.2.1 b).2, cf_eq_cl, map_smul]; rfl) z).1
  linear_combination -this
omit [CharZero k] in
theorem ringHom_comp_mulVec_eq_map_mulVec {R S I J : Type} [CommRing R] [CommRing S] [Fintype I] (f : R →+* S) (T : Matrix J I R) (y) : f ∘ (T *ᵥ y) = T.map f *ᵥ (f ∘ y) := funext (f.map_mulVec T y)
theorem mu_comp_comp_eq_map_mu {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ξ z : Fin h ⊕ Fin h → R) : mu (f ∘ ξ) (f ∘ z) = f (mu ξ z) := by simp [mu]
omit [CharZero k] in
theorem mp_algebraMap (j : k⟦X⟧ →ₐ[k] Ω) (c : k) : mp j.toRingHom (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply, mp, map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
  exact congrArg _ (congrArg _ (j.commutes c))
variable {j j' : k⟦X⟧ →ₐ[k] Ω} {ν : Fin r → k} {p q B'}
set_option maxHeartbeats 800000 in
theorem X_dvd_intertwining_defect_mulVec (lz : ResidueMapsRaiseWeight) (j0 : j X ≠ 0) (jj : j' X = j X) (oP : P.IsCocycleOperatorPair 0 (8 * h + 8)) (oQ : Q.IsCocycleOperatorPair 0 (8 * h + 8)) (go : cf 0 0 0 ∘ Q.ξ ≠ 0) {f f'} (hf : f = mp j.toRingHom) (hf' : f' = mp j'.toRingHom) (eq : P.AgreeAfterMaps Q f f')
    (G : WeightRaisingCondition (8 * h + 8) 0 P μ g g' B φ) (H : Q.IsGradedCohomologyBasis 0 (8 * h + 8) ν p q B') : (∀ a b, (∃ i : ℕ, μ b = i) → X ^ 2 ∣ (q.map f' * g.map f) a b ∨ ∃ i : ℕ, ν a = μ b + i) ∧
    (∀ a b, (¬ ∃ i : ℕ, μ a = i) → X ^ 2 ∣ (g'.map f * p.map f') a b ∨ ∃ i : ℕ, μ a = ν b + i) ∧ (∃ i, IsUnit (f (P.ξ i))) ∧
    ∀ y, mu (f ∘ P.ξ) (g.map f *ᵥ y) = 0 → ∀ a, X ∣ ((B'.map f' * (q.map f' * g.map f) - q.map f' * g.map f * B.map f) *ᵥ y) a := by
  classical
  obtain ⟨i, u⟩ := Function.ne_iff.1 go
  replace u := (isUnit_of_cf_ne_zero_of_cf_succ_eq_zero u fun a m => (oQ.1 i i a m).2.2).map f'
  have u1 : IsUnit (f (P.ξ i)) := (congrFun eq.1 i).symm.subst u
  obtain ⟨W, w0, w1, w2⟩ : ∃ W : PolynomialPowerSeries Ω, IsUnit W ∧ f (ww k) = W ∧ f' (ww k) = W := ⟨C (.C (j X)), (j0.isUnit.map _).map _, by simp [hf, mp], by simp [hf', mp, jj]⟩
  have x1 : f X = X ∧ (∀ a, f (dv _ a) = dv _ (f a)) ∧ ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) := hf ▸ ⟨map_X _, fun a => (map_mul _ _ _).trans (congrArg₂ _ (map_X _) (mp_Dv_zero ..)), mp_algebraMap _⟩
  have x2 : f' X = X ∧ (∀ a, f' (dv _ a) = dv _ (f' a)) ∧ ∀ c, f' (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) := hf' ▸ ⟨map_X _, fun a => (map_mul _ _ _).trans (congrArg₂ _ (map_X _) (mp_Dv_zero ..)), mp_algebraMap _⟩
  clear hf hf'
  let M := (X : PolynomialPowerSeries Ω) • P.A.map f + W • P.B.map f
  let N := MultiplesModulo ((X : PolynomialPowerSeries Ω) ^ (8 * h + 8)) (f ∘ P.ξ)
  let D {I : Type} [DecidableEq I] (μ : I → k) (B : Matrix I I (PolynomialPowerSeries Ω)) := diagonal (fun b => X * algebraMap Ω (PolynomialPowerSeries Ω) (algebraMap k Ω (μ b))) + W • B
  have re : ∀ (P : GeneratorValueData k h) (f : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries Ω), f X = X → (∀ a, f (dv _ a) = dv _ (f a)) → f (ww k) = W → ∀ z, dv _ ∘ (f ∘ z) - ((X : PolynomialPowerSeries Ω) • P.A.map f + W • P.B.map f) *ᵥ (f ∘ z) = f ∘ ((X : PolynomialPowerSeries k⟦X⟧) • P.th 0 z + ww k • P.de 0 z) := fun P f a b c z => by
    rw [X_smul_add_smul_derivation_eq_sub_mulVec, show (X : PolynomialPowerSeries Ω) • P.A.map f + W • P.B.map f = ((X : PolynomialPowerSeries k⟦X⟧) • P.A + ww k • P.B).map f from ext fun _ _ => by simp [a, ← c], ← ringHom_comp_mulVec_eq_map_mulVec]
    exact funext fun i => by simp [b]
  have gg : g.map f * g'.map f = 1 ∧ g'.map f * g.map f = 1 := by simp [← Matrix.map_mul, G.1]
  have eP : ∀ y, mu (f ∘ P.ξ) (g.map f *ᵥ y) = 0 → dv _ ∘ (g.map f *ᵥ y) - M *ᵥ (g.map f *ᵥ y) - g.map f *ᵥ (dv _ ∘ y + D μ (B.map f) *ᵥ y) ∈ N := fun y o => by
    have e : ∀ y, dv _ ∘ (g.map f *ᵥ y) - M *ᵥ (g.map f *ᵥ y) - g.map f *ᵥ (dv _ ∘ y + D μ (B.map f) *ᵥ y) = (((g.map f).map (dv _) - M * g.map f - g.map f * D μ (B.map f)) * g'.map f).mulVecLin (g.map f *ᵥ y) := fun y => by
      rw [mulVecLin_apply, mulVec_mulVec y (_ * _), Matrix.mul_assoc, gg.2, Matrix.mul_one, dv_comp_mulVec, sub_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec]; abel
    rw [e]
    refine mem_of_mu_map_eq_zero_of_isUnit f u1 (N.comap _) (fun z a => ?_) o
    obtain ⟨y, rfl⟩ : ∃ y, z = g *ᵥ y := ⟨g' *ᵥ z, by rw [mulVec_mulVec, G.1.1, one_mulVec]⟩
    rw [Submodule.mem_comap, ringHom_comp_mulVec_eq_map_mulVec, ← e, ← ringHom_comp_mulVec_eq_map_mulVec, re P f x1.1 x1.2.1 w1, operator_mulVec_eigenbasis_eq P 0 fun b => (G.2.2.1 b).1]
    obtain ⟨z, hz⟩ : ∃ z, z = _ := ⟨_, rfl⟩
    have b := fun a' => map_dvd f (G.2.2.2.2.2 y a a' i z hz)
    rw [← sub_eq_iff_eq_add.1 hz.symm |>.symm, show dv _ ∘ f ∘ y + D μ (B.map f) *ᵥ (f ∘ y) = f ∘ ((X : PolynomialPowerSeries k⟦X⟧) • (fun b => D0 (-1) 0 (y b) + μ b • y b) + ww k • ((fun i => (1 - (0 : k)) • (X * dw (y i))) + B *ᵥ y)) from funext fun c => by
      simp only [D, add_mulVec, smul_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec, Pi.add_apply, mulVec_diagonal, Function.comp, ← x1.2.1, ← x1.2.2, Pi.smul_apply, smul_eq_mul, ← w1]
      rw [← x1.1, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
      exact congrArg f (by simp [D0, dv, Algebra.smul_def]; ring), ← ringHom_comp_mulVec_eq_map_mulVec]
    refine Set.mem_of_eq_of_mem (funext fun c => ?_) (N.smul_mem W (mem_multiplesModulo_of_dvd_minors (e := f ∘ z) u1 fun a => by simpa [x1.1] using b a))
    simp [mulVec_add, mulVec_smul, ← w1]
  have Z : ∀ z, mu (f ∘ P.ξ) z = 0 → ∃ c : PolynomialPowerSeries Ω, c • (f ∘ P.ξ) = z - p.map f' *ᵥ (q.map f' *ᵥ z) := fun z o => Submodule.mem_span_singleton.1 (by
    rw [eq.1] at o ⊢
    refine mem_of_mu_map_eq_zero_of_isUnit f' u (Submodule.comap (.id - (p.map f').mulVecLin ∘ₗ (q.map f').mulVecLin) (PolynomialPowerSeries Ω ∙ f' ∘ Q.ξ)) (fun y a => (H.2.2.2.1 y a).elim fun c e => Submodule.mem_span_singleton.2 ⟨f' c, ?_⟩) o
    show _ = f' ∘ y - p.map f' *ᵥ (q.map f' *ᵥ (f' ∘ y))
    rw [← ringHom_comp_mulVec_eq_map_mulVec, ← ringHom_comp_mulVec_eq_map_mulVec]
    exact funext fun a => eq_sub_of_add_eq' (by simpa using congrArg f' (congrFun e a).symm))
  have q0 : q.map f' *ᵥ (f ∘ P.ξ) = 0 := by rw [eq.1, ← ringHom_comp_mulVec_eq_map_mulVec, H.2.2.1]; exact funext fun _ => map_zero f'
  have qp : q.map f' * p.map f' = 1 := by rw [← Matrix.map_mul, H.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have pz : ∀ b, mu (f ∘ P.ξ) (f' ∘ (p · b)) = 0 := fun b => by rw [eq.1, mu_comp_comp_eq_map_mu, (H.2.2.2.2.2 b).1, map_zero]
  have eQ : ∀ y, dv _ ∘ (p.map f' *ᵥ y) - M *ᵥ (p.map f' *ᵥ y) - p.map f' *ᵥ (dv _ ∘ y + D ν (B'.map f') *ᵥ y) ∈ N := fun y => by
    have : ∀ b, (((p.map f').map (dv _) - M * p.map f' - p.map f' * D ν (B'.map f')) · b) ∈ N := fun b => by
      obtain ⟨b1, b2, b3⟩ := H.2.2.2.2.2 b
      obtain ⟨m, o⟩ := oQ.2.2.2
      obtain ⟨c, e⟩ := H.2.2.2.1 ((X : PolynomialPowerSeries k⟦X⟧) • Q.th 0 (p · b) + ww k • Q.de 0 (p · b)) (by rw [mu_eq_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul, ← mu_eq_dotProduct, ← mu_eq_dotProduct, (o _ b1).1, (o _ b1).2.1]; simp)
      have t := re Q f' x2.1 x2.2.1 w2 (p · b)
      rw [e, add_mulVec, smul_mulVec, smul_mulVec, ← (eq.2 _ (pz b)).1, ← (eq.2 _ (pz b)).2, ← smul_mulVec, ← smul_mulVec, ← add_mulVec, mulVec_add, mulVec_smul, mulVec_smul, b2] at t
      refine ⟨f' c, fun a => ?_⟩
      convert Finset.dvd_sum (s := .univ) fun d _ => (map_dvd f' (b3 d)).mul_left (f' (p a d) * W) using 1
      · rw [map_pow, x2.1]
      refine (congrArg (· - (p.map f' * D ν (B'.map f')) a b - f' c * (f ∘ P.ξ) a) (congrFun t a)).trans ?_
      generalize q *ᵥ Q.de 0 _ = v
      simp [eq.1, D, Matrix.mul_add, mul_apply, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply, x2.1, x2.2.2, ← w2, mul_sub, mul_assoc, diagonal_apply, Finset.mul_sum, mul_left_comm]
      rw [show f (P.ξ a) = f' (Q.ξ a) from congrFun eq.1 a]; ring
    refine Set.mem_of_eq_of_mem ?_ (N.sum_mem (t := .univ) fun b _ => N.smul_mem (y b) (this b))
    refine Eq.trans (b := ((p.map f').map (dv _) - M * p.map f' - p.map f' * D ν (B'.map f')) *ᵥ y) ?_ (funext fun a => by rw [Finset.sum_apply, mulVec, dotProduct]; exact Finset.sum_congr rfl fun b _ => mul_comm _ (y b))
    rw [dv_comp_mulVec, sub_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec]; abel
  have e1 : ∀ y, mu (f ∘ P.ξ) (g.map f *ᵥ y) = 0 → ∀ a, X ^ (8 * h + 8) ∣ (((q.map f' * g.map f).map (dv _) + D ν (B'.map f') * (q.map f' * g.map f) - q.map f' * g.map f * D μ (B.map f)) *ᵥ y) a := fun y o a => by
    obtain ⟨c, e⟩ := Z _ o
    have r0 := re P f x1.1 x1.2.1 w1 P.ξ
    rw [oP.2.1, oP.2.2.1, smul_zero, smul_zero, add_zero] at r0
    have t : dv _ ∘ (c • (f ∘ P.ξ)) - M *ᵥ (c • (f ∘ P.ξ)) ∈ N := ⟨dv _ c, fun a => by
      have := congrFun r0 a
      rw [mulVec_smul]
      simp only [dv, AddMonoidHom.mk'_apply, Function.comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Dv_mul₂, Pi.zero_apply, map_zero] at this ⊢
      exact Dvd.intro 0 (by linear_combination -c * this)⟩
    obtain ⟨d, t⟩ := mulVec_mem_Nx (q.map f') (N.sub_mem (N.sub_mem (eP y o) (eQ (q.map f' *ᵥ (g.map f *ᵥ y)))) t)
    refine (t a).trans (dvd_of_eq (Eq.symm ?_))
    rw [q0, Pi.zero_apply, mul_zero, sub_zero, e, mulVec_sub M, show ∀ a b : _ → PolynomialPowerSeries Ω, dv Ω ∘ (a - b) = dv Ω ∘ a - dv Ω ∘ b from fun a b => funext fun _ => map_sub _ _ _,
      show ∀ a b c d e f : Fin h ⊕ Fin h → PolynomialPowerSeries Ω, a - b - c - (d - e - f) - (a - d - (b - e)) = f - c from fun _ _ _ _ _ _ => by abel, mulVec_sub, mulVec_mulVec, qp, one_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, dv_comp_mulVec,
      mulVec_add, mulVec_mulVec, sub_mulVec, add_mulVec]
    exact congrFun (by abel) a
  have hw : ∀ {I : Type} {μ : I → k} {B} (f : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries Ω), IsMatrixOfWeight 0 1 μ μ B → ∀ a b, -W * f (B a b) ≠ 0 → ∃ i : ℕ, μ a = μ b + 1 + i := fun f o a b n => exists_weight_eq_add_succ_of_entry_ne_zero o fun z => n (by simp [z])
  have cd : ∀ (s : _ → Prop) [Fintype {a // s a}], Fintype.card {a : Fin h ⊕ Fin h // s a} ≤ h + h := fun s _ => (Fintype.card_subtype_le s).trans (by simp)
  have sb : ∀ (s : Fin h ⊕ Fin h → Prop) [Fintype {a // s a}] (F : _ → PolynomialPowerSeries Ω), (∀ c, F c ≠ 0 → s c) → ∑ c : {a // s a}, F c = ∑ c, F c := fun s _ F o =>
    (Finset.sum_subtype (Finset.univ.filter s) (by simp) F).symm.trans (Finset.sum_filter_of_ne fun c _ => o c)
  have hr := H.1
  refine ⟨fun a b m => lz k Ω _ {b // ∃ i : ℕ, μ b = i} ν (μ ·) (of fun a b => -W * f' (B' a b)) (of fun a b => -W * f (B a b)) (of fun a b => (q.map f' * g.map f) a b) 2 (hw f' H.2.2.2.2.1) (fun a b => hw f G.2.2.2.1 a b) (fun a b => ?_) a ⟨b, m⟩,
    fun a b m => lz k Ω {a // ¬ ∃ i : ℕ, μ a = i} _ (μ ·) ν (of fun a b => -W * f (B a b)) (of fun a b => -W * f' (B' a b)) (of fun a b => (g'.map f * p.map f') a b) 2 (fun a b => hw f G.2.2.2.1 a b) (hw f' H.2.2.2.2.1) (fun a b => ?_) ⟨a, m⟩ b,
    ⟨i, u1⟩, fun y o a => w0.dvd_mul_left.1 ?_⟩
  · refine (pow_dvd_pow _ (by have := cd fun b => ∃ i : ℕ, μ b = i; rw [Fintype.card_fin]; omega : _ ≤ 8 * h + 8)).trans ?_
    have : mu P.ξ (g · b) = 0 := (mul_eq_zero.1 (polynomialPowerSeries_ext_cf fun i m j => by_contra fun z => by
      obtain ⟨c, e⟩ := b.2
      have := G.rh (fun o => z (o.trans (map_zero (cl i m j)).symm))
      exact Nat.cast_add_one_ne_zero (R := k) (c + i) (by push_cast; linear_combination this - e) : φ * _ = 0)).resolve_left fun z => by simpa [z, cf] using G.2.1
    refine (e1 (Pi.single b.1 1) (by rw [mulVec_single_one]; exact (mu_comp_comp_eq_map_mu f _ _).trans (by rw [show mu P.ξ _ = 0 from this, map_zero])) a).trans (dvd_of_eq (Eq.symm ?_))
    generalize q.map f' * g.map f = u
    have s : ∑ c : {b // ∃ i : ℕ, μ b = i}, u a c * (-W * f (B c b)) = ∑ c, u a c * (-W * f (B c b)) := sb _ (fun c => u a c * (-W * f (B c b))) fun c z =>
      let ⟨i, e⟩ := hw f G.2.2.2.1 c b (right_ne_zero_of_mul z); let ⟨i', e'⟩ := b.2; ⟨i' + 1 + i, by push_cast; rw [e, e']⟩
    simp only [mulVec_single_one, Matrix.sub_apply, col_apply, D, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, diagonal_mul, mul_diagonal, Pi.sub_apply, Pi.add_apply, Function.comp]
    simp only [mul_apply, of_apply, s]
    simp only [Matrix.smul_apply, smul_eq_mul, map_apply, dv, AddMonoidHom.mk'_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [Algebra.smul_def, map_sub, map_sub]
    ring
  · refine (pow_dvd_pow _ (by have := cd fun b => ¬ ∃ i : ℕ, μ b = i; rw [Fintype.card_fin]; omega : _ ≤ 8 * h + 8)).trans ?_
    have e : g.map f *ᵥ ((g'.map f * p.map f') *ᵥ Pi.single b 1) = p.map f' *ᵥ Pi.single b 1 := by rw [mulVec_mulVec, ← Matrix.mul_assoc, gg.1, Matrix.one_mul]
    obtain ⟨d, t⟩ := mulVec_mem_Nx (g'.map f) (N.sub_mem (eQ (Pi.single b 1)) (eP _ (by rw [e, mulVec_single_one]; exact pz b)))
    refine (t a).trans (dvd_of_eq (Eq.symm ?_))
    rw [← ringHom_comp_mulVec_eq_map_mulVec, Function.comp, show (g' *ᵥ P.ξ) a = 0 from polynomialPowerSeries_ext_cf fun i m j => by_contra fun z => a.2 ⟨i, by simpa using G.xi oP.2.1 (fun o => z (o.trans (map_zero (cl i m j)).symm))⟩, map_zero, mul_zero, sub_zero, e,
      sub_sub_sub_cancel_left, mulVec_sub, mulVec_mulVec, gg.2, one_mulVec, mulVec_mulVec, mulVec_mulVec, show dv Ω ∘ Pi.single b 1 = 0 from funext fun c => mul_eq_zero_of_right X (by by_cases o : c = b <;> ext1 <;> simp [o, WeightedDerivative, coeff_one, apply_ite]), zero_add, mulVec_mulVec]
    generalize g'.map f * p.map f' = u
    have s : ∑ c : {b // ¬ ∃ i : ℕ, μ b = i}, -W * f (B a c) * u c b = ∑ c, -W * f (B a c) * u c b := sb _ (fun c => -W * f (B a c) * u c b) fun c z ⟨i', e'⟩ =>
      let ⟨i, e⟩ := hw f G.2.2.2.1 a c (left_ne_zero_of_mul z); a.2 ⟨i' + 1 + i, by push_cast; rw [e, e']⟩
    simp only [mulVec_single_one, Matrix.sub_apply, col_apply, D, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, diagonal_mul, mul_diagonal, Pi.sub_apply, Pi.add_apply, Function.comp]
    simp only [mul_apply, of_apply, s]
    simp only [Matrix.smul_apply, smul_eq_mul, map_apply, dv, AddMonoidHom.mk'_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [Algebra.smul_def, map_sub, map_sub]
    ring
  have := (dvd_pow_self _ (by omega)).trans (e1 y o a)
  generalize q.map f' * g.map f = u at this
  have key : W • (B'.map f' * u - u * B.map f) = u.map (dv _) + D ν (B'.map f') * u - u * D μ (B.map f) - (X : PolynomialPowerSeries Ω) • (u.map (WeightedDerivative 0) + diagonal (fun b => algebraMap Ω (PolynomialPowerSeries Ω) (algebraMap k Ω (ν b))) * u - u * diagonal fun b => algebraMap Ω (PolynomialPowerSeries Ω) (algebraMap k Ω (μ b))) :=
    Matrix.ext fun c d => by
      simp only [D, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul, map_apply, dv, AddMonoidHom.mk'_apply]
      ring
  rw [← smul_eq_mul, ← Pi.smul_apply W _ a, ← smul_mulVec, key, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact this.sub (dvd_mul_right _ _)
end ProPGrothendieck.SO.F

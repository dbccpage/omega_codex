import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.CoefficientField
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceBoundaryTwist
open Function Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : R.Slice D.toR} {σ F : Type} [Fintype σ] {M : Meas Y} {w : Place p}

theorem line_kind (l : G.Line D.toR w) (g : D.Good w) :
    ∃ φ : D.GK, w.IsFrob D.K φ ∧ φ.1 * φ ∈ D.K1 ∧ ∃ j, ∀ k, D.ξ k (φ * φ) = D.ξ j (φ * φ) → k = j := by
  rcases l.kind with ⟨q, k, hk, rfl⟩ | ⟨-, φ, hφ, ⟨h1, inj⟩ | ⟨hω, h⟩⟩
  · exact (q.not_good ((D.good_smul (D.K_le_F hk)).1 g)).elim
  · exact ⟨⟨φ, hφ.1⟩, hφ, mul_mem h1 h1, 0, fun k e => inj (pow_left_injective two_ne_zero (by simpa only [D.ξ_mul_K1 hφ.mem h1, sq] using e))⟩
  · have hF := D.K_le_F hφ.mem
    exact ⟨⟨φ, hφ.1⟩, hφ, D.mem_K1.2 ⟨D.mem_Kω.2 ⟨mul_mem hφ.mem hφ.mem, by simp⟩, by simp [D.rot_mul _ hF _ hF, hω]⟩, h⟩

theorem simple_zero [CommRing F] [IsDomain F] [DecidableEq σ] (A : Matrix σ σ F) {d : σ → F} (h : A * A = .diagonal d) {j : σ}
    (hj : ∀ k, d k = d j → k = j) (t : Fˣ) (e : ∀ i, A i j = if i = j then t.1 else 0) (two : (2 : F) ≠ 0) :
    A.charpolyRev.eval ↑t⁻¹ = 0 ∧ A.charpolyRev.derivative.eval ↑t⁻¹ * A.charpolyRev.eval (-↑t⁻¹) ≠ 0 := by
  have dj : d j = t * t := by simpa [Matrix.mul_apply, e] using (congrFun₂ h j j).symm
  have z : A.charpolyRev.eval ↑t⁻¹ = 0 := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
    by_cases k : i = j <;> simp [-map_sub, e, k]
  have k : A.charpolyRev * A.charpolyRev.comp (-X) = ∏ i, (1 - X ^ 2 * C (d i)) := by
    have a : A.charpolyRev.comp (-X) = (1 + (X : F[X]) • A.map C).det := by
      rw [Matrix.charpolyRev, ← coe_compRingHom_apply, RingHom.map_det]
      refine congrArg _ (Matrix.ext fun i k => ?_)
      by_cases k : i = k <;> simp [-map_sub, k]
    have b : (1 - (X : F[X]) • A.map C) * (1 + (X : F[X]) • A.map C) = 1 - (X ^ 2 : F[X]) • (A * A).map C := by
      simp only [Matrix.map_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    rw [a, Matrix.charpolyRev, ← Matrix.det_mul, b, h, ← Matrix.det_diagonal]
    refine congrArg _ (Matrix.ext fun i k => ?_)
    by_cases k : i = k <;> simp [k]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at k
  have k := congrArg (fun P : F[X] => P.derivative.eval ↑t⁻¹) k
  have u : (↑t⁻¹ : F) ^ 2 * d j = 1 := by rw [dj, ← sq, ← mul_pow]; simp
  have v : (1 - X ^ 2 * C (d j) : F[X]).eval ↑t⁻¹ = 0 := by simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, u, eval_one, sub_self]
  simp only [derivative_mul, eval_add, eval_mul, z, v, zero_mul, add_zero, eval_comp, eval_neg, eval_X, eval_prod] at k
  refine ⟨z, k.trans_ne (mul_ne_zero (by simp [dj, one_add_one_eq_two, two]) (Finset.prod_ne_zero_iff.2 fun i hi n => ?_))⟩
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at n
  exact Finset.ne_of_mem_erase hi (hj i (mul_left_cancel₀ (pow_ne_zero 2 t⁻¹.ne_zero) (by linear_combination -n - u)))

variable (hM : M.Laws)
include hM

theorem zero_bar (l : G.Line D.toR w) (g : D.Good w) : ∃ r : Y.Λ, r - 1 ∈ maximalIdeal Y.Λ ∧ (Y.H w).eval r ∈ Y.𝔓 ∧
    (Y.H w).derivative.eval r ∉ Y.𝔓 ∧ (Y.H w).eval (-r) ∉ Y.𝔓 := by
  obtain ⟨φ, hφ, h2, j, hj⟩ := line_kind l g
  let θ : D.W →* Y.Λbarˣ := (Units.map Y.axis₀.toMonoidHom).comp D.θ₀
  have inj {x y} (h : (θ x : Y.Λbar) = θ y) : x = y := D.θ₀_injective (Units.ext (MvPowerSeries.ext fun n =>
    (ZMod.castHom (dvd_refl p) Y.𝔽).injective (congrArg (MvPowerSeries.coeff n) (Y.axis_injective h))))
  have fix : D.act φ j = j := hj _ (by simpa [mul_assoc] using D.ξ_conj φ.2 h2 j)
  have e : (Y.H w).map (Ideal.Quotient.mk Y.𝔓) = (D.V θ φ).charpolyRev := by
    rw [hM.H_axis w (not_or_intro g.1 l.notMem) φ hφ, ← D.V_map]
  obtain ⟨a, b⟩ := simple_zero (D.V θ φ) ((map_mul _ _ _).symm.trans (D.V_K1 θ (g := φ * φ) h2)) (j := j) (fun k e => hj k (inj e))
    (θ (D.ξ j φ)) (fun i => by rw [D.V_apply, fix]) (Ring.two_ne_zero (by rw [ringChar.eq _ p]; exact D.p_ne_two))
  rw [← e, ← map_inv] at a b
  generalize (D.ξ j φ)⁻¹ = y at a b
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (θ y : Y.Λbar)
  simp only [← hr, derivative_map, ← map_neg, eval_map, eval₂_hom, mul_ne_zero_iff, ne_eq, Ideal.Quotient.eq_zero_iff_mem] at a b
  refine ⟨r, fun u => ?_, a, b⟩
  have := Y.axis_finite.to_isIntegral.isLocalHom Y.axis_injective
  have u := u.map (Ideal.Quotient.mk Y.𝔓)
  rw [map_sub, show Ideal.Quotient.mk Y.𝔓 r = Y.axis₀ (D.θ₀ y) from hr, map_one, ← map_one Y.axis₀, ← map_sub, R.SliceRing.axis₀, RingHom.comp_apply] at u
  simpa [D.constantCoeff_θ₀] using (isUnit_of_map_unit Y.axis _ u).map MvPowerSeries.constantCoeff

theorem exists_zeros {w : σ → Place p} (l : ∀ i, G.Line D.toR (w i)) (g : ∀ i, D.Good (w i)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CA.IsCNL B) (j : Y.Λ →+* B) (_ : IsLocalHom j) (P : Ideal B) (_ : P.IsPrime),
      Injective j ∧ P.comap j = Y.𝔓 ∧ ∀ i, ∃ b, b - 1 ∈ maximalIdeal B ∧ (Y.H (w i)).eval₂ j b = 0 ∧
        (Y.H (w i)).derivative.eval₂ j b ∉ P ∧ (Y.H (w i)).eval₂ j (-b) ∉ P := by
  have mon (i) : ∃ u : Y.Λˣ, (C u.1 * Y.H (w i)).Monic := by
    have n : w i ∉ D.pR := not_or_intro (g i).1 (l i).notMem
    have e : (Y.H (w i)).coeff p * (Y.H (D.c • w i)).coeff p = 1 := by
      simpa [hM.H_coeff_zero _ n] using (congrArg (coeff · p) (hM.H_c _ n)).symm
    rw [mul_comm] at e
    exact ⟨.mkOfMulEqOne _ _ e, monic_of_natDegree_le_of_coeff_eq_one p ((natDegree_C_mul_le _ _).trans (hM.H_natDegree _ n)) (by simpa using e)⟩
  choose u hu using mon
  have hm := monic_prod_of_monic .univ _ fun i _ => hu i
  obtain ⟨B, _, _, _, _, _, hB⟩ := R.Nine.exists_splits hm
  have := CA.isCNL_of_finite_of_isDomain (algebraMap Y.Λ B) (RingHom.finite_algebraMap.mpr ‹_›)
  have inj := FaithfulSMul.algebraMap_injective Y.Λ B
  obtain ⟨P, -, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral Y.𝔓 (⊥ : Ideal B) (by rw [Ideal.comap_bot_of_injective _ inj]; exact bot_le)
  refine ⟨B, _, ‹_›, this, algebraMap _ _, inferInstance, P, hP, inj, e, fun i => ?_⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := zero_bar hM (l i) (g i)
  have m := (hu i).map (algebraMap Y.Λ B)
  have s := hB.of_dvd (hm.map _).ne_zero (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have k := s.eval_eq_prod_roots_of_monic m (algebraMap _ _ r)
  rw [eval_map, eval₂_hom, eval_mul] at k
  obtain ⟨_, hx, c⟩ := (hP.multiset_prod_mem_iff_exists_mem _).1 (k ▸ Ideal.mem_comap.1 (e.ge (Ideal.mul_mem_left _ _ r2)))
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  have cong (G : Y.Λ[X]) {r b} (c : algebraMap Y.Λ B r - b ∈ P) (h : G.eval₂ (algebraMap _ _) b ∈ P) : G.eval r ∈ Y.𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hom_eval₂, ← Ideal.Quotient.eq.2 c, ← hom_eval₂, eval₂_hom, Ideal.Quotient.eq_zero_iff_mem] at h
    exact e.le h
  refine ⟨b, ?_, ?_, mt (cong _ c) r3, mt (cong _ (by rw [map_neg, ← neg_sub']; exact neg_mem c)) r4⟩
  · simpa using sub_mem (map_nonunit (algebraMap Y.Λ B) _ r1) (le_maximalIdeal hP.ne_top c)
  · have := isRoot_of_mem_roots hb
    rwa [IsRoot, eval_map, eval₂_mul, eval₂_C, ((u i).isUnit.map _).mul_right_eq_zero] at this

end ArtinSoluble.L.SliceTheory.SliceBoundaryTwist

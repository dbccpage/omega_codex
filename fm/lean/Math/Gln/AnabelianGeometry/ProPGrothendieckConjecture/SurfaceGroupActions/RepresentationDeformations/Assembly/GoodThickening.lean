import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
theorem mem_of_isClosed_of_generators_mem₄ (D : Subgroup X.Q) (c : IsClosed (D : Set X.Q)) (h : ∀ i, X.z i ∈ D) (y) : y ∈ D :=
  ProSigmaSurfaceGroups.mem_of_isClosed_of_surface_generators_mem (P := {p}) ⟨X.sf.1, X.sf.2.1, fun G _ _ c => X.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩
    (fun U _ u v => let ⟨_, e⟩ := X.pro U.toSubgroup U.isOpen U.isNormal'; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))) D c
    (fun i => h (.inl i)) (fun i => h (.inr i)) y
omit [DecidableEq n] in
theorem matrix_mul_constCoeff_apply (A B : Matrix n n (PS p Empty)) (k l) : (A * B) k l 0 = ∑ m, A k m 0 * B m l 0 := by
  show MvPowerSeries.constantCoeff ((A * B) k l) = _
  rw [mul_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => map_mul _ _ _
theorem hasScalarCommutant_of_conj {ρ ρ' : X.Q →* Matrix n n (PS p Empty)} (c : AreConjugateRepresentations ρ ρ') (h : HasScalarCommutant₂ ρ') : HasScalarCommutant₂ ρ := fun Z z => by
  obtain ⟨P, e⟩ := c
  obtain ⟨s, w⟩ := h (P⁻¹.1 * Z * P) fun q => by
    rw [mul_assoc, ← e, ← mul_assoc, mul_assoc _ Z, z, (Units.inv_mul_eq_iff_eq_mul P).2 (e q) |>.symm]
    simp [mul_assoc]
  refine ⟨s, ?_⟩
  rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← (scalar_commute s (fun _ => .all _ _) _).eq] at w
  exact (Units.mul_left_inj P).1 w
theorem exists_nb_conj_of_conj (rp : FamiliesDerivationsFromGenerators) {ρ1 ρ2 : X.Q →* Matrix n n (PS p Empty)} (f : IsIntegralResiduallyTrivial ρ1) (c : AreConjugateRepresentations ρ1 ρ2) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ ρ, IsIntegralResiduallyTrivial ρ → AreCloseRepresentations ε ρ ρ2 → ∃ ρ', IsIntegralResiduallyTrivial ρ' ∧ AreCloseRepresentations η ρ' ρ1 ∧ AreConjugateRepresentations ρ ρ' := by
  obtain ⟨P, e⟩ := c
  let M : ℝ := 1 + ∑ k, ∑ l, ∑ m, ∑ r, ‖P.1 k r 0‖ * ‖P⁻¹.1 m l 0‖
  have M0 : 0 < M := by positivity
  have m0 : 0 < min η 2⁻¹ := by positivity
  refine ⟨min η 2⁻¹ / M, by positivity, fun ρ g b => ?_⟩
  let u : X.Q →* GL n (PS p Empty) := (MulAut.conj P).toMonoidHom.comp ρ.toHomUnits
  have u1 : ∀ q, (u q).1 = P.1 * ρ q * P⁻¹.1 := fun _ => rfl
  have k1 : ∀ i k l, ‖((u (X.z i)).1 - ρ1 (X.z i)) k l 0‖ ≤ min η 2⁻¹ := fun i k l => by
    rw [u1, (Units.eq_mul_inv_iff_mul_eq P).2 (e (X.z i)), ← sub_mul, ← mul_sub, matrix_mul_constCoeff_apply, ← div_mul_cancel₀ (min η 2⁻¹) M0.ne']
    refine (norm_sum_le _ _).trans (.trans ?_ (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun l => ∑ m, ∑ r, ‖P.1 k r 0‖ * ‖P⁻¹.1 m l 0‖)
      (fun _ _ => by positivity) (Finset.mem_univ l)).trans ((Finset.single_le_sum (f := fun k => ∑ l, ∑ m, ∑ r, ‖P.1 k r 0‖ * ‖P⁻¹.1 m l 0‖)
        (fun _ _ => by positivity) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one))) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [matrix_mul_constCoeff_apply, Finset.sum_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_mul, mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (b i r m) (by positivity)
  have ue : ∀ i, Sum.elim (u ∘ X.a) (u ∘ X.b) i = u (X.z i) := by rintro (_ | _) <;> rfl
  have lt : min η 2⁻¹ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ρ', ⟨f', v⟩, -⟩ := rp.1 p X Empty n (u ∘ X.a) (u ∘ X.b) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]) fun i k l I => by
    obtain rfl : I = 0 := Subsingleton.elim _ _
    rw [ue, ← sub_add_sub_cancel _ (ρ1 (X.z i)) 1]
    refine ⟨?_, (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((k1 i k l).trans_lt lt) ((f k l 0).2 _).2)⟩
    rw [← sub_add_cancel (u (X.z i)).1 (ρ1 (X.z i))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((k1 i k l).trans lt.le) ((f k l 0).2 _).1)
  refine ⟨ρ', f', fun i k l => by rw [v, ue]; exact (k1 i k l).trans (min_le_left _ _), P⁻¹, fun q => ?_⟩
  have := mem_of_isClosed_of_generators_mem₄ (u.eqLocus ρ'.toHomUnits) (by
    convert isClosed_iInter fun k => isClosed_iInter fun l => isClosed_eq (f := fun q => ∑ m, (∑ r, P.1 k r 0 * ρ q r m 0) * P⁻¹.1 m l 0)
      (continuous_finsetSum _ fun m _ => (continuous_finsetSum _ fun r _ => (g r m 0).1.const_mul _).mul_const _) (f' k l 0).1
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← matrix_mul_constCoeff_apply, ← u1]
    exact ⟨fun e k l => congrArg (·.1 k l 0) e, fun e => Units.ext (Matrix.ext fun k l => funext fun I => Subsingleton.elim 0 I ▸ e k l)⟩)
    (fun i => Units.ext ((v i).trans (congrArg _ (ue i))).symm) q
  rw [show ρ' q = _ from (congrArg Units.val this).symm.trans (u1 q)]
  simp [mul_assoc]
theorem integralResiduallyTrivial_of_isSpecializationAt {σ : Type} {ρ : X.Q →* Matrix n n (PS p σ)} (id : IntegralFamilyIdentityPrinciple) [Finite σ] [Nonempty n] (f : IsIntegralResiduallyTrivial ρ) {t ρ'} (h : IsSpecializationAt ρ t ρ') : IsIntegralResiduallyTrivial ρ' := by
  obtain ⟨r, a, b⟩ := (id p X σ n ρ f).1 t h.1
  rwa [show ρ' = r from MonoidHom.ext fun q => Matrix.ext fun k l => funext fun I => Subsingleton.elim 0 I ▸ (h.2 q k l).unique (a.2 q k l)]
theorem exists_good_thickening_through_conjugate (rp : FamiliesDerivationsFromGenerators) (ar : RankAtLeastThreeRepresentation) (id : IntegralFamilyIdentityPrinciple) (th : FamilyThickening) {σ : Type} [Finite σ] (c : 3 ≤ Fintype.card n) {ρ0 : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ0) {t ρ1 ρ2}
    (a : IsSpecializationAt ρ0 t ρ1) (f2 : IsIntegralResiduallyTrivial ρ2) (u : IsNearIdentityScalarCentraliser ρ2) (j : AreConjugateRepresentations ρ1 ρ2) (i : ℕ) :
    HasScalarCommutant₂ ρ0 ∧ ∃ (d : ℕ) (ρ : X.Q →* Matrix n n (PS p (σ ⊕ Fin d))), IsIntegralResiduallyTrivial ρ ∧ IsRestrictionToZero ρ ρ0 ∧ Cov ρ ρ1 ∧ Gd ρ i := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s, α, t', a1, -, a2, a3⟩ := ar p X n ρ2 i c f2 u
  obtain ⟨d, ρ, b1, b2, η, h, b3⟩ := th p X σ n ρ0 f t ρ1 a (hasScalarCommutant_of_conj j s)
  obtain ⟨ε, e, w⟩ := exists_nb_conj_of_conj rp (integralResiduallyTrivial_of_isSpecializationAt id f a) j h
  obtain ⟨t1, r, c1, c2, c3⟩ := (((id p X _ n α a1).2 t' ρ2 a3).2 i).2.1 a2 ε e
  obtain ⟨r', d1, d2, d3⟩ := w r (integralResiduallyTrivial_of_isSpecializationAt id a1 c1) c3
  obtain ⟨t2, d4⟩ := b3 r' d1 d2
  exact ⟨((id p X σ n ρ0 f).2 t ρ1 a).1 (hasScalarCommutant_of_conj j s), d, ρ, b1, b2, ⟨η, h, b3⟩, (((id p X _ n ρ b1).2 t2 r' d4).2 i).1 ((((id p X _ n α a1).2 t1 r c1).2 i).2.2 r' d1 d3 c2)⟩
theorem derivation_property_of_familyThickening (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (op : InducedOperatorExists) (kf : InducedOperatorFirstStatement) (ar : RankAtLeastThreeRepresentation) (id : IntegralFamilyIdentityPrinciple) (th : FamilyThickening) (yf : TriangularFamily) (mi : FamilyMinors) : InducedOperatorSecondStatement := by
  intro p _ X σ n _ _ _ _ si f ν T nt cm o fi
  obtain ⟨T', o', -, de⟩ := op p X 0 ν nt
  obtain ⟨ρ0, t, ρ1, ρ2, a1, a2, a3, a4, a5, a6, a7⟩ := yf p X σ n si f
  obtain ⟨s, d, ρ, b1, b2, -, b3⟩ := exists_good_thickening_through_conjugate rp ar id th (by have := Fintype.card_pos (α := n); simp; omega) a1 a2 a3 a4 a5 0
  have f1 : HasFiniteImageAtOrigin ρ := fun k l => by
    rw [show (fun q => ρ q k l 0) = fun q => fromBlocks (si q) 0 0 1 k l 0 from funext fun q => by rw [← a6, b2, Finsupp.mapDomain_zero]]
    rcases k with k | k <;> rcases l with l | l
    exacts [fi k l, .const _, .const _, .const _]
  obtain ⟨O, h⟩ := (rp.2 p X σ n si f).2.2.2.1 fi
  convert a7 T' (mi p X _ _ ρ0 a1 _ ρ (cw T' ρ) _ b1 b2 (fun q k l I => congrArg (T' · q) (funext fun y => b2 y k l I)) (de _ _ ρ b1 f1) s
    ((b3.2 _ (de _ _ ρ b1 f1)).1 (kf p X _ _ ρ b1 ν T' nt cm o' f1))) using 1
  funext q k l I
  obtain ⟨m, r, φ, c, -, e, -⟩ := ((an p X).2 O.toSubgroup (I.degree + 1) O.isOpen).2.2
  obtain ⟨x, w⟩ := e _ (h k l I)
  show T (fun y => si y k l I) q = T' (fun y => si y k l I) q
  rw [w, o _ r φ c, o' _ r φ c]
end ProPGrothendieck.SurfaceGroupOuterActions

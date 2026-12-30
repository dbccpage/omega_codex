import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.Nonvacuity.NonabelianQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.Nonvacuity.QuadraticCharacter

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves ProPGrothendieck.Birational₂ Polynomial
theorem map_X_pow_sub_C_natCast (p m : ℕ) {K L : Type} [Field K] [Field L] (i : K →+* L) : (X ^ m - C (p : K)).map i = X ^ m - C (p : L) := by simp
theorem exists_field_Tw_one_not_Tw_zero (p : ℕ) [hp : Fact p.Prime] : ∃ (L : Type) (_ : Field L), Birational₂.IsGaloisOrFiniteTower ℚ_[p] 1 L ∧ ¬ Birational₂.IsGaloisOrFiniteTower ℚ_[p] 0 L ∧ HasTameConstantExtension p L := by
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[p] L), IsCyclotomicExtension Set.univ ℚ_[p] L :=
    ⟨_, _, _, isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot Set.univ ℚ_[p] (AlgebraicClosure ℚ_[p]) fun n _ o =>
      have : NeZero n := ⟨o⟩
      HasEnoughRootsOfUnity.exists_primitiveRoot _ n⟩
  have := IsCyclotomicExtension.isAbelianGalois Set.univ ℚ_[p] L
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have := Fact.mk hq
  refine ⟨L, _, ⟨ℚ_[p], _, ‹Algebra ℚ_[p] L›, .inl (inferInstance : IsGalois ℚ_[p] L), inferInstance, inferInstance⟩,
    not_isGaloisOrFiniteTower_zero_of_primitiveRoots fun n => IsCyclotomicExtension.exists_isPrimitiveRoot ℚ_[p] L (S := Set.univ) trivial (pow_ne_zero n hp.out.ne_zero), q,
    fun d => (Nat.lt_of_succ_le h).ne ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 d), fun s => ?_⟩
  obtain ⟨b, o⟩ := s.exists_eval_eq_zero (by rw [degree_X_pow_sub_C hq.pos]; exact_mod_cast hq.ne_zero)
  exact pow_ne_prime_of_isAbelianGalois h (.id ℚ_[p]) b (by simpa [sub_eq_zero] using o)
theorem exists_linear_factor_of_succ_le_natDegree {k : Type} [Field k] [IsAlgClosed k] {f : k[X]} {n : ℕ} (d : n + 1 ≤ f.natDegree) : ∃ g h : k[X], f = g * h ∧ g.natDegree = 1 ∧ n ≤ h.natDegree := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f fun o => by rw [natDegree_eq_of_degree_eq_some (n := 0) o] at d; omega
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.2 ha
  have := natDegree_mul_le (p := X - C a) (q := h)
  rw [natDegree_X_sub_C] at this
  exact ⟨_, _, rfl, natDegree_X_sub_C a, by omega⟩
theorem towerFactor_of : HyperellipticAffineCurveMembers := by
  intro p hp _
  refine ⟨exists_field_Tw_one_not_Tw_zero p, ?_, fun n L _ _ f tw ⟨m, m1, m2⟩ sf d => ?_⟩
  · obtain ⟨L, _, t, -, m, m1, m2⟩ := exists_field_Tw_one_not_Tw_zero p
    obtain ⟨_, -⟩ := isAlgebraic_of_isGaloisOrFiniteTower _ _ L t
    exact ⟨m, m1, fun s => m2 (map_X_pow_sub_C_natCast p m (algebraMap ℚ_[p] L) ▸ s.map _)⟩
  obtain ⟨_, _⟩ := isAlgebraic_of_isGaloisOrFiniteTower _ n L tw
  obtain ⟨Ω, _, _, _, x, t, a⟩ := exists_isAlgClosed_algebraic_over_transcendental L
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x f) two_pos
  have mx : x ∈ adjoin L {x, y} := subset_adjoin _ _ (by simp)
  obtain ⟨D, cv, -⟩ := exists_cv_and_tp t
  obtain ⟨tr, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (klT.symm.trans cv.2.1) _ mx t
  have fg : (adjoin L {x, y}).FG := fg_adjoin_of_finite (Set.toFinite _)
  obtain ⟨C, c, ⟨V, v, o⟩, hC⟩ := exists_finite_poles_of_transcendental fg tr mx t
  obtain ⟨ι⟩ := nonempty_algebraicClosure_ringHom_of_isAlgClosed ℚ_[p] L (PadicAlgCl p)
  obtain ⟨I, z, hz⟩ := affineCurveGroup_free_on_finite_quotients fg tr c ι v ((hC V v).2 o)
  have : IsAlgClosed (algebraicClosure L Ω) := IsAlgClosure.isAlgClosed L
  obtain ⟨g, h, e1, g1, d1⟩ := exists_linear_factor_of_succ_le_natDegree (f := f.map (algebraMap L (algebraicClosure L Ω))) (n := 2) (by rwa [natDegree_map])
  obtain ⟨g', h, rfl, g2, d2⟩ := exists_linear_factor_of_succ_le_natDegree d1
  have s := e1 ▸ sf.map (f := algebraMap L (algebraicClosure L Ω))
  have e' : y ^ 2 = aeval x (g * (g' * h)) := by rw [← e1, aeval_map_algebraMap, e]
  have g0 := s.of_mul_left.ne_zero
  have g0' := s.of_mul_right.of_mul_left.ne_zero
  have h0 := s.of_mul_right.of_mul_right.ne_zero
  obtain ⟨u, eu⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x g) two_pos
  obtain ⟨u', eu'⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x g') two_pos
  obtain ⟨χ, a1, a2, r, a3⟩ := exists_quadratic_character_of_factor t s (by omega) (by omega) e' eu hC
  obtain ⟨χ', b1, b2, r', b3⟩ := exists_quadratic_character_of_factor t (g := g') (h := g * h) (by rwa [mul_left_comm]) (by omega) (by rw [natDegree_mul g0 h0]; omega) (by rwa [mul_left_comm g']) eu' hC
  obtain ⟨-, -, -, r'', c3⟩ := exists_quadratic_character_of_factor t (g := g * g') (h := h) (u := u * u') (by rwa [mul_assoc]) (by rw [natDegree_mul g0 g0']; omega) (by omega) (by rwa [mul_assoc g])
    (by rw [mul_pow, eu, eu', map_mul]) hC
  refine ⟨⟨⟨L, Ω, adjoin L {x, y}, fg, tr ▸ one_ne_zero⟩, C, c, tr, exists_commutator_not_mem_NuS hz a1 b1 (fun q => a3 (by rw [a2, q]; exact one_smul ..)) (fun q => b3 (by rw [b2, q]; exact one_smul ..))
    fun q => c3 (by rw [map_mul, a2, b2, q, smul_mul_smul_comm, Int.units_mul_self, one_smul])⟩, .refl L, x, y, ⟨V, v, (hC V v).2 o⟩, ⟨m, m1, fun q => m2 ?_⟩, rfl,
    e.trans (congrArg (aeval x) (map_id (p := f)).symm), hC⟩
  refine .of_splits_map (algebraMap L (adjoin L {x, y})) (by rw [map_X_pow_sub_C_natCast]; exact q) fun w hw => ?_
  have m0 : 0 < m := Nat.pos_of_ne_zero fun o => m1 (o ▸ dvd_zero p)
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_isAlgebraic_adjoin_sqrt t sf (by omega) e w.2 (IsAlgebraic.algebraMap (a := w) ⟨_, X_pow_sub_C_ne_zero m0 (p : L), by
    rw [← eval_map_algebraMap]; exact (mem_roots'.1 hw).2⟩)
  exact ⟨c, Subtype.ext hc⟩
end ProPGrothendieck.CurvesOverTowers

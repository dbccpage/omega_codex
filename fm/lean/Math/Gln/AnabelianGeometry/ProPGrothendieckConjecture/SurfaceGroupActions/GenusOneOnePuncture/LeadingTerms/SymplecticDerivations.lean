import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.MatrixAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (tv IsSymplecticSupportedOnHandles)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {g : ℕ} {ε : Fin g ⊕ Fin g ≃ X.I} {S S' L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]} {e : X.E}
theorem actsByMatrix_comp {T U : X.F → X.F} (a : actsByMatrix ε T S) (b : actsByMatrix ε U S') (c : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → IsKilledByIteratedDifferences ⊤ 2 (U f) ∧ U f 1 = 0) :
    actsByMatrix ε (fun f => T (U f)) (S * S') := fun f h h' i => by
  simp only [a _ (c f h h').1 (c f h h').2, b f h h', mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm
theorem actsByMatrix_pow (h : actsByMatrix ε (· ∘ X.κ e) S) (n : ℕ) : actsByMatrix ε (· ∘ X.κ (e ^ n)) (S ^ n) := by
  induction n with
  | zero => intro f _ _ i; simp [one_apply]
  | succ n ih =>
    rw [pow_succ' e, pow_succ S, map_mul]
    exact actsByMatrix_comp ih h fun f a b => ⟨actionPullbackEnd_mem_levelLoweringOperators_zero e _ f a, by simpa using b⟩
theorem difference_quotient_eq_sum_matrix_pow (h : actsByMatrix ε (· ∘ X.κ e) S) {f : X.F} (a : IsKilledByIteratedDifferences ⊤ 2 f) (b : f 1 = 0) (i) (k : ℕ) :
    ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) (X.z (ε i))) - f (X.z (ε i))) = ∑ j, (((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) i j • f (X.z (ε j)) := by
  rw [show f (X.κ _ _) = _ from actsByMatrix_pow h _ f a b i]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Algebra.smul_def]; simp
theorem actsByMatrix_lg_of_tendsto (h : actsByMatrix ε (· ∘ X.κ e) S) (t : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) atTop (nhds L)) : actsByMatrix ε (ActionLogarithm₂ e) L :=
  fun f a b i => Tendsto.limUnder_eq (by
    simp only [difference_quotient_eq_sum_matrix_pow h a b]
    exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).smul_const _)
theorem exists_tendsto_matrix_log_of_actsByMatrix (h : actsByMatrix ε (· ∘ X.κ e) S) : ∃ L, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) atTop (nhds L) := by
  obtain ⟨l, l1, -⟩ := exists_coordinates_on_generators ε
  have : ∀ i j, ∃ c, Tendsto (fun k : ℕ => (((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) i j) atTop (nhds c) := fun i j => by
    let f : X.F := fun q => ((l j q).toAdd : ℚ_[p]) • (1 : ℂ_[p])
    have fz : ∀ k, f (X.z (ε k)) = if j = k then 1 else 0 := fun k => by
      simp only [f, (l1 j).2]
      split_ifs <;> simp
    have a := A.polynomial_two_of_additive (F := f) ((continuous_subtype_val.comp (continuous_toAdd.comp (l1 j).1)).smul continuous_const) fun x y => by simp [f, add_smul]
    replace a : IsKilledByIteratedDifferences ⊤ 2 f := ⟨a.1, fun l u _ => a.2 l u⟩
    have := (ev_lim unipotent_an_holds e (mem_evS_of_unipotent unipotent_an_holds isOpen_univ a) (X.z (ε i))).cauchySeq
    simp only [difference_quotient_eq_sum_matrix_pow h a (by simp [f])] at this
    simp only [fz, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Algebra.algebraMap_eq_smul_one] at this
    exact cauchySeq_tendsto_of_complete ((algebraMap_isometry ℚ_[p] ℂ_[p]).isUniformInducing.cauchy_map_iff.1 this)
  choose L hL using this
  exact ⟨L, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hL i)⟩
theorem actsByMatrix_add_smul {T U V : X.F → X.F} (a : actsByMatrix ε T S) (b : actsByMatrix ε U S') (c : ℚ_[p]) (h : ∀ f, V f = T f + c • U f) : actsByMatrix ε V (S + c • S') :=
  fun f u v i => by simp [h, a f u v, b f u v, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
theorem eu_add_smul (e e' : X.E →₀ ℚ_[p]) (c : ℚ_[p]) (f : X.F) : eu (e + c • e') f = eu e f + c • eu e' f := by
  have := Finsupp.linearCombination_apply ℚ_[p] (v := fun u => ActionLogarithm₂ u f)
  simp only [eu, ← this, map_add, map_smul]
theorem actsByMatrix_zero : actsByMatrix ε (eu 0) 0 := fun f _ _ i => by simp [eu]
theorem symplecticAction_eu1 (e : X.E) : eu (Finsupp.single e 1) = ActionLogarithm₂ e := funext fun f => by simp [eu]
theorem exists_supported_actsByMatrix_eu (os : multiplierAndOpenImage ε) (M) (h : IsSymplecticSupportedOnHandles (fun _ => True) M) : ∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), actsByMatrix ε (eu e) M := by
  obtain ⟨s1, s2, -⟩ := sp_holds₃ ℚ_[p] g fun _ => True
  obtain ⟨η, η0, o⟩ := os.2
  have sm : ∀ (c : ℚ_[p]) A, (∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), actsByMatrix ε (eu e) A) → ∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), actsByMatrix ε (eu e) (c • A) :=
    fun c A ⟨e, a, b⟩ => ⟨0 + c • e, add_mem (zero_mem _) (Submodule.smul_mem _ _ a), zero_add (c • A) ▸ actsByMatrix_add_smul actsByMatrix_zero b c (eu_add_smul _ _ _)⟩
  refine Submodule.span_induction ?_ ⟨0, zero_mem _, actsByMatrix_zero⟩ (fun A B _ _ ⟨e, a, b⟩ ⟨e', a', b'⟩ =>
    ⟨e + (1 : ℚ_[p]) • e', add_mem a (Submodule.smul_mem _ _ a'), one_smul ℚ_[p] B ▸ actsByMatrix_add_smul b b' 1 (eu_add_smul _ _ _)⟩) (fun c A _ => sm c A) (s2 M h).1
  rintro _ ⟨v, -, rfl⟩
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ᶠ N : ℕ in atTop, ∀ i k, ‖(p : ℚ_[p]) ^ N * tv v i k‖ ≤ η := eventually_all.2 fun i => eventually_all.2 fun k => by
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (tv v i k)).norm
    exact this.eventually (ge_mem_nhds (by simpa using η0))
  obtain ⟨N, hN⟩ := this.exists
  obtain ⟨e, a, b⟩ := o _ ((s1 v).2.2 ((p : ℚ_[p]) ^ N)) (by simpa using hN)
  have pw : ∀ n : ℕ, (1 + (p : ℚ_[p]) ^ N • tv v) ^ n = 1 + (n : ℚ_[p]) • (p : ℚ_[p]) ^ N • tv v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, (s1 v).2.1, smul_zero]
      push_cast; module
  have := sm ((p : ℚ_[p]) ^ N)⁻¹ _ ⟨_, Finsupp.single_mem_supported _ 1 a, symplecticAction_eu1 e ▸ actsByMatrix_lg_of_tendsto (L := (p : ℚ_[p]) ^ N • tv v) b
    (tendsto_const_nhds.congr fun k => by rw [pw, add_sub_cancel_left, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero _ p0)])⟩
  rwa [inv_smul_smul₀ (pow_ne_zero _ p0)] at this
theorem exists_eu_eq_self_and_hs_zero_of_mem_sp (o : Fin g) (os : multiplierAndOpenImage ε) : (∃ e : X.E →₀ ℚ_[p], ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) ∧
    ∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], ∀ δ, (∀ i, δ (ε i) = ∑ k, A i k • FreeAlgebra.ι ℚ_[p] (ε k)) → IsHomogeneousLeadingTerm₂ 0 δ := by
  obtain ⟨-, -, k1, k2, -, -, k3, -, k4⟩ := unipotent_k0_holds p X
  have ac : ∀ f : X.F, IsKilledByIteratedDifferences ⊤ 2 f → HasGeometricDecay f := fun f h => mem_evS_of_unipotent unipotent_an_holds isOpen_univ h
  have hm : ∀ e (f : X.F), IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → IsKilledByIteratedDifferences ⊤ 2 (eu e f) ∧ eu e f 1 = 0 := fun e f a _ => ⟨(k2 e).2.2.2.1 ⊤ 2 f isOpen_univ a, ((k2 e).2.2.1 f (ac f a)).2.1⟩
  refine ⟨?_, fun M h δ r => ⟨?_, ε.surjective.forall.2 fun i => r i ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (generator_mem_homogeneousPart_one _)⟩⟩
  · have := X.geo.2.2.2
    obtain ⟨⟨_, e, rfl⟩, he⟩ := exists_ne (1 : X.χ.range)
    obtain ⟨S, s1, s2⟩ := os.1 e
    obtain ⟨L, t⟩ := exists_tendsto_matrix_log_of_actsByMatrix s1
    obtain ⟨c, c1, c2⟩ := A.logarithm_sub_half_mem_sp o s2 t
    have c0 : c ≠ 0 := by rintro rfl; exact he (Subtype.ext (Units.ext (A.eq_one_of_tendsto_logarithm_zero X.odd _ c1)))
    obtain ⟨e', -, b⟩ := exists_supported_actsByMatrix_eu os _ ⟨c2, fun _ _ _ => ⟨trivial, trivial⟩⟩
    have k := actsByMatrix_add_smul actsByMatrix_zero (actsByMatrix_add_smul (symplecticAction_eu1 e ▸ actsByMatrix_lg_of_tendsto s1 t) b (-1) (eu_add_smul _ _ _)) (c / 2)⁻¹ (eu_add_smul _ _ _)
    rw [neg_one_smul ℚ_[p] (L - _), ← sub_eq_add_neg, sub_sub_cancel, inv_smul_smul₀ (by simpa using c0), zero_add (1 : Matrix _ _ _)] at k
    obtain ⟨u, k⟩ : ∃ u : X.E →₀ ℚ_[p], actsByMatrix ε (eu u) 1 := ⟨_, k⟩
    refine ⟨u, fun f a b => funext fun q => ?_⟩
    obtain ⟨l, -, -, -, l2⟩ := exists_coordinates_on_generators ε
    rw [l2 f a b q, l2 _ (hm _ f a b).1 (hm _ f a b).2 q]
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((k f a b i).trans (by simp [one_apply]))
  · have z0 : actsByMatrix ε (ev (0 : WordCombination X)) 0 := fun f _ _ i => by simp [ev]
    obtain ⟨w, hw⟩ : ∃ w : WordCombination X, actsByMatrix ε (ev w) M := by
      refine Submodule.span_induction ?_ ⟨0, z0⟩ (fun A B _ _ ⟨e, b⟩ ⟨e', b'⟩ => ⟨_, one_smul ℚ_[p] B ▸ actsByMatrix_add_smul b b' 1 (k4 _ _ _)⟩)
        (fun c A _ ⟨e, b⟩ => ⟨_, zero_add (c • A) ▸ actsByMatrix_add_smul z0 b c (k4 _ _ _)⟩) ((sp_holds₃ ℚ_[p] g fun _ => True).2.1 M ⟨h, fun _ _ _ => ⟨trivial, trivial⟩⟩).2
      rintro _ ⟨B, B', b, b', rfl⟩
      obtain ⟨e, a, b⟩ := exists_supported_actsByMatrix_eu os _ b
      obtain ⟨e', a', b'⟩ := exists_supported_actsByMatrix_eu os _ b'
      obtain ⟨v, hv⟩ := k3 e e' a a'
      refine ⟨v, fun f s t i => ?_⟩
      rw [hv f (ac f s), Pi.sub_apply]
      refine (congrArg₂ _ (actsByMatrix_comp b b' (hm _) f s t i) (actsByMatrix_comp b' b (hm _) f s t i)).trans ?_
      simp [Ring.lie_def, sub_smul]
    refine ⟨w, fun f a => ε.surjective.forall.2 fun i => ?_⟩
    have c : IsKilledByIteratedDifferences ⊤ 2 fun _ : X.Q => f 1 := unipotent_mono (unipotent_const _) le_rfl one_le_two
    have d : IsKilledByIteratedDifferences ⊤ 2 (f - fun _ => f 1) := (evP ⊤ 2).sub_mem a c
    have e := ((k1 w).2.1 _ _ (ac _ d) (ac _ c)).1
    rw [sub_add_cancel, ((k1 w).2.2.1 _ (ac _ c)).2.2.1 (IsLocallyConstant.const _), add_zero] at e
    rw [e, hw _ d (sub_self _), r, ← Finsupp.linearCombination_apply]
    simp [MonoidAlgebra.one_def]
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

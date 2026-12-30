import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem eq_one_of_tendsto_logarithm_zero (hp : p ≠ 2) (u : ℤ_[p]) (h : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ * ((u : ℚ_[p]) ^ p ^ k - 1)) atTop (nhds 0)) : u = 1 := by
  have pp : p.Prime := Fact.out
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 pp.pos
  have key : ∀ m : ℕ, ∃ k, (p : ℤ_[p]) ^ (m + k) ∣ u ^ p ^ k - 1 := fun m => by
    obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually (gt_mem_nhds (zpow_pos p0 (-m : ℤ)))).exists
    refine ⟨k, Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 ?_)⟩
    rw [norm_mul, norm_inv, Padic.norm_p_pow, inv_mul_lt_iff₀ (zpow_pos p0 _), ← zpow_add₀ p0.ne'] at hk
    rw [PadicInt.norm_def]; push_cast
    rw [neg_add_rev]; exact hk.le
  have dv : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have h1 : PadicInt.toZMod u = 1 := by
    obtain ⟨k, hk⟩ := key 1
    simpa [sub_eq_zero] using (dv _).1 ((dvd_pow_self _ (by omega)).trans hk)
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  obtain ⟨k, hk⟩ := key m
  have := emultiplicity_pow_prime_pow_sub_pow_prime_pow (x := u) (y := 1) PadicInt.prime_p (pp.odd_of_ne_two hp) ((dv _).2 (by simp [h1])) (by simp [dv, h1]) k
  rw [one_pow] at this
  rw [pow_dvd_iff_le_emultiplicity, this, Nat.cast_add, ENat.add_le_add_iff_right (ENat.natCast_ne_top k), ← pow_dvd_iff_le_emultiplicity] at hk
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact hk

def gaM (T : X.F → X.F) (S : Matrix X.I X.I ℚ_[p]) : Prop := ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → ∀ i, T f (X.z i) = ∑ k, S i k • f (X.z k)

theorem degreeOneMatrix_comp {T U : X.F → X.F} {S S' : Matrix X.I X.I ℚ_[p]} (a : gaM T S) (b : gaM U S') (c : ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → IsKilledByAugmentationPower ⊤ 2 (U f) ∧ U f 1 = 0) :
    gaM (fun f => T (U f)) (S * S') := fun f h h' i => by
  simp only [a _ (c f h h').1 (c f h h').2, b f h h', mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem dl_comp_mulAut (κ : MulAut X.Q) (f : X.F) (l : List X.Q) : IteratedDifference₂ l (f ∘ κ) = IteratedDifference₂ (l.map κ) f ∘ κ := by
  induction l with
  | nil => rfl
  | cons x l i => funext y; simp [IteratedDifference₂, i]

theorem actionMatrix_pow {e : X.E} {S : Matrix X.I X.I ℚ_[p]} (h : ActsOnHomomorphismsBy e S) (n : ℕ) : ActsOnHomomorphismsBy (e ^ n) (S ^ n) := by
  induction n with
  | zero => intro f _ _ i; simp [one_apply]
  | succ n ih =>
    rw [pow_succ' e, pow_succ S]
    intro f a b i
    rw [map_mul]
    exact degreeOneMatrix_comp (T := (· ∘ X.κ (e ^ n))) (U := (· ∘ X.κ e)) ih h (fun f a b => ⟨⟨a.1.comp (X.con.2.2.comp (Continuous.prodMk_right e)), fun l u _ => by
      rw [dl_comp_mulAut, a.2 _ (by simpa using u) fun _ _ => trivial]; rfl⟩, by simpa using b⟩) f a b i

theorem difference_quotient_eq_sum_matrix_smul {e : X.E} {S : Matrix X.I X.I ℚ_[p]} (h : ActsOnHomomorphismsBy e S) {f : X.F} (a : IsKilledByAugmentationPower ⊤ 2 f) (b : f 1 = 0) (i) (k : ℕ) :
    ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) (X.z i)) - f (X.z i)) = ∑ j, (((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) i j • f (X.z j) := by
  rw [actionMatrix_pow h _ f a b]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Algebra.smul_def]; simp

theorem gaM_lg_of_tendsto {e : X.E} {S L : Matrix X.I X.I ℚ_[p]} (h : ActsOnHomomorphismsBy e S) (t : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) atTop (nhds L)) : gaM (ActionLogarithm e) L :=
  fun f a b i => Tendsto.limUnder_eq (by
    simp only [difference_quotient_eq_sum_matrix_smul h a b]
    exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).smul_const _)

theorem pl_top_two_iff_pv_two (f : X.F) : IsKilledByAugmentationPower ⊤ 2 f ↔ M.IsPolynomialOfDegreeLt 2 f := by simp [IsKilledByAugmentationPower, M.IsPolynomialOfDegreeLt]

theorem exists_tendsto_matrix_logarithm₂ (an : LogarithmConvergenceBounds) (hl : PadicCharacterCoordinates) {e : X.E} {S : Matrix X.I X.I ℚ_[p]} (h : ActsOnHomomorphismsBy e S) :
    ∃ L, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) atTop (nhds L) := by
  obtain ⟨l, l1, -, -, l2, -⟩ := hl p X.Q X.g X.a X.b X.pro X.sf
  have : ∀ i j, ∃ c, Tendsto (fun k : ℕ => (((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) i j) atTop (nhds c) := fun i j => by
    let f : X.F := fun q => ((l j q).toAdd : ℚ_[p]) • (1 : ℂ_[p])
    have fz : ∀ k, f (X.z k) = if j = k then 1 else 0 := fun k => by
      have := (l1 j).2 k
      change (l j (X.z k)).toAdd = _ at this
      simp only [f, this]
      split_ifs <;> simp
    obtain ⟨a, b⟩ := (l2 f).2 fun q => by
      change f q = ∑ i, _ • f (X.z i)
      simp [fz]; rfl
    have := (ev_lim an e (mem_evS_of_polynomialOnSubgroup an isOpen_univ ((pl_top_two_iff_pv_two f).2 a)) (X.z i)).cauchySeq
    simp only [difference_quotient_eq_sum_matrix_smul h ((pl_top_two_iff_pv_two f).2 a) b] at this
    simp only [fz, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Algebra.algebraMap_eq_smul_one] at this
    exact cauchySeq_tendsto_of_complete ((algebraMap_isometry ℚ_[p] ℂ_[p]).isUniformInducing.cauchy_map_iff.1 this)
  choose L hL using this
  exact ⟨L, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hL i)⟩

theorem logarithm_sub_half_mem_sp {g : ℕ} (o : Fin g) {S L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]} {u : ℚ_[p]} (h : Sᵀ * J (Fin g) ℚ_[p] * S = u • J (Fin g) ℚ_[p])
    (t : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (S ^ p ^ k - 1)) atTop (nhds L)) : ∃ c, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ * (u ^ p ^ k - 1)) atTop (nhds c) ∧
      L - (c / 2) • 1 ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p] := by
  have hn : ∀ n, (S ^ n)ᵀ * J (Fin g) ℚ_[p] * S ^ n = u ^ n • J (Fin g) ℚ_[p] := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ S, transpose_mul, pow_succ, mul_smul, ← h, ← smul_mul_assoc, ← mul_smul_comm, ← ih]
      simp only [Matrix.mul_assoc]
  have t' := ((continuous_id.matrix_transpose.tendsto L).comp t).mul_const (J (Fin g) ℚ_[p])
  have k := (t'.add (t.const_mul (J (Fin g) ℚ_[p]))).add ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul (t'.mul t))
  have k' : Tendsto (fun k : ℕ => (((p : ℚ_[p]) ^ k)⁻¹ * (u ^ p ^ k - 1)) • J (Fin g) ℚ_[p]) atTop (nhds (Lᵀ * J (Fin g) ℚ_[p] + J (Fin g) ℚ_[p] * L)) := by
    rw [zero_smul, add_zero] at k
    refine k.congr fun k => ?_
    have : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Function.comp, id, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ this, mul_smul, ← smul_add, sub_smul, ← hn, transpose_sub, transpose_one, one_smul]
    congr 1
    noncomm_ring
  have c := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 k' (.inr o)) (.inl o)
  simp only [Matrix.smul_apply, show J (Fin g) ℚ_[p] (.inr o) (.inl o) = 1 by simp [J], smul_eq_mul, mul_one] at c
  refine ⟨_, c, ?_⟩
  have e := tendsto_nhds_unique k' (c.smul_const _)
  generalize (Lᵀ * J (Fin g) ℚ_[p] + J (Fin g) ℚ_[p] * L) (.inr o) (.inl o) = c at e
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, mul_neg, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_sub_of_add_eq e]
  module

theorem degreeOneMatrix_add_smul {T U V : X.F → X.F} {S S' : Matrix X.I X.I ℚ_[p]} (a : gaM T S) (b : gaM U S') (c : ℚ_[p]) (h : ∀ f, V f = T f + c • U f) : gaM V (S + c • S') :=
  fun f u v i => by simp [h, a f u v, b f u v, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
theorem eu_add_smul_apply (e e' : X.E →₀ ℚ_[p]) (c : ℚ_[p]) (f : X.F) : eu (e + c • e') f = eu e f + c • eu e' f := by
  have := Finsupp.linearCombination_apply ℚ_[p] (v := fun u => ActionLogarithm u f)
  simp only [eu, ← this, map_add, map_smul]
theorem degreeOneMatrix_eu_zero : gaM (eu (0 : X.E →₀ ℚ_[p])) 0 := fun f _ _ i => by simp [eu]
theorem eu_single_eq_logarithm (e : X.E) : eu (Finsupp.single e 1) = ActionLogarithm e := funext fun f => by simp [eu]

theorem exists_supported_gaM_eu (os : ActionBySymplecticSimilitudes) (sp : HandleSymplecticLieAlgebra) (M : Matrix X.I X.I ℚ_[p]) (h : IsSymplecticSupportedOnHandles (fun _ => True) M) : ∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), gaM (eu e) M := by
  obtain ⟨s1, s2, -⟩ := sp ℚ_[p] X.g fun _ => True
  obtain ⟨η, η0, o⟩ := (os p X).2
  have sm : ∀ (c : ℚ_[p]) A, (∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), gaM (eu e) A) → ∃ e ∈ Finsupp.supported ℚ_[p] ℚ_[p] (X.G : Set X.E), gaM (eu e) (c • A) :=
    fun c A ⟨e, a, b⟩ => ⟨0 + c • e, add_mem (zero_mem _) (Submodule.smul_mem _ _ a), zero_add (c • A) ▸ degreeOneMatrix_add_smul degreeOneMatrix_eu_zero b c (eu_add_smul_apply _ _ _)⟩
  refine Submodule.span_induction ?_ ⟨0, zero_mem _, degreeOneMatrix_eu_zero⟩ (fun A B _ _ ⟨e, a, b⟩ ⟨e', a', b'⟩ =>
    ⟨e + (1 : ℚ_[p]) • e', add_mem a (Submodule.smul_mem _ _ a'), one_smul ℚ_[p] B ▸ degreeOneMatrix_add_smul b b' 1 (eu_add_smul_apply _ _ _)⟩) (fun c A _ => sm c A) (s2 M h).1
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
  have := sm ((p : ℚ_[p]) ^ N)⁻¹ _ ⟨_, Finsupp.single_mem_supported _ 1 a, eu_single_eq_logarithm e ▸ gaM_lg_of_tendsto (L := (p : ℚ_[p]) ^ N • tv v) b
    (tendsto_const_nhds.congr fun k => by rw [pw, add_sub_cancel_left, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero _ p0)])⟩
  rwa [inv_smul_smul₀ (pow_ne_zero _ p0)] at this

theorem groupAlgebraDegreeOneProjector_of (an : LogarithmConvergenceBounds) (k0 : K0) (hl : PadicCharacterCoordinates) (os : ActionBySymplecticSimilitudes) (sp : HandleSymplecticLieAlgebra) : GroupAlgebraDegreeOneProjector := by
  intro p _ X
  obtain ⟨-, -, k1, k2, -, -, k3, -, k4⟩ := k0 p X
  have ac : ∀ f : X.F, IsKilledByAugmentationPower ⊤ 2 f → IsAnalyticFunction₂ f := fun f h => mem_evS_of_polynomialOnSubgroup an isOpen_univ h
  have hm : ∀ e (f : X.F), IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → IsKilledByAugmentationPower ⊤ 2 (eu e f) ∧ eu e f 1 = 0 := fun e f a _ => ⟨(k2 e).2.2.2.1 ⊤ 2 f isOpen_univ a, ((k2 e).2.2.1 f (ac f a)).2.1⟩
  refine ⟨?_, fun M h => ⟨?_, fun i => ?_⟩⟩
  · have := X.geo.2.2.2
    obtain ⟨⟨_, e, rfl⟩, he⟩ := exists_ne (1 : X.χ.range)
    obtain ⟨S, s1, s2, -⟩ := (os p X).1 e
    obtain ⟨L, t⟩ := exists_tendsto_matrix_logarithm₂ an hl s1
    obtain ⟨c, c1, c2⟩ := logarithm_sub_half_mem_sp ⟨0, by have := X.sf.1; omega⟩ s2 t
    have c0 : c ≠ 0 := by rintro rfl; exact he (Subtype.ext (Units.ext (eq_one_of_tendsto_logarithm_zero X.odd _ c1)))
    obtain ⟨e', -, b⟩ := exists_supported_gaM_eu os sp _ ⟨c2, fun _ _ _ => ⟨trivial, trivial⟩⟩
    have k := degreeOneMatrix_add_smul degreeOneMatrix_eu_zero (degreeOneMatrix_add_smul (eu_single_eq_logarithm e ▸ gaM_lg_of_tendsto s1 t) b (-1) (eu_add_smul_apply _ _ _)) (c / 2)⁻¹ (eu_add_smul_apply _ _ _)
    rw [neg_one_smul ℚ_[p] (L - _), ← sub_eq_add_neg, sub_sub_cancel, inv_smul_smul₀ (by simpa using c0), zero_add (1 : Matrix _ _ _)] at k
    obtain ⟨u, k⟩ : ∃ u : X.E →₀ ℚ_[p], gaM (eu u) 1 := ⟨_, k⟩
    refine ⟨u, fun f a b => funext fun q => ?_⟩
    obtain ⟨l, -, -, -, l2, -⟩ := hl p X.Q X.g X.a X.b X.pro X.sf
    rw [(l2 f).1 ⟨(pl_top_two_iff_pv_two f).1 a, b⟩ q, (l2 _).1 ⟨(pl_top_two_iff_pv_two _).1 (hm _ f a b).1, (hm _ f a b).2⟩ q]
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((k f a b i).trans (by simp [one_apply]; rfl))
  · have z0 : gaM (ev (0 : GeometricWordSpace X)) 0 := fun f _ _ i => by simp [ev]
    obtain ⟨w, hw⟩ : ∃ w : GeometricWordSpace X, gaM (ev w) M := by
      refine Submodule.span_induction ?_ ⟨0, z0⟩ (fun A B _ _ ⟨e, b⟩ ⟨e', b'⟩ => ⟨_, one_smul ℚ_[p] B ▸ degreeOneMatrix_add_smul b b' 1 (k4 _ _ _)⟩)
        (fun c A _ ⟨e, b⟩ => ⟨_, zero_add (c • A) ▸ degreeOneMatrix_add_smul z0 b c (k4 _ _ _)⟩) ((sp ℚ_[p] X.g fun _ => True).2.1 M ⟨h, fun _ _ _ => ⟨trivial, trivial⟩⟩).2
      rintro _ ⟨B, B', b, b', rfl⟩
      obtain ⟨e, a, b⟩ := exists_supported_gaM_eu os sp _ b
      obtain ⟨e', a', b'⟩ := exists_supported_gaM_eu os sp _ b'
      obtain ⟨v, hv⟩ := k3 e e' a a'
      refine ⟨v, fun f s t i => ?_⟩
      rw [hv f (ac f s), Pi.sub_apply]
      refine (congrArg₂ _ (degreeOneMatrix_comp b b' (hm _) f s t i) (degreeOneMatrix_comp b' b (hm _) f s t i)).trans ?_
      simp [Ring.lie_def, sub_smul]
    refine ⟨w, fun f a i => ?_⟩
    have c : IsKilledByAugmentationPower ⊤ 2 fun _ : X.Q => f 1 := polynomialOnSubgroup_mono (O := ⊤) (c := 1) ⟨continuous_const, fun l u _ => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
      exact funext fun _ => sub_self _⟩ le_rfl one_le_two
    have d : IsKilledByAugmentationPower ⊤ 2 (f - fun _ => f 1) := (evP ⊤ 2).sub_mem a c
    have e := ((k1 w).2.1 _ _ (ac _ d) (ac _ c)).1
    rw [sub_add_cancel, ((k1 w).2.2.1 _ (ac _ c)).2.2.1 (IsLocallyConstant.const _), add_zero] at e
    rw [e, hw _ d (sub_self _), ← Finsupp.linearCombination_apply]
    simp [MonoidAlgebra.one_def]
  · rw [zero_add, pow_one]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
end ProPGrothendieck.SurfaceGroupOuterActions.A

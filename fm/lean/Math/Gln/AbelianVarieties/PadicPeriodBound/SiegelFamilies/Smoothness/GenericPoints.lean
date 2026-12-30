import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.VectorFields
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.GenericSmoothness
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.FormsGradientsRanks

open MvPolynomial Filter Topology TensorProduct Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E

theorem baire {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Countable T] {U : Set V} (ho : IsOpen U)
    (hc : IsPreconnected U) (hn : U.Nonempty) (f : T → V → ℂ) (ha : ∀ t, AnalyticOnNhd ℂ (f t) U) (h : ∀ t, ∃ x ∈ U, f t x ≠ 0) :
    ∃ x ∈ U, ∀ t, f t x ≠ 0 := by
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI := ho.locallyCompactSpace
  haveI := hn.to_subtype
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (f := fun t => {x : U | f t x ≠ 0})
    (fun t => isOpen_ne_fun (ha t).continuousOn.restrict continuous_const) fun t x => mem_closure_iff_frequently.2 fun e => by
      obtain ⟨z, hz, z0⟩ := h t
      refine z0 ((ha t).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc x.2 ?_ hz)
      rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact e.mono fun y hy => not_not.1 hy).nonempty
  exact ⟨x, x.2, Set.mem_iInter.1 hx⟩

theorem cnt_mv {σ R S : Type} [Finite σ] [CommRing R] [Countable R] {f : MvPolynomial σ R → S} (h : Function.Surjective f) : Countable S :=
  haveI : Countable (MvPolynomial σ R) := Countable.of_equiv _ (basisMonomials σ R).repr.toEquiv.symm
  h.countable

variable {L B κ : Type} [CommRing L] [CommRing B] [Algebra L ℂ] [FaithfulSMul L ℂ] {g : ℕ}

theorem desc [IsDomain L] {v : κ → ℂ} {i : κ} (hi : v i = 1) (x : Option (Fin g) → κ)
    (h : ∀ t : Fin (g + 2) → κ, ∃ (Q : MvPolynomial (Fin (g + 2)) ℂ) (e k : ℕ), Q ≠ 0 ∧ (rename t Q).IsHomogeneous e ∧ X i ^ k * rename t Q ∈
      Submodule.span ℂ {F : MvPolynomial κ ℂ | (∀ d, F.coeff d ∈ (algebraMap L ℂ).range) ∧ eval v F = 0}) : ¬AlgebraicIndependent L (v ∘ x) := by
  intro a
  replace a : AlgebraicIndependent L (v ∘ (x ∘ _root_.finSuccEquiv g)) := a.comp _ (_root_.finSuccEquiv g).injective
  generalize x ∘ _root_.finSuccEquiv g = y at a
  letI := FractionRing.liftAlgebra L ℂ
  haveI := FractionRing.isScalarTower_liftAlgebra L ℂ
  haveI : Module.Flat L ℂ := .trans L (FractionRing L) ℂ
  let ψ : ∀ {τ : Type}, (τ → ℂ) → MvPolynomial τ ℂ →ₐ[ℂ] ℂ ⊗[L] ℂ := fun w => aeval fun j => 1 ⊗ₜ w j
  have e1 : ∀ {τ : Type} (w : τ → ℂ), ψ w = (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (aeval (R := L) w)).comp
      (algebraTensorAlgEquiv L ℂ).symm.toAlgHom := fun w => algHom_ext fun j => by simp [ψ]
  have e2 : Function.Injective (ψ (v ∘ y)) := by
    rw [e1]
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) (aeval (R := L) (v ∘ y)).toLinearMap a).comp
      (algebraTensorAlgEquiv L ℂ).symm.injective
  obtain ⟨Q, e, k, q0, q1, q2⟩ := h (Fin.cons i y)
  rw [IsHomogeneous.rename_isHomogeneous_iff (Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => a.transcendental j (by
    rw [Function.comp, hj, hi]; exact isAlgebraic_one), a.injective.of_comp⟩)] at q1
  have e3 : ψ v (X i ^ k * rename (Fin.cons i y : Fin (g + 2) → κ) Q) = 0 := (Submodule.span_le (p := LinearMap.ker (ψ v).toLinearMap)).2 (by
    rintro F ⟨b, c⟩
    obtain ⟨G, rfl⟩ := mem_range_map_iff_coeffs_subset.2 (show (F.coeffs : Set ℂ) ⊆ Set.range (algebraMap L ℂ) from fun z hz => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact b d)
    rw [eval_map, ← aeval_def] at c
    change ψ v _ = 0
    rw [e1]
    simp [c]) q2
  let D : MvPolynomial (Fin (g + 2)) ℂ →ₐ[ℂ] MvPolynomial (Fin (g + 1)) ℂ := aeval (Fin.cons 1 X)
  have e4 : (ψ v).comp (rename (Fin.cons i y : Fin (g + 2) → κ)) = (ψ (v ∘ y)).comp D := algHom_ext (Fin.cases
    (by simp [ψ, D, hi, Algebra.TensorProduct.one_def]) fun j => by simp [ψ, D])
  have e5 : D Q = 0 := e2 (by
    rw [map_mul, map_pow, show ψ v (X i) = 1 by simp [ψ, hi, Algebra.TensorProduct.one_def], one_pow, one_mul] at e3
    exact (DFunLike.congr_fun e4 Q).symm.trans (e3.trans (map_zero _).symm))
  refine mul_ne_zero (X_ne_zero 0) q0 (MvPolynomial.funext fun z => ?_)
  rw [map_mul, eval_X, map_zero]
  by_cases z0 : z 0 = 0
  · rw [z0, zero_mul]
  have e6 : (aeval fun j => ((z 0)⁻¹ • z) (Fin.succ j)).comp D = aeval ((z 0)⁻¹ • z) := algHom_ext (Fin.cases (by simp [D, z0]) fun j => by simp [D])
  have e7 := DFunLike.congr_fun e6 Q
  rw [AlgHom.comp_apply, e5, map_zero, aeval_eq_eval, hom_smul q1] at e7
  rw [(mul_eq_zero.1 e7.symm).resolve_left (pow_ne_zero _ (inv_ne_zero z0)), mul_zero]

variable (L) in
def acl [IsDomain L] : IntermediateField ℚ ℂ :=
  Subfield.toIntermediateField { (Subalgebra.algebraicClosure L ℂ).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv_iff.2 h }
    fun q => SubfieldClass.ratCast_mem _ q

theorem mem_algebraicClosure_of_monic_root [IsDomain L] {P : Type} [CommRing P] (f : P →+* ℂ) (hf : ∀ p, f p ∈ acl L) {A : Polynomial P} (hA : A.Monic) {x : ℂ}
    (h : A.eval₂ f x = 0) : x ∈ acl L := by
  have : IsIntegral (Subalgebra.algebraicClosure L ℂ) x := ⟨A.map (f.codRestrict (Subalgebra.algebraicClosure L ℂ) hf), hA.map _, by
    rw [Polynomial.eval₂_map]; exact h⟩
  exact this.isAlgebraic.restrictScalars L

variable [Fintype κ] [Algebra B ℂ]

theorem s1_of [Algebra L B] [IsScalarTower L B ℂ] [FaithfulSMul B ℂ] (a : Fin g → κ → B) (W : κ → Fin g → ℂ) (h1 : ∀ i k, W i k ∈ (algebraMap L ℂ).range)
    (h2 : ∀ i, W i ∈ Submodule.span B (Set.range fun j k => algebraMap B ℂ (a k j))) (h3 : ∀ v : Fin g → ℂ, (∀ i, W i ⬝ᵥ v = 0) → v = 0) :
    ∃ s : L, s ≠ 0 ∧ S1 a (algebraMap L B s) := by
  classical
  obtain ⟨N, hN⟩ := (of W).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => h3 v (congrFun e))
  have hN' : LinearMap.toMatrix' N * of W = 1 := toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact hN)
  obtain ⟨p, hp⟩ := minor (a := fun k i => W i k) (s := 1) ⟨LinearMap.toMatrix' N, fun k l =>
    (congrFun (congrFun hN' l) k).trans (by rw [one_apply]; simp only [eq_comm])⟩ Ideal.isPrime_bot one_ne_zero
  choose w hw using h1
  choose β hβ using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (h2 i)
  have e : ∀ i k, ∑ j, β i j * a k j = algebraMap L B (w i k) := fun i k => FaithfulSMul.algebraMap_injective B ℂ (by
    rw [← IsScalarTower.algebraMap_apply, hw, ← hβ, Finset.sum_apply, map_sum]
    simp only [map_mul, Pi.smul_apply, Algebra.smul_def])
  let M : Matrix (Fin g) (Fin g) L := of fun k l => w (p l) k
  refine ⟨M.det, fun z => hp ?_, fun l j => ∑ m, algebraMap L B (adjugate M m l) * β (p m) j, fun k l => ?_⟩
  · have := (algebraMap L ℂ).map_det M
    rw [z, map_zero] at this
    exact Eq.trans (congrArg det (Matrix.ext fun k l => (hw _ _).symm)) this.symm
  · simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e, ← map_mul, ← map_sum]
    have := congrFun (congrFun (mul_adjugate M) k) l
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [Finset.sum_congr rfl fun m _ => mul_comm _ _, show ∑ m, w (p m) k * adjugate M m l = _ from this]
    split_ifs <;> simp

theorem add_id {θ : κ → (Fin g → ℂ) → ℂ} (hθ : ∀ i, Q.Ent (θ i)) {v : Fin g → ℂ} {i : κ} (hi : θ i v ≠ 0) (M : Submodule B (Fin g → ℂ))
    (hu : ∀ j, θ j v / θ i v ∈ (algebraMap B ℂ).range) (ha : ∀ j, (fun k => pd k (θ j) v / θ i v - θ j v / θ i v * (pd k (θ i) v / θ i v)) ∈ M)
    {N : κ → ℂ} (hN : ∀ b, N b ∈ (algebraMap B ℂ).range) (e1 : θ i v ^ 4 = ∑ b, N b * θ b (v + v))
    {c : κ → κ → κ × κ × κ × κ → ℂ} (hc : ∀ b a p, c b a p ∈ (algebraMap B ℂ).range)
    (e2 : ∀ b a z, θ b (z + v) * θ a (z - v) = ∑ p, c b a p * (θ p.1 z * θ p.2.1 z * (θ p.2.2.1 v * θ p.2.2.2 v))) :
    ∃ μ : Fin g → ℂ, ∀ a, (fun k => pd k (θ a) 0) - θ a 0 • μ ∈ M := by
  have sm : ∀ {r m}, r ∈ (algebraMap B ℂ).range → m ∈ M → r • m ∈ M := by
    rintro _ m ⟨r, rfl⟩ hm
    rw [algebraMap_smul]
    exact M.smul_mem r hm
  refine ⟨fun k => 2 * (pd k (θ i) v / θ i v) - (∑ b, N b * pd k (θ b) (v + v)) / θ i v ^ 4, fun a => ?_⟩
  convert sum_mem fun b (_ : b ∈ Finset.univ) => sm (hN b) (sum_mem fun p (_ : p ∈ Finset.univ) =>
    sm (mul_mem (hc b a p) (mul_mem (hu p.2.2.1) (hu p.2.2.2))) (add_mem (sm (hu p.2.1) (ha p.1)) (sm (hu p.1) (ha p.2.1)))) using 1
  funext k
  have d : ∀ b, pd k (θ b) (v + v) * θ a 0 + θ b (v + v) * pd k (θ a) 0 =
      ∑ p, c b a p * ((pd k (θ p.1) v * θ p.2.1 v + θ p.1 v * pd k (θ p.2.1) v) * (θ p.2.2.1 v * θ p.2.2.2 v)) := fun b => by
    have l := (Q.line (hθ b) k (v + v)).fun_mul (Q.line (hθ a) k 0)
    have r := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (((Q.line (hθ p.1) k v).fun_mul (Q.line (hθ p.2.1) k v)).mul_const (θ p.2.2.1 v * θ p.2.2.2 v)).const_mul (c b a p)
    simp only [← e2, add_right_comm v _ v, add_sub_cancel_left, zero_smul, add_zero, zero_add] at l r
    exact l.unique r
  have d2 : ∀ b, ∑ p, c b a p * (θ p.2.2.1 v / θ i v * (θ p.2.2.2 v / θ i v)) *
      (θ p.2.1 v / θ i v * (pd k (θ p.1) v / θ i v - θ p.1 v / θ i v * (pd k (θ i) v / θ i v)) +
        θ p.1 v / θ i v * (pd k (θ p.2.1) v / θ i v - θ p.2.1 v / θ i v * (pd k (θ i) v / θ i v))) =
      θ b (v + v) * ((pd k (θ a) 0 - θ a 0 * (2 * (pd k (θ i) v / θ i v))) / θ i v ^ 4) + pd k (θ b) (v + v) * (θ a 0 / θ i v ^ 4) := fun b => by
    have e := e2 b a v
    rw [sub_self] at e
    refine Eq.trans (b := (pd k (θ b) (v + v) * θ a 0 + θ b (v + v) * pd k (θ a) 0) / θ i v ^ 4 -
      θ b (v + v) * θ a 0 * (2 * (pd k (θ i) v / θ i v) / θ i v ^ 4)) ?_ (by ring)
    rw [d, e, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, d2]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, ← e1]
  field_simp
  ring

end MumfordTateTateForms.LG.LevelRing.E

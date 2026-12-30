import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Coordinates
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart01
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.GradedQuotient
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.ProjectivePoints
import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.Defs

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints ThetaAlgebraization BLaw

theorem galois_trace_and_span_embeddings (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (C : Finset Ω) : ∃ (L : IntermediateField k Ω) (_ : Fintype (L ≃ₐ[k] L))
      (s : (L ≃ₐ[k] L) → Ω ≃ₐ[k] Ω), (∀ z ∈ C, z ∈ L) ∧
      (∀ z : L, ∃ y, algebraMap k Ω y = ∑ q, s q z) ∧ ∃ q, (∀ z : L, s q z = z) ∧
      ∀ v, v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t) := by
  classical
  let L := (FiniteGaloisIntermediateField.adjoin k (C : Set Ω)).toIntermediateField
  have e : ∀ (q : L ≃ₐ[k] L) (z : L), q.liftNormal Ω z = q z := fun q => q.liftNormal_commutes Ω
  refine ⟨L, inferInstance, fun q => q.liftNormal Ω,
    fun z hz => FiniteGaloisIntermediateField.subset_adjoin k _ hz, fun z => ⟨Algebra.trace k L z, ?_⟩,
    1, e 1, fun v => ?_⟩
  · simpa [e] using congrArg (algebraMap L Ω) (trace_eq_sum_automorphisms (K := k) z)
  by_contra c
  obtain ⟨l, l0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun k =>
    c (Submodule.eq_top_iff'.1 k v))
  let χ : (L ≃ₐ[k] L) → L →* Ω := fun q => (L.val : L →* Ω).comp (q : L →* L)
  have inj : Function.Injective χ := fun q q' e => AlgEquiv.ext fun z =>
    Subtype.ext (DFunLike.congr_fun e z)
  refine l0 ((Pi.basisFun Ω _).ext fun q => Eq.trans (by simp) (Fintype.linearIndependent_iff.1
    ((linearIndependent_monoidHom L Ω).comp χ inj) (fun q => l (Pi.single q 1)) (funext fun z => ?_) q))
  have := LinearMap.mem_ker.1 (hl (Submodule.subset_span ⟨z, rfl⟩))
  beta_reduce at this
  rw [← (Pi.basisFun Ω _).sum_repr fun q : L ≃ₐ[k] L => q.liftNormal Ω z, map_sum] at this
  simpa [χ, e, mul_comm] using this

theorem laws_algebraMap_of_galois_stable {k Ω α J κ : Type} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [Finite κ]
    {ι : J → Type} {x : α → ∀ j, ι j → Ω} {y : α → κ → Ω}
    (h : Laws (RingHom.id Ω) x y) (hg : ∀ (g : Ω ≃ₐ[k] Ω) a, ∃ b,
      (∀ j, ∃ c : Ω, c ≠ 0 ∧ (fun i => g (x b j i)) = c • x a j) ∧
        ∃ c : Ω, (fun i => g (y b i)) = c • y a) : Laws (algebraMap k Ω) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, p3⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, s, h₁, tr, q₀, e₁, sp⟩ := galois_trace_and_span_embeddings k (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  choose tr htr using tr
  let I := L ≃ₐ[k] L
  let V : I → α → κ → Ω := fun q a i =>
    eval₂ (s q : Ω →+* Ω) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k Ω) (fun t => x a t.1 t.2)
      (cf (fun z => if h : z ∈ L then tr (t * ⟨z, h⟩) else 0) (p i)) =
      ∑ q : I, V q a i * s q t := fun t a i => by
    rw [eval_mapCoeffs]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [htr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [IntermediateField.coe_mul, map_mul]
    change _ = s q _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * s q t ≠ 0 := by
    by_contra! H
    have : ∀ v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t), ∑ q, V q a₀ i * v q = 0 :=
      fun v hv => by
        induction hv using Submodule.span_induction with
        | mem v hv => exact hv.elim fun t e => e ▸ H t
        | zero => simp
        | add _ _ _ _ a b => simp [mul_add, Finset.sum_add_distrib, a, b]
        | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
            ← Finset.mul_sum, a, mul_zero]
    refine hi (Eq.trans ?_ (by simpa [Pi.single_apply] using this _ (sp (Pi.single q₀ 1)) :
      V q₀ a₀ i = 0))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e₁ ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : Ω, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, hv⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := p3 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * (s q u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left (s q : Ω →+* Ω) (RingHom.id Ω) (fun t => x b t.1 t.2) (p i)
    have e3 := scale (s q : Ω →+* Ω) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (prod_ne d c0), mul_assoc]
    exact (e2.trans e3).symm.trans (congrArg _ (congrFun hv i))
  refine ⟨fun i => cf _ (p i), d, fun i => isWeightedHomogeneous_cf _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * s q t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

theorem exists_mem_span_map_and_eval_eq_zero {ι L Ω : Type} [Field L] [Field Ω] (ε : Ω →+* L) (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι Ω), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → Ω, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace Ω L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k Ω G ι : Type} [Field k] [Field Ω] [Algebra k Ω] {x : G → ι → Ω}

variable (k x) in
noncomputable def polynomialIdeal : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × Ω => eval₂Hom (algebraMap k Ω) (z.2 • x z.1))

theorem mem_polynomialIdeal_iff {p : MvPolynomial ι k} :
    p ∈ polynomialIdeal k x ↔ ∀ a (c : Ω), eval₂ (algebraMap k Ω) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

theorem homogeneousComponent_mem_polynomialIdeal [Infinite Ω] {p : MvPolynomial ι k} (h : p ∈ polynomialIdeal k x) (n : ℕ) :
    homogeneousComponent n p ∈ polynomialIdeal k x := by
  refine mem_polynomialIdeal_iff.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k Ω) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← mem_polynomialIdeal_iff.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [bvar_smul (homogeneousComponent_isHomogeneous i p), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [bvar_smul (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

variable [IsGalois k Ω] (h : PS x)
  (sm : ∀ (g : Ω ≃ₐ[k] Ω) a, ∃ (b : G) (c : Ω), (fun i => g (x a i)) = c • x b)
include sm

theorem embeddedTorus_desc {R : Type} [CommRing R] (τ : MvPolynomial ι Ω →+* R)
    (hτ : ∀ p ∈ polynomialIdeal k x, τ (map (algebraMap k Ω) p) = 0) {f : MvPolynomial ι Ω}
    (hf : ∀ a (c : Ω), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨L, _, s, h₁, tr, q₀, e₁, sp⟩ := galois_trace_and_span_embeddings k f.coeffs
  have m : ∀ d, f.coeff d ∈ L := fun d => by
    by_cases e : f.coeff d = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (coeff_mem_coeffs d e)
  have key : ∀ v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t),
      τ (∑ q, C (v q) * map (s q : Ω →+* Ω) f) = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t, rfl⟩ := hv
      obtain ⟨p, hp⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k Ω)
        (x := ∑ q, C (s q t) * map (s q : Ω →+* Ω) f)).2 fun c hc => by
          obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
          simpa [coeff_sum, coeff_map] using tr (t * ⟨_, m d⟩)
      rw [← hp]
      refine hτ p (mem_polynomialIdeal_iff.2 fun a c => (MvPolynomial.eval_map _ _ _).symm.trans ?_)
      rw [hp, map_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨b, c', e⟩ := sm (s q).symm a
      have := congrArg (s q : Ω →+* Ω) (hf b ((s q).symm c * c'))
      rw [mul_smul, ← e, map_zero, ← eval₂_id, eval₂_comp_left, RingHom.comp_id] at this
      rw [map_mul, MvPolynomial.eval_map]
      refine mul_eq_zero_of_right _ (Eq.trans (congrArg (eval₂ _ · f) (funext fun i => ?_)) this)
      simp
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, ← Finset.mul_sum,
        map_mul τ, a, mul_zero]
  classical
  have := key _ (sp (Pi.single q₀ 1))
  rwa [Finset.sum_eq_single q₀ (fun q _ e => by simp [e]) (by simp), Pi.single_eq_same, C_1, one_mul,
    show map (s q₀ : Ω →+* Ω) f = f from ext _ _ fun d => (coeff_map _ _ _).trans (e₁ ⟨_, m d⟩)] at this

include h

open TensorProduct in
theorem isDomain_tensor_of_ker_eq_polynomialIdeal [Nonempty G] {A : Type} [CommRing A] [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔ p ∈ polynomialIdeal k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  let ε : Ω →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k Ω) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have t3 : ∀ a (c : Ω) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 := fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (mem_polynomialIdeal_iff.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have t4 : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : Ω), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact embeddedTorus_desc sm (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp => (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    ‹Nonempty G›.elim fun a => by simpa using t3 a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := exists_mem_span_map_and_eval_eq_zero ε.toRingHom f
    obtain ⟨T', b1, b2⟩ := exists_mem_span_map_and_eval_eq_zero ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => t4 b1 fun q' hq' => by_contra fun c' =>
      c (t4 a1 fun q hq => (h.irr q q' fun a c => ?_).resolve_right c')
    have := t3 a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (b2 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_point_iff_homogeneous_eval_eq_zero [Finite ι] [Nonempty G] [Infinite Ω] : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : Coord X ι) (θ : (spec (algebraMap k Ω) ⟶ X) ≃ G),
      (∀ P, c.IsCoordinateVector P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : spec e ⟶ X, c.IsCoordinateVector P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Ω) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔ p ∈ polynomialIdeal k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (polynomialIdeal k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (homogeneousComponent_mem_polynomialIdeal ((z _).1 e) n)
  obtain ⟨_⟩ := bvar_grade hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := isDomain_tensor_of_ker_eq_polynomialIdeal h sm hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (specMap (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := isDomain_tensor_of_ker_eq_polynomialIdeal h sm hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → Ω, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have pts : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : spec e ⟶ projOverSpec _, (bvarCo g hπ).IsCoordinateVector P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Ω) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (bvar_pts g hπ hk e hy).trans (forall₃_congr fun p d hp => imp_congr_left
      ((z p).trans (mem_polynomialIdeal_iff.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [bvar_smul hp, H, mul_zero]⟩)))
  choose P hP using fun a => (pts _ (algebraMap k Ω) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (Coord.IsCoordinateVector.smul _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (bvarCo g hπ).exists_at Q.left
    have y1 : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have y0 : y ≠ 0 := fun e => y1.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ := h.closed y y0 fun f hf => embeddedTorus_desc sm (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (bvar_pts g hπ hk _ y1).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, Coord.IsCoordinateVector.ext _ ((Coord.IsCoordinateVector.smul _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul y0), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := ‹Nonempty G›
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, bvar_proper g hπ, bvar_integral _ (bvar_one g j) fun e => hj.ne_zero ?_,
    bvarCo g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, pts⟩
  · simpa using mem_polynomialIdeal_iff.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end TorusPolarisation.T

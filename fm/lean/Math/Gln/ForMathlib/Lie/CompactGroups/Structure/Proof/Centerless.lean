import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Bound
import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.LieAlgebra
import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Rigidity

open NormedSpace
open scoped Matrix RealInnerProductSpace commutatorElement

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hasDerivAt_clm {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {f : ℝ → L →L[ℝ] L} {f' : L →L[ℝ] L} {t : ℝ} (h : ∀ x, HasDerivAt (fun s => f s x) (f' x) t) :
    HasDerivAt f f' t := by
  let b := stdOrthonormalBasis ℝ L
  have e (T : L →L[ℝ] L) : T = ∑ i, ContinuousLinearMap.smulRightL ℝ L L (innerSL ℝ (b i)) (T (b i)) := by
    ext1 x
    conv_lhs => rw [← b.sum_repr' x]
    simp
  rw [funext fun s => e (f s), e f']
  exact HasDerivAt.fun_sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ L L (innerSL ℝ (b i))).hasFDerivAt.comp_hasDerivAt t (h _)

theorem commutatorElement_mul_center {G : Type*} [Group G] (k l : G) {z w : G} (hz : z ∈ Subgroup.center G)
    (hw : w ∈ Subgroup.center G) : ⁅k * z, l * w⁆ = ⁅k, l⁆ := by
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 hz l).symm,
    Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 hw k).symm, Subgroup.mem_center_iff.1 hz w]
  group

variable {G n : Type*} [Fintype n]

private theorem exists_coordinates (W : Submodule ℝ (Matrix n n ℝ)) :
    ∃ (d : ℕ) (j : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix n n ℝ) (r : Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ x, j x ∈ W) ∧ (∀ X ∈ W, j (r X) = X) ∧ (∀ x, r (j x) = x) ∧ ∀ x y, ⟪x, y⟫ = traceInner (j x) (j y) := by
  let c : InnerProductSpace.Core ℝ W :=
    { inner x y := traceInner x.1 y.1
      conj_inner_symm x y := traceInner_comm ..
      re_inner_nonneg x := traceInner_self_nonneg _
      add_left := by simp
      smul_left := by simp
      definite x h := Subtype.ext (traceInner_self_eq_zero.1 h) }
  let _ := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := .ofCore c.toCore
  let e := (stdOrthonormalBasis ℝ W).repr
  obtain ⟨P, hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hP (X : W) : P X = X := congr($hP X)
  exact ⟨_, W.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap, e.toLinearEquiv.toLinearMap ∘ₗ P, fun x => (e.symm x).2,
    fun X hX => by simp [hP ⟨X, hX⟩], fun x => by simp [hP], fun x y => (e.symm.inner_map_map x y).symm⟩

variable [DecidableEq n] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {σ : G →* Matrix n n ℝ}
  (hσ : Continuous σ)

include hσ

open scoped Matrix.Norms.Operator in
private theorem exists_finite_conj_of_orthogonal (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ) :
    ∃ s : Set (LieSubalgebra ℝ (Matrix n n ℝ)), s.Finite ∧ ∀ 𝔨 ≤ lieAlgebra σ ⊤,
      (∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0) → ∃ 𝔩 ∈ s, ∃ g, ∀ X, X ∈ 𝔨 ↔ σ g * X * σ g⁻¹ ∈ 𝔩 := by
  obtain ⟨d, j, r, jm, jr, rj, ij⟩ := exists_coordinates (lieAlgebra σ ⊤).toSubmodule
  have inj : Function.Injective j := Function.LeftInverse.injective rj
  have skew (x) : (j x)ᵀ = -j x := transpose_eq_neg_of_mem_lieAlgebra hσ orth (jm x)
  have top : IsClosed ((⊤ : Subgroup G) : Set G) := by simp
  let br : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun x y => r ⁅j x, j y⁆) (by simp) (by simp) (by simp) (by simp))
  have jb (x y) : j (br x y) = ⁅j x, j y⁆ := jr _ ((lieAlgebra σ ⊤).lie_mem (jm x) (jm y))
  have am (g x) : j (r (σ g * j x * σ g⁻¹)) = σ g * j x * σ g⁻¹ :=
    jr _ (conj_mem_lieAlgebra hσ top top (by simp) (jm x))
  let a : G →* (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun g := LinearMap.toContinuousLinearMap (r ∘ₗ LinearMap.mulLeftRight ℝ (σ g, σ g⁻¹) ∘ₗ j)
      map_one' := by ext1 x; simp [rj]
      map_mul' g h := by ext1 x; simp [am]; simp [mul_assoc] }
  have ja (g x) : j (a g x) = σ g * j x * σ g⁻¹ := am g x
  have cancel (g : G) (X : Matrix n n ℝ) : σ g⁻¹ * (σ g * X) = X := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have B : IsInvariantBracket br := ⟨fun x y => inj (by rw [map_neg, jb, jb, lie_skew]),
    fun x y z => inj (by simp only [map_add, jb]; exact leibniz_lie _ _ _),
    fun x y z => by rw [ij, ij, jb, jb, traceInner_lie (skew x)]⟩
  have A : IsAdjointAction br a := by
    refine ⟨continuous_clm_apply.2 fun x => r.continuous_of_finiteDimensional.comp
      (show Continuous fun g => σ g * j x * σ g⁻¹ by fun_prop), fun g x y => ?_,
      fun g x y => inj (by simp only [ja, jb, Ring.lie_def, mul_sub, sub_mul, mul_assoc, cancel]), fun x => ?_⟩
    · have inv (g) : σ g⁻¹ = (σ g)ᵀ := by rw [← mul_one (σ g⁻¹), ← show σ g * (σ g)ᵀ = 1 from (orth g).2, cancel]
      rw [ij, ij, ja, ja, ← traceInner_conj (orth g⁻¹), ← inv g⁻¹, map_inv_conj]
    · choose u _ e using (mem_lieAlgebra hσ top).1 (jm x)
      have d (X) (y) := (LinearMap.toContinuousLinearMap r).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_conj X (j y))
      refine ⟨fun t => u t * (u 0)⁻¹, by simp, hasDerivAt_clm fun y => (d (j x) y).congr_of_eventuallyEq
        (.of_forall fun t => congrArg r ?_), hasDerivAt_clm fun y => ((d (-j x) y).congr_deriv
          ((congrArg r (neg_lie ..)).trans (map_neg r _))).congr_of_eventuallyEq (.of_forall fun t => congrArg r ?_)⟩
      all_goals simp [e, map_inv_eq_exp (e _)]; rfl
  let alg (P : {P // IsCenterlessProjection br P}) : LieSubalgebra ℝ (Matrix n n ℝ) :=
    { toSubmodule := (LinearMap.range P.1.toLinearMap).map j
      lie_mem' := by
        rintro _ _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, P.2.closed u v⟩, jb _ _⟩ }
  obtain ⟨s, hs⟩ := exists_finset_conj_eq B A (C := √(Fintype.card n) * (Fintype.card n + 1)) fun P hP x ε hε h => by
    have := traceInner_self_le_of_lie (𝔨 := alg ⟨P, hP⟩) (by rintro _ ⟨u, -, rfl⟩; exact skew u) (by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ hz
      rw [show P.toLinearMap u = 0 from hP.center _ (hP.idem u) fun y =>
        inj (by rw [B.anti, map_neg, jb, map_zero, neg_eq_zero]; exact hz _ ⟨_, ⟨y, rfl⟩, rfl⟩), map_zero])
      (X := j (P x)) ⟨_, ⟨x, rfl⟩, rfl⟩ hε (by
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        rw [← jb, ← ij, ← ij, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2)
    rw [← ij, real_inner_self_eq_norm_sq] at this
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans_eq ?_)
    rw [mul_assoc, mul_pow √_, Real.sq_sqrt (by positivity)]
  refine ⟨alg '' s, s.finite_toSet.image _, fun 𝔨 le center => ?_⟩
  let W := 𝔨.toSubmodule.comap j
  have fix {x} (hx : x ∈ W) : W.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
  have mem (x) : j (W.starProjection x) ∈ 𝔨 := W.starProjection_apply_mem x
  have hr {X} (hX : X ∈ 𝔨) : r X ∈ W := show j _ ∈ 𝔨 from (jr _ (le hX)).symm ▸ hX
  obtain ⟨P, hP, g, e⟩ := hs W.starProjection ⟨W.inner_starProjection_left_eq_right, fun x => fix (mem x),
    fun x y => fix (show j _ ∈ 𝔨 from jb _ _ ▸ 𝔨.lie_mem (mem x) (mem y)), fun z hz h => inj (by
      rw [map_zero]
      refine center _ (hz ▸ mem z) fun X hX => ?_
      rw [← jr _ (le hX), ← jb, ← fix (hr hX), B.anti, h, neg_zero, map_zero])⟩
  have eP (x) : j (P.1 x) = σ g * j (W.starProjection (a g⁻¹ x)) * σ g⁻¹ := by rw [← e, ← ja]; rfl
  refine ⟨_, ⟨P, hP, rfl⟩, g, fun X => ⟨fun hX => ⟨_, ⟨a g (r X), rfl⟩, (eP _).trans ?_⟩, ?_⟩⟩
  · rw [show a g⁻¹ (a g (r X)) = r X from inj (by rw [ja, ja, map_inv_conj]), fix (hr hX), jr _ (le hX)]
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    rw [← map_inv_conj (σ := σ) g X, ← h, ContinuousLinearMap.coe_coe, eP, map_inv_conj]
    exact mem _

theorem exists_finite_conj : ∃ s : Set (LieSubalgebra ℝ (Matrix n n ℝ)), s.Finite ∧ ∀ 𝔨 ≤ lieAlgebra σ ⊤,
    (∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0) → ∃ 𝔩 ∈ s, ∃ g, ∀ X, X ∈ 𝔨 ↔ σ g * X * σ g⁻¹ ∈ 𝔩 := by
  obtain ⟨Q, hQ⟩ := exists_conj_mem_orthogonalGroup σ hσ
  let τ : G →* Matrix n n ℝ := ⟨⟨fun g => Q.val * σ g * (Q⁻¹).val, by simp⟩, by simp [mul_assoc]⟩
  have hτ : Continuous τ := show Continuous fun g => Q.val * σ g * (Q⁻¹).val by fun_prop
  let c := (Matrix.lieConj Q.val Q.invertible).toLieHom
  have hc (X) : c X = Q.val * X * (Q⁻¹).val := by simp [c]
  have inj : Function.Injective c := (Matrix.lieConj Q.val Q.invertible).injective
  obtain ⟨s, fin, hs⟩ := exists_finite_conj_of_orthogonal hτ hQ
  refine ⟨LieSubalgebra.comap c '' s, fin.image _, fun 𝔨 le center => ?_⟩
  obtain ⟨𝔩, h𝔩, g, h⟩ := hs (𝔨.map c) (by
      rintro _ ⟨X, hX, rfl⟩
      refine (mem_lieAlgebra hτ (by simp)).2 fun t => ((mem_lieAlgebra hσ (by simp)).1 (le hX) t).imp fun g hg => ⟨hg.1, ?_⟩
      rw [show c.toLinearMap X = c X from rfl, ← map_smul, hc, Matrix.exp_units_conj, ← hg.2]
      rfl) (by
    rintro _ ⟨Z, hZ, rfl⟩ h
    rw [center Z hZ fun X hX => inj ((c.map_lie X Z).trans ((h _ ⟨X, hX, rfl⟩).trans (map_zero c).symm)), map_zero])
  refine ⟨_, ⟨𝔩, h𝔩, rfl⟩, g, fun X => ?_⟩
  rw [LieSubalgebra.mem_comap, show c (σ g * X * σ g⁻¹) = τ g * c X * τ g⁻¹ by simp [hc, τ, mul_assoc], ← h]
  exact ⟨fun hX => ⟨X, hX, rfl⟩, fun ⟨Y, hY, e⟩ => inj e ▸ hY⟩

omit [IsTopologicalGroup G] in
open scoped Matrix.Norms.Operator in
theorem eq_zero_of_isPerfect [PreconnectedSpace G] [Group.IsPerfect G] (inj : Function.Injective σ)
    (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ) :
    ∀ Z ∈ lieAlgebra σ ⊤, (∀ X ∈ lieAlgebra σ ⊤, ⁅X, Z⁆ = 0) → Z = 0 := by
  obtain ⟨𝔨, le, center, split⟩ := exists_exp_mul_exp_central (G := MonoidHom.mrange σ) (isCompact_range hσ)
    (isPreconnected_range hσ) (by rintro _ ⟨g, rfl⟩; exact orth g)
  let K := Subgroup.closure {g | ∃ X ∈ 𝔨, σ g = exp X}
  have top : ⊤ ≤ K := by
    rw [← Group.IsPerfect.commutator_eq_top, commutator_def, Subgroup.commutator_le]
    have split (g) : ∃ k ∈ K, ∃ z ∈ Subgroup.center G, k * z = g := by
      obtain ⟨X, hX, Z, hZ, comm, e⟩ := split _ ⟨g, rfl⟩
      obtain ⟨k, hk⟩ := le hX 1
      obtain ⟨z, hz⟩ := hZ 1
      rw [one_smul] at hk hz
      exact ⟨k, Subgroup.subset_closure ⟨X, hX, hk⟩, z, Subgroup.mem_center_iff.2 fun h => inj (by
        rw [map_mul, map_mul, hz]
        exact (comm _ ⟨h, rfl⟩).exp_left.symm.eq), inj (by rw [map_mul, hk, hz, e])⟩
    intro g _ h _
    obtain ⟨k, hk, z, hz, rfl⟩ := split g
    obtain ⟨l, hl, w, hw, rfl⟩ := split h
    rw [commutatorElement_mul_center k l hz hw]
    exact mul_mem (mul_mem (mul_mem hk hl) (inv_mem hk)) (inv_mem hl)
  have reach (g) : σ g ∈ reachable (𝔨 : Set (Matrix n n ℝ)) := by
    induction top (Subgroup.mem_top g) using Subgroup.closure_induction'' with
    | mem _ h => obtain ⟨X, hX, e⟩ := h; exact e ▸ exp_mem hX
    | inv_mem _ h => obtain ⟨X, hX, e⟩ := h; exact map_inv_eq_exp e ▸ exp_mem (neg_mem hX)
    | one => exact map_one σ ▸ one_mem _
    | mul _ _ _ _ a b => exact map_mul σ _ _ ▸ mul_mem a b
  refine fun Z hZ h => center Z ((LieSubalgebra.lieSpan_eq 𝔨).le (lieAlgebraOf_reachable_subset fun t => ?_))
    fun X hX => h X ((mem_lieAlgebra hσ (by simp)).2 fun t => (le hX t).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨g, -, e⟩ := (mem_lieAlgebra hσ (by simp)).1 hZ t
  exact Set.mem_of_eq_of_mem e.symm (reach g)

end Science.CompactGroups

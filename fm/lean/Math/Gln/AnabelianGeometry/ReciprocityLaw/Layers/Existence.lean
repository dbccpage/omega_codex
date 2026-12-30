import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Classes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Existence
open Matrix Topology Extension

section groups
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem exists_finite_dense_of_isOpenEmbedding [IsTopologicalGroup G] [CompactSpace G]
    (φ : H →* G) (hφ : IsOpenEmbedding φ) (S : Finset G)
    (hS : Dense (Subgroup.closure (S : Set G) : Set G)) :
    ∃ T : Set H, T.Finite ∧ Dense (Subgroup.closure T : Set H) := by
  let D := Subgroup.closure (S : Set G)
  have : Finite (G ⧸ φ.range) := φ.range.quotient_finite_of_isOpen hφ.isOpen_range
  have : φ.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG D := Group.closure_finset_fg S
  have : Group.FG ((φ.range.subgroupOf D).map D.subtype) :=
    Group.fg_of_surjective (D.subtype.subgroupMap_surjective _)
  rw [Subgroup.subgroupOf_map_subtype, ← Subgroup.map_comap_eq] at this
  have : Group.FG (D.comap φ) := Group.fg_of_surjective
    (f := ((D.comap φ).equivMapOfInjective φ hφ.injective).symm.toMonoidHom) (MulEquiv.surjective _)
  obtain ⟨T, hT, hfin⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 this)
  exact ⟨T, hfin, hT ▸ hS.preimage hφ.isOpenMap⟩

theorem mem_of_dense_closure {M : Type*} [AddGroup M] [TopologicalSpace M] {T : Set G}
    (hT : Dense (Subgroup.closure T : Set G)) {f : G → M} (hc : Continuous f)
    (ha : ∀ x y, f (x * y) = f x + f y) (W : AddSubgroup M) (hW : IsClosed (W : Set M))
    (h : ∀ x ∈ T, f x ∈ W) (x : G) : f x ∈ W := by
  let φ : G →* Multiplicative M := .mk' (fun x => .ofAdd (f x)) ha
  have : Subgroup.closure T ≤ W.toSubgroup.comap φ := (Subgroup.closure_le _).2 h
  exact closure_minimal (t := f ⁻¹' W) this (hW.preimage hc) (hT x)

end groups

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {ℓ N : ℕ} [Fact ℓ.Prime]

theorem mem_geom (x : Y.proj.ker) : x.1.1 ∈ Y.geom := ⟨x.1.2, (Y.mem_ker_proj _).1 x.2⟩

theorem exists_finite_dense (hX : X.IsHyperbolic) (Y : X.Level) :
    ∃ T : Set Y.proj.ker, T.Finite ∧ Dense (Subgroup.closure T : Set Y.proj.ker) := by
  obtain ⟨S, hS⟩ := hX.exists_finset_generating
  let φ : Y.proj.ker →* X.Δ := .mk' (fun x => ⟨x.1.1, (mem_geom x).2⟩) fun _ _ => rfl
  have hφ : Set.range φ = Subtype.val ⁻¹' (Y.R : Set X.E) := Set.ext fun x =>
    ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h => ⟨⟨⟨x, h⟩, (Y.mem_ker_proj _).2 x.2⟩, rfl⟩⟩
  refine exists_finite_dense_of_isOpenEmbedding φ
    ⟨?_, hφ ▸ Y.R.isOpen.preimage continuous_subtype_val⟩ S
    (dense_iff_closure_eq.2 (congrArg SetLike.coe hS))
  have : IsEmbedding fun x : Y.proj.ker => x.1.1 := IsEmbedding.subtypeVal.comp .subtypeVal
  exact IsEmbedding.subtypeVal.of_comp_iff.1 this

theorem finiteDimensional_H1 (hX : X.IsHyperbolic) (Y : X.Level) (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteDimensional ℚ_[ℓ] (Y.H1 ℓ) := by
  obtain ⟨T, hfin, hT⟩ := exists_finite_dense hX Y
  have := hfin.to_subtype
  refine .of_injective (LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] (Subtype.val : T → _) ∘ₗ (Y.H1 ℓ).subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_)
  exact mem_of_dense_closure hT f.2.1 f.2.2.1 ⊥ isClosed_singleton
    (fun x hx => congrFun hf ⟨x, hx⟩) x

theorem continuous_conjNormal (Y : X.Level) :
    Continuous fun p : Y.R × Y.proj.ker => MulAut.conjNormal p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  change Continuous fun p : Y.R × Y.proj.ker => p.1.1 * p.2.1.1 * p.1.1⁻¹
  fun_prop

variable (hX : X.IsHyperbolic) (b : Module.Basis (Fin N) ℚ_[ℓ] (Y.H1 ℓ))

def pullback (r : Y.R) (f : Y.H1 ℓ) : Y.H1 ℓ :=
  ⟨fun x => f.1 (MulAut.conjNormal r x),
    f.2.1.comp ((continuous_conjNormal Y).comp (.prodMk_right r)),
    fun x y => by simp only [map_mul, f.2.2.1], fun x hx => f.2.2.2 _ (hX.conj_mem r _ hx)⟩

def conjMatrix (r : Y.R) : Matrix (Fin N) (Fin N) ℚ_[ℓ] :=
  .of fun i => b.equivFun (pullback hX r (b i))

theorem conjMatrix_mulVec (r : Y.R) (x : Y.proj.ker) :
    (conjMatrix hX b r *ᵥ fun i => (b i).1 x) = fun i => (b i).1 (MulAut.conjNormal r x) := by
  ext i
  have := congrArg (fun f : Y.H1 ℓ => f.1 x) (b.sum_equivFun (pullback hX r (b i)))
  simp only [Submodule.coe_sum, Finset.sum_apply] at this
  exact this

theorem continuous_conjMatrix : Continuous (conjMatrix hX b) := by
  have : FiniteDimensional ℚ_[ℓ] (Y.H1 ℓ) := .of_basis b
  refine continuous_pi fun i => b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp ?_
  exact continuous_induced_rng.2 (continuous_pi fun x =>
    (b i).2.1.comp ((continuous_conjNormal Y).comp (.prodMk_left x)))

theorem matrix_ext {A B : Matrix (Fin N) (Fin N) ℚ_[ℓ]}
    (h : ∀ x, (A *ᵥ fun i => (b i).1 x) = B *ᵥ fun i => (b i).1 x) : A = B := by
  refine funext fun i => b.equivFun.symm.injective (Subtype.ext (funext fun x => ?_))
  simpa [mulVec, dotProduct] using congrFun (h x) i

theorem conjMatrix_ker (y : Y.proj.ker) : conjMatrix hX b y = 1 := by
  refine matrix_ext b fun x => ?_
  rw [conjMatrix_mulVec, one_mulVec]
  ext i
  refine add_right_cancel (b := (b i).1 y) ?_
  rw [← (b i).2.2.1, MulAut.conjNormal_val, MulAut.conj_apply, inv_mul_cancel_right,
    (b i).2.2.1, add_comm]

def conjHom : Y.R →* Matrix (Fin N) (Fin N) ℚ_[ℓ] where
  toFun := conjMatrix hX b
  map_one' := conjMatrix_ker hX b 1
  map_mul' r s := matrix_ext b fun x => by
    simp only [← mulVec_mulVec, conjMatrix_mulVec, map_mul, MulAut.mul_apply]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Existence

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open NumberField Matrix Layers.Existence

section existence
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {Y : X.Level} {ℓ : ℕ} [Fact ℓ.Prime]

theorem IsHyperbolic.nonempty_layer (hX : X.IsHyperbolic) (Y : X.Level) (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (Y.Layer ℓ) := by
  have := finiteDimensional_H1 hX Y ℓ
  let b := Module.finBasis ℚ_[ℓ] (Y.H1 ℓ)
  let ρ := Y.proj.liftOfSurjective Y.surjective
    ⟨(conjHom hX b).toHomUnits, fun y hy => Units.ext (conjMatrix_ker hX b ⟨y, hy⟩)⟩
  have hρ (r : Y.R) : (ρ (Y.proj r)).val = conjMatrix hX b r :=
    congrArg Units.val (Y.proj.liftOfRightInverse_comp_apply _ _ _ r)
  have hc : Continuous fun σ => (ρ σ).val :=
    (Y.isOpenMap_proj.isQuotientMap Y.continuous_proj Y.surjective).continuous_iff.2
      ((continuous_conjMatrix hX b).congr fun r => (hρ r).symm)
  have hc' : Continuous ρ := Units.continuous_iff.2
    ⟨hc, (hc.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv ρ σ)⟩
  exact ⟨_, b, ⟨ρ, hc'⟩, fun r x => by rw [← conjMatrix_mulVec hX, ← hρ]; rfl⟩

omit [NumberField K] in
theorem Level.Layer.exists_linearMap (V : Y.Layer ℓ) (hX : X.IsHyperbolic) {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℚ_[ℓ] M] (f : X.E → M) (hc : ContinuousOn f Y.geom)
    (ha : ∀ x ∈ Y.geom, ∀ y ∈ Y.geom, f (x * y) = f x + f y)
    (h0 : ∀ x ∈ Y.geom, x ∈ X.cuspidal → f x = 0) :
    ∃ g : (Fin V.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] M, ∀ x ∈ Y.geom, f x = g (V.cls x) := by
  obtain ⟨T, hfin, hT⟩ := exists_finite_dense hX Y
  let W := Submodule.span ℚ_[ℓ] ((fun x : Y.proj.ker => f x.1.1) '' T)
  have : FiniteDimensional ℚ_[ℓ] W := .span_of_finite _ (hfin.image _)
  have hW (x) (hx : x ∈ Y.geom) : f x ∈ W :=
    mem_of_dense_closure (f := fun x : Y.proj.ker => f x.1.1) hT
      (hc.comp_continuous (by fun_prop) mem_geom) (fun x y => ha _ (mem_geom x) _ (mem_geom y))
      W.toAddSubgroup W.closed_of_finiteDimensional
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) ⟨⟨x, hx.1⟩, (Y.mem_ker_proj _).2 hx.2⟩
  let e := (Module.finBasis ℚ_[ℓ] W).equivFun
  obtain ⟨p, hp⟩ := e.toLinearMap.exists_extend
  have hpc : ContinuousOn p W :=
    continuousOn_iff_continuous_domRestrict.2 (p ∘ₗ W.subtype).continuous_of_finiteDimensional
  choose c h using fun j => V.exists_dotProduct_cls (fun x => p (f x) j)
    (continuousOn_pi.1 (hpc.comp hc hW) j) (fun x hx y hy => by simp [ha x hx y hy])
    (fun x hx h => by simp [h0 x hx h])
  refine ⟨W.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (Matrix.of c).mulVecLin, fun x hx => ?_⟩
  have : e ⟨f x, hW x hx⟩ = Matrix.of c *ᵥ V.cls x :=
    (LinearMap.congr_fun hp ⟨f x, hW x hx⟩).symm.trans (funext fun j => h j x hx)
  exact congrArg Subtype.val (e.eq_symm_apply.2 this)

omit [NumberField K] in
theorem Level.Layer.exists_equiv_dual (V : Y.Layer ℓ) (hX : X.IsHyperbolic)
    (O : Subgroup X.Δ) (hO : ∀ x : X.Δ, x ∈ O ↔ (x : X.E) ∈ Y.R) (H : Submodule ℂ_[ℓ] (O → ℂ_[ℓ]))
    (hH : ∀ l, l ∈ H ↔ Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧
      ∀ x : O, x.1 ∈ ⋃₀ X.inertiaSets → l x = 0) :
    ∃ e : (Fin V.N → ℂ_[ℓ]) ≃ₗ[ℂ_[ℓ]] H,
      ∀ c (x : O), (e c).1 x = c ⬝ᵥ algebraMap ℚ_[ℓ] ℂ_[ℓ] ∘ V.cls x.1.1 := by
  classical
  have hg (x : O) : x.1.1 ∈ Y.geom := ⟨(hO _).1 x.2, x.1.2⟩
  let ι (x : Y.geom) : O := ⟨⟨x, x.2.2⟩, (hO _).2 x.2.1⟩
  let A : Matrix (Fin V.N) O ℂ_[ℓ] := .of fun i x => algebraMap ℚ_[ℓ] ℂ_[ℓ] (V.cls x.1.1 i)
  let φ := (Pi.basisFun ℚ_[ℓ] (Fin V.N)).constr (M' := ℂ_[ℓ]) ℚ_[ℓ]
  have hA (c) : A.vecMulLinear c = fun x => φ c (V.cls x.1.1) := by
    ext x
    simp [A, φ, vecMul, dotProduct, Algebra.smul_def, mul_comm]
  have hmem (c) : A.vecMulLinear c ∈ H := by
    rw [hH, hA]
    refine ⟨(φ c).continuous_of_finiteDimensional.comp
      (V.continuousOn_cls.comp_continuous (by fun_prop) hg),
      fun x y => (congrArg (φ c) (V.cls_mul (hg x) (hg y))).trans (map_add _ _ _), fun x hx => ?_⟩
    refine (congrArg (φ c) ?_).trans (map_zero _)
    obtain h | h := (mem_sUnion_inertiaSets _).1 hx
    · simpa [h] using V.cls_mul Y.geom.one_mem Y.geom.one_mem
    · exact V.cls_of_cuspidal h
  refine ⟨.ofBijective (A.vecMulLinear.codRestrict H hmem) ⟨fun c d h => ?_, fun l => ?_⟩,
    fun _ _ => rfl⟩
  · refine φ.injective (LinearMap.ext_on V.span_cls ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact congrFun ((hA c).symm.trans ((congrArg Subtype.val h).trans (hA d))) (ι ⟨x, hx⟩)
  · obtain ⟨hc, ha, h0⟩ := (hH l).1 l.2
    let f (x : X.E) := if h : x ∈ Y.geom then l.1 (ι ⟨x, h⟩) else 0
    have hf {x} (h : x ∈ Y.geom) : f x = l.1 (ι ⟨x, h⟩) := by simp only [f, h, dite_true]
    have hι : Continuous ι := (continuous_subtype_val.subtype_mk _).subtype_mk _
    obtain ⟨g, h⟩ := V.exists_linearMap hX f
      (continuousOn_iff_continuous_domRestrict.2 ((hc.comp hι).congr fun x => (hf x.2).symm))
      (fun x hx y hy => by rw [hf hx, hf hy, hf (mul_mem hx hy), ← ha]; rfl)
      fun x hx h => (hf hx).trans (h0 _ ((mem_sUnion_inertiaSets _).2 (.inr h)))
    obtain ⟨c, rfl⟩ := φ.surjective g
    exact ⟨c, Subtype.ext ((hA c).trans (funext fun x => (h _ (hg x)).symm.trans (hf (hg x))))⟩

omit [NumberField K] in
theorem Level.Layer.exists_equiv_cohomology (V : Y.Layer ℓ) (hX : X.IsHyperbolic)
    (O : Subgroup X.Δ) (hO : ∀ x : X.Δ, x ∈ O ↔ (x : X.E) ∈ Y.R) (H : Submodule ℂ_[ℓ] (O → ℂ_[ℓ]))
    (hH : (H : Set (O → ℂ_[ℓ])) = {l | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧
      ∀ x ∈ {x : O | x.1 ∈ ⋃₀ X.inertiaSets}, l x = 0}) :
    ∃ e : (Fin V.N → ℂ_[ℓ]) ≃ₗ[ℂ_[ℓ]] H,
      (∀ c (x : O), (e c).1 x = ∑ i, c i * algebraMap ℚ_[ℓ] ℂ_[ℓ] (V.cls x.1.1 i)) ∧
      ∀ (r : Y.R) (η : Module.End ℂ_[ℓ] H),
        (∀ (l : H) (x y : O), y.1.1 = r * x.1.1 * (r : X.E)⁻¹ → (η l).1 y = l.1 x) →
        (∀ c, η (e c) = e (c ᵥ* matrixOver V.ρ ℂ_[ℓ] (Y.proj r)⁻¹)) ∧
        LinearMap.trace _ _ η = (matrixOver V.ρ ℂ_[ℓ] (Y.proj r)⁻¹).trace := by
  obtain ⟨e, he⟩ := V.exists_equiv_dual hX O hO H (Set.ext_iff.1 hH)
  refine ⟨e, he, fun r η hη => ?_⟩
  have h (c) : η (e c) = e (c ᵥ* matrixOver V.ρ ℂ_[ℓ] (Y.proj r)⁻¹) := by
    refine Subtype.ext (funext fun y => ?_)
    let x : O := ⟨MulAut.conjNormal (r⁻¹).1 y.1,
      (hO _).2 (mul_mem (mul_mem (r⁻¹).2 ((hO _).1 y.2)) (inv_mem (r⁻¹).2))⟩
    have hx : V.cls x.1.1 = _ := V.cls_conj r⁻¹ y.1.1
    have hy : y.1.1 = r.1 * (r.1⁻¹ * y.1.1 * r.1⁻¹⁻¹) * r.1⁻¹ := by group
    rw [hη _ x y hy, he, he, ← dotProduct_mulVec, hx, map_inv Y.proj]
    exact congrArg _ (funext fun i => RingHom.map_mulVec _ _ _ i)
  have : e.symm.conj η = toLin' (matrixOver V.ρ ℂ_[ℓ] (Y.proj r)⁻¹)ᵀ :=
    LinearMap.ext fun c => by simp [h, mulVec_transpose]
  exact ⟨h, by rw [← LinearMap.trace_conj' η e.symm, this, trace_toLin'_eq, trace_transpose]⟩

end existence

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension

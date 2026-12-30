import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Layers

open Matrix Topology AnabelianReciprocityLaw.Layers.Existence AnabelianReciprocityLaw.Layers.Classes

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {X : AnabelianReciprocityLaw.Extension K}

theorem notMem_cuspidal (hX : X.cuspGroups = ∅) (x : X.E) : x ∉ X.cuspidal := by
  simp [AnabelianReciprocityLaw.Extension.cuspidal, hX]

theorem homologyTrace_congr {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {N : Subgroup E} [N.Normal] {x y : E} (h : (x : E ⧸ N) = y) :
    homologyTrace p N x = homologyTrace p N y := by
  rw [← homologyTrace_mul_of_mem (QuotientGroup.eq_iff_div_mem.1 h) y, div_mul_cancel]

variable [IsTopologicallyFG X.Δ]

theorem exists_generators (Y : X.Level) :
    ∃ T : Set Y.proj.ker, T.Finite ∧ Dense (Subgroup.closure T : Set Y.proj.ker) := by
  obtain ⟨S, hfin, hS⟩ := IsTopologicallyFG.exists_finite (H := X.Δ)
  let φ : Y.proj.ker →* X.Δ := .mk' (fun x => ⟨x.1.1, (mem_geom x).2⟩) fun _ _ => rfl
  have hφ : Set.range φ = Subtype.val ⁻¹' (Y.R : Set X.E) := Set.ext fun x =>
    ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h => ⟨⟨⟨x, h⟩, (Y.mem_ker_proj _).2 x.2⟩, rfl⟩⟩
  refine exists_finite_dense_of_isOpenEmbedding φ
    ⟨?_, hφ ▸ Y.R.isOpen.preimage continuous_subtype_val⟩ hfin.toFinset ?_
  · have : IsEmbedding fun x : Y.proj.ker => x.1.1 := IsEmbedding.subtypeVal.comp .subtypeVal
    exact IsEmbedding.subtypeVal.of_comp_iff.1 this
  · rw [hfin.coe_toFinset]
    exact dense_iff_closure_eq.2 (congrArg SetLike.coe (topologicallyGenerates_iff.1 hS))

theorem nonempty_layer [NumberField K] (hX : X.cuspGroups = ∅) (Y : X.Level) :
    Nonempty (Y.Layer p) := by
  have : FiniteDimensional ℚ_[p] (Y.H1 p) := by
    obtain ⟨T, hfin, hT⟩ := exists_generators Y
    have := hfin.to_subtype
    refine .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (Subtype.val : T → _) ∘ₗ (Y.H1 p).subtype) ?_
    refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_)
    exact mem_of_dense_closure hT f.2.1 f.2.2.1 ⊥ isClosed_singleton
      (fun x hx => congrFun hf ⟨x, hx⟩) x
  let b := Module.finBasis ℚ_[p] (Y.H1 p)
  obtain ⟨M, hc, hM⟩ : ∃ M : Y.R → Matrix _ _ ℚ_[p], Continuous M ∧ ∀ r x,
      (M r *ᵥ fun i => (b i).1 x) = fun i => (b i).1 (MulAut.conjNormal r x) := by
    let π (r : Y.R) (f : Y.H1 p) : Y.H1 p := ⟨fun x => f.1 (MulAut.conjNormal r x),
      f.2.1.comp ((continuous_conjNormal Y).comp (.prodMk_right r)),
      fun x y => by simp only [map_mul, f.2.2.1], fun x hx => (notMem_cuspidal hX _ hx).elim⟩
    refine ⟨fun r => .of fun i => b.equivFun (π r (b i)), ?_, fun r x => funext fun i => ?_⟩
    · refine continuous_pi fun i => b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp ?_
      exact continuous_induced_rng.2 (continuous_pi fun x =>
        (b i).2.1.comp ((continuous_conjNormal Y).comp (.prodMk_left x)))
    · have := congrArg (fun f : Y.H1 p => f.1 x) (b.sum_equivFun (π r (b i)))
      simp only [Submodule.coe_sum, Finset.sum_apply] at this
      exact this
  have hker (y : Y.proj.ker) : M y = 1 := matrix_ext b fun x => by
    rw [hM, one_mulVec]
    ext i
    refine add_right_cancel (b := (b i).1 y) ?_
    rw [← (b i).2.2.1, MulAut.conjNormal_val, MulAut.conj_apply, inv_mul_cancel_right,
      (b i).2.2.1, add_comm]
  let F : Y.R →* Matrix _ _ ℚ_[p] := ⟨⟨M, hker 1⟩, fun r s => matrix_ext b fun x => by
    simp only [← mulVec_mulVec, hM, map_mul, MulAut.mul_apply]⟩
  let ρ := Y.proj.liftOfSurjective Y.surjective ⟨F.toHomUnits, fun y hy => Units.ext (hker ⟨y, hy⟩)⟩
  have hρ (r : Y.R) : (ρ (Y.proj r)).val = M r :=
    congrArg Units.val (Y.proj.liftOfRightInverse_comp_apply _ _ _ r)
  have hc : Continuous fun σ => (ρ σ).val :=
    (Y.isOpenMap_proj.isQuotientMap Y.continuous_proj Y.surjective).continuous_iff.2
      (hc.congr fun r => (hρ r).symm)
  have hc' : Continuous ρ := Units.continuous_iff.2
    ⟨hc, (hc.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv ρ σ)⟩
  exact ⟨_, b, ⟨ρ, hc'⟩, fun r x => by rw [← hM, ← hρ]; rfl⟩

theorem exists_linearMap (hX : X.cuspGroups = ∅) {Y : X.Level} (V : Y.Layer p)
    (f : firstCohomology p Y.geom) :
    ∃ l : (Fin V.N → ℚ_[p]) →ₗ[ℚ_[p]] PadicAlgCl p, ∀ x, f.1 x = l (V.cls x) := by
  obtain ⟨T, hfin, hT⟩ := exists_generators Y
  let F (x : Y.proj.ker) := f.1 ⟨x.1.1, mem_geom x⟩
  have hc : Continuous F := f.2.1.comp (by fun_prop)
  have ha (x y) : F (x * y) = F x + F y := f.2.2 ⟨_, mem_geom x⟩ ⟨_, mem_geom y⟩
  let W := Submodule.span ℚ_[p] (F '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (hfin.image _)
  have hW (x) : F x ∈ W := mem_of_dense_closure hT hc ha W.toAddSubgroup
    W.closed_of_finiteDimensional (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x
  let e := (Module.finBasis ℚ_[p] W).equivFun
  let c (j) : Y.H1 p := ⟨fun x => e ⟨F x, hW x⟩ j,
    (continuous_apply j).comp (e.toLinearMap.continuous_of_finiteDimensional.comp (hc.subtype_mk _)),
    fun x y => by simp only [ha]; exact congrFun (e.map_add ⟨_, hW x⟩ ⟨_, hW y⟩) j,
    fun x hx => (notMem_cuspidal hX _ hx).elim⟩
  let C : Matrix _ _ ℚ_[p] := .of fun j => V.basis.repr (c j)
  refine ⟨W.subtype ∘ₗ e.symm.toLinearMap ∘ₗ C.mulVecLin, fun x => ?_⟩
  let y : Y.proj.ker := ⟨⟨x, x.2.1⟩, (Y.mem_ker_proj _).2 x.2.2⟩
  have : e ⟨F y, hW y⟩ = C *ᵥ V.cls x := funext fun j => apply_eq_dotProduct_cls V (c j) y
  exact congrArg Subtype.val (e.eq_symm_apply.2 this)

theorem homologyTrace_eq_trace (hX : X.cuspGroups = ∅) {Y : X.Level} (V : Y.Layer p)
    {N : Subgroup X.E} [hN : N.Normal] (hY : Y.geom = N) (r : Y.R) :
    homologyTrace p N r = (AnabelianReciprocityLaw.matrixOver V.ρ (PadicAlgCl p) (Y.proj r)).trace := by
  subst hY
  let u (i : Fin V.N) : firstCohomology p Y.geom := ⟨fun x => algebraMap _ _ (V.cls x i),
    (continuous_algebraMap _ _).comp ((continuous_apply i).comp
      (V.continuousOn_cls.comp_continuous continuous_subtype_val Subtype.prop)),
    fun x y => by simp [V.cls_mul x.2 y.2]⟩
  have hu (c : Fin V.N → PadicAlgCl p) (x : Y.geom) :
      (∑ i, c i • u i).1 x = Fintype.linearCombination ℚ_[p] c (V.cls x) := by
    simp [u, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]
  have hi : LinearIndependent (PadicAlgCl p) u := Fintype.linearIndependent_iff.2 fun c h i => by
    have : Fintype.linearCombination ℚ_[p] c = 0 :=
      linearMap_ext_cls V fun x hx => by rw [← hu c ⟨x, hx⟩, h]; rfl
    simpa using LinearMap.congr_fun this (Pi.single i 1)
  have hs : ⊤ ≤ Submodule.span (PadicAlgCl p) (Set.range u) := fun f _ => by
    obtain ⟨l, hl⟩ := exists_linearMap hX V f
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => l (Pi.single i 1), ?_⟩
    ext x
    rw [hu, hl]
    congr 1
    ext
    simp
  let b := Module.Basis.mk hi hs
  have hb (i) : firstCohomologyMap p Y.geom r (b i) =
      ∑ j, AnabelianReciprocityLaw.matrixOver V.ρ (PadicAlgCl p) (Y.proj r) i j • b j := by
    ext x
    simp only [b, Module.Basis.mk_apply, hu]
    change algebraMap _ _ (V.cls (r * x * (r : X.E)⁻¹) i) = _
    simp [V.cls_conj, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm, mulVec,
      dotProduct, AnabelianReciprocityLaw.matrixOver]
  simp only [homologyTrace, hN, dite_true, LinearMap.trace_eq_matrix_trace _ b, trace, diag,
    LinearMap.toMatrix_apply, hb, b.repr_sum_self]

end MainClauses.AnabelianReciprocity.Tower.Forms.Layers

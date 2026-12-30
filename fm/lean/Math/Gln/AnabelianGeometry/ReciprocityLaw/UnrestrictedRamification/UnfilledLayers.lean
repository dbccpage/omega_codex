import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open Matrix Topology Layers.Existence

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {p : ℕ} [Fact p.Prime]

variable (X) in
def IsFinitelyGenerated : Prop :=
  ∃ S : Finset X.Δ, Dense (Subgroup.closure (S : Set X.Δ) : Set X.Δ)

theorem HasType.isFinitelyGenerated {g n : ℕ} (h : X.HasType g n) : X.IsFinitelyGenerated := by
  obtain ⟨a, b, c, h, -⟩ := h
  refine ⟨(Set.range a ∪ Set.range b ∪ Set.range c).toFinite.toFinset, dense_iff_closure_eq.2
    (congrArg SetLike.coe (Layers.Cusps.topologicalClosure_eq_top h ?_ ?_ ?_))⟩ <;>
    exact fun i => Subgroup.subset_closure (by simp)

namespace IsFinitelyGenerated
variable (hX : X.IsFinitelyGenerated)
include hX

theorem exists_finite_dense (Y : X.Level) :
    ∃ T : Set Y.proj.ker, T.Finite ∧ Dense (Subgroup.closure T : Set Y.proj.ker) := by
  obtain ⟨S, hS⟩ := hX
  let φ : Y.proj.ker →* X.Δ := .mk' (fun x => ⟨x.1.1, (mem_geom x).2⟩) fun _ _ => rfl
  have hφ : Set.range φ = Subtype.val ⁻¹' (Y.R : Set X.E) := Set.ext fun x =>
    ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h => ⟨⟨⟨x, h⟩, (Y.mem_ker_proj _).2 x.2⟩, rfl⟩⟩
  have : IsEmbedding fun x : Y.proj.ker => x.1.1 := IsEmbedding.subtypeVal.comp .subtypeVal
  exact exists_finite_dense_of_isOpenEmbedding φ ⟨IsEmbedding.subtypeVal.of_comp_iff.1 this,
    hφ ▸ Y.R.isOpen.preimage continuous_subtype_val⟩ S hS

theorem finiteDimensional_H1 (Y : X.Level) (p : ℕ) [Fact p.Prime] :
    FiniteDimensional ℚ_[p] (Y.H1 p) := by
  obtain ⟨T, hfin, hT⟩ := hX.exists_finite_dense Y
  have := hfin.to_subtype
  refine .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (Subtype.val : T → _) ∘ₗ (Y.H1 p).subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_)
  exact mem_of_dense_closure hT f.2.1 f.2.2.1 ⊥ isClosed_singleton
    (fun x hx => congrFun hf ⟨x, hx⟩) x

theorem nonempty_layer (hE : ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal) (Y : X.Level)
    (p : ℕ) [Fact p.Prime] : Nonempty (Y.Layer p) := by
  have := hX.finiteDimensional_H1 Y p
  let b := Module.finBasis ℚ_[p] (Y.H1 p)
  obtain ⟨M, hc, hM⟩ : ∃ M : Y.R → Matrix _ _ ℚ_[p], Continuous M ∧
      ∀ r x, (M r *ᵥ fun i => (b i).1 x) = fun i => (b i).1 (MulAut.conjNormal r x) := by
    let pull (r : Y.R) (f : Y.H1 p) : Y.H1 p := ⟨fun x => f.1 (MulAut.conjNormal r x),
      f.2.1.comp ((continuous_conjNormal Y).comp (.prodMk_right r)),
      fun x y => by simp only [map_mul, f.2.2.1], fun x hx => f.2.2.2 _ (hE r _ hx)⟩
    refine ⟨fun r => .of fun i => b.equivFun (pull r (b i)), ?_, fun r x => funext fun i => ?_⟩
    · refine continuous_pi fun i => b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp ?_
      exact continuous_induced_rng.2 (continuous_pi fun x =>
        (b i).2.1.comp ((continuous_conjNormal Y).comp (.prodMk_left x)))
    · have := congrArg (fun f : Y.H1 p => f.1 x) (b.sum_equivFun (pull r (b i)))
      simp only [Submodule.coe_sum, Finset.sum_apply] at this
      exact this
  have hker (y : Y.proj.ker) : M y = 1 := matrix_ext b fun x => by
    rw [hM, one_mulVec]
    refine funext fun i => add_right_cancel (b := (b i).1 y) ?_
    rw [← (b i).2.2.1, MulAut.conjNormal_val, MulAut.conj_apply, inv_mul_cancel_right,
      (b i).2.2.1, add_comm]
  have hmul (r s) : M (r * s) = M r * M s := matrix_ext b fun x => by
    simp only [← mulVec_mulVec, hM, map_mul, MulAut.mul_apply]
  let ρ := Y.proj.liftOfSurjective Y.surjective
    ⟨MonoidHom.toHomUnits ⟨⟨M, hker 1⟩, hmul⟩, fun y hy => Units.ext (hker ⟨y, hy⟩)⟩
  have hρ (r : Y.R) : (ρ (Y.proj r)).val = M r :=
    congrArg Units.val (Y.proj.liftOfRightInverse_comp_apply _ _ _ r)
  have hc : Continuous fun σ => (ρ σ).val :=
    (Y.isOpenMap_proj.isQuotientMap Y.continuous_proj Y.surjective).continuous_iff.2
      (hc.congr fun r => (hρ r).symm)
  have hc : Continuous ρ := Units.continuous_iff.2
    ⟨hc, (hc.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv ρ σ)⟩
  exact ⟨_, b, ⟨ρ, hc⟩, fun r x => by rw [← hM, ← hρ]; rfl⟩

theorem exists_linearMap (V : Y.Layer p) {M : Type} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    (f : Y.proj.ker → M) (hc : Continuous f) (ha : ∀ x y, f (x * y) = f x + f y)
    (h0 : ∀ x : Y.proj.ker, x.1.1 ∈ X.cuspidal → f x = 0) :
    ∃ g : (Fin V.N → ℚ_[p]) →ₗ[ℚ_[p]] M, ∀ x, f x = g (V.cls x.1.1) := by
  obtain ⟨T, hfin, hT⟩ := hX.exists_finite_dense Y
  let W := Submodule.span ℚ_[p] (f '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (hfin.image _)
  let F (x) : W := ⟨f x, mem_of_dense_closure hT hc ha W.toAddSubgroup W.closed_of_finiteDimensional
    (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x⟩
  let b := Module.finBasis ℚ_[p] W
  let c (j) : Y.H1 p := ⟨fun x => b.coord j (F x),
    (b.coord j).continuous_of_finiteDimensional.comp (hc.subtype_mk _),
    fun x y => (congrArg (b.coord j) (Subtype.ext (ha x y))).trans (map_add _ (F x) (F y)),
    fun x hx => (congrArg (b.coord j) (Subtype.ext (h0 x hx))).trans (map_zero _)⟩
  let A := Matrix.of fun j i => V.basis.repr (c j) i
  refine ⟨W.subtype ∘ₗ b.equivFun.symm.toLinearMap ∘ₗ A.mulVecLin, fun x => ?_⟩
  have : b.equivFun (F x) = A *ᵥ V.cls x.1.1 :=
    funext fun j => Layers.Classes.apply_eq_dotProduct_cls V (c j) x
  exact congrArg Subtype.val (b.equivFun.eq_symm_apply.2 this)

end IsFinitelyGenerated
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension

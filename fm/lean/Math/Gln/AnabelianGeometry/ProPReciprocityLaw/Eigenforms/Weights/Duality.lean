import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.DualityStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Layers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Matrix AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Existence AnabelianReciprocityLaw.Layers.Classes

section level
variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K} (hΔ : IsProSurfaceGroup p g X.Δ)
  (hX : X.cuspGroups = ∅) {Y : X.Level} (V : Y.Layer p) {O : OpenSubgroup X.Δ}
  (hO : ∀ x : X.Δ, (x : X.E) ∈ Y.R ↔ x ∈ O)
include hΔ hX hO

theorem exists_linearMap_factor_through_layer {f : O → ℂ_[p]} (hc : Continuous f) (ha : ∀ x y, f (x * y) = f x + f y) :
    ∃ l : (Fin V.N → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p], ∀ x, f x = l (V.cls x.1.1) := by
  obtain ⟨T, hfin, hT⟩ := Summands.exists_level_generators Y hΔ
  let ι (x : Y.proj.ker) : O := ⟨⟨x.1.1, (mem_geom x).2⟩, (hO _).1 x.1.2⟩
  let F (x : Y.proj.ker) := f (ι x)
  have hc : Continuous F := hc.comp ((continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _)
  have ha (x y) : F (x * y) = F x + F y := ha (ι x) (ι y)
  let W := Submodule.span ℚ_[p] (F '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (hfin.image _)
  have hW (x) : F x ∈ W := mem_of_dense_closure hT hc ha W.toAddSubgroup
    W.closed_of_finiteDimensional (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x
  let e := (Module.finBasis ℚ_[p] W).equivFun
  let c (j) : Y.H1 p := ⟨fun x => e ⟨F x, hW x⟩ j,
    (continuous_apply j).comp (e.toLinearMap.continuous_of_finiteDimensional.comp (hc.subtype_mk _)),
    fun x y => by simp only [ha]; exact congrFun (e.map_add ⟨_, hW x⟩ ⟨_, hW y⟩) j,
    fun x hx => by simp [Extension.cuspidal, hX] at hx⟩
  let C : Matrix _ _ ℚ_[p] := .of fun j => V.basis.repr (c j)
  refine ⟨W.subtype ∘ₗ e.symm.toLinearMap ∘ₗ C.mulVecLin, fun x => ?_⟩
  let y : Y.proj.ker := ⟨⟨x.1.1, (hO _).2 x.2⟩, (Y.mem_ker_proj _).2 x.1.2⟩
  have : e ⟨F y, hW y⟩ = C *ᵥ V.cls x.1.1 := funext fun j => apply_eq_dotProduct_cls V (c j) y
  exact congrArg Subtype.val (e.eq_symm_apply.2 this)

variable {H : Submodule ℂ_[p] (O → ℂ_[p])} (hH : ∀ l, l ∈ H ↔ Continuous l ∧ ∀ x y, l (x * y) = l x + l y)
include hH

theorem exists_equiv_dual : ∃ e : (Fin V.N → ℂ_[p]) ≃ₗ[ℂ_[p]] H,
    ∀ c (x : O), (e c).1 x = c ⬝ᵥ algebraMap ℚ_[p] ℂ_[p] ∘ V.cls x.1.1 := by
  have hg (x : O) : x.1.1 ∈ Y.geom := ⟨(hO _).2 x.2, x.1.2⟩
  let A : Matrix (Fin V.N) O ℂ_[p] := .of fun i x => algebraMap ℚ_[p] ℂ_[p] (V.cls x.1.1 i)
  let φ := (Pi.basisFun ℚ_[p] (Fin V.N)).constr (M' := ℂ_[p]) ℚ_[p]
  have hA (c) : A.vecMulLinear c = fun x => φ c (V.cls x.1.1) := by
    ext x
    simp [A, φ, vecMul, dotProduct, Algebra.smul_def, mul_comm]
  have hmem (c) : A.vecMulLinear c ∈ H := by
    rw [hH, hA]
    exact ⟨(φ c).continuous_of_finiteDimensional.comp (V.continuousOn_cls.comp_continuous (by fun_prop) hg),
      fun x y => (congrArg (φ c) (V.cls_mul (hg x) (hg y))).trans (map_add _ _ _)⟩
  refine ⟨.ofBijective (A.vecMulLinear.codRestrict H hmem) ⟨fun c d h => ?_, fun l => ?_⟩, fun _ _ => rfl⟩
  · exact φ.injective (linearMap_ext_cls V fun x hx =>
      congrFun ((hA c).symm.trans ((congrArg Subtype.val h).trans (hA d))) ⟨⟨x, hx.2⟩, (hO _).1 hx.1⟩)
  · obtain ⟨f, h⟩ := exists_linearMap_factor_through_layer hΔ hX V hO ((hH l).1 l.2).1 ((hH l).1 l.2).2
    obtain ⟨c, rfl⟩ := φ.surjective f
    exact ⟨c, Subtype.ext ((hA c).trans (funext h).symm)⟩

theorem trace_cohomology (r : Y.R) {η : Module.End ℂ_[p] H}
    (hη : ∀ (l : H) (x y : O), y.1.1 = r * x.1.1 * (r : X.E)⁻¹ → (η l).1 y = l.1 x) :
    LinearMap.trace _ _ η = (matrixOver V.ρ ℂ_[p] (Y.proj r)⁻¹).trace := by
  obtain ⟨e, he⟩ := exists_equiv_dual hΔ hX V hO hH
  have h (c) : η (e c) = e (c ᵥ* matrixOver V.ρ ℂ_[p] (Y.proj r)⁻¹) := by
    refine Subtype.ext (funext fun y => ?_)
    let x : O := ⟨MulAut.conjNormal (r⁻¹).1 y.1,
      (hO _).1 (mul_mem (mul_mem (r⁻¹).2 ((hO _).2 y.2)) (inv_mem (r⁻¹).2))⟩
    have hx : V.cls x.1.1 = _ := V.cls_conj r⁻¹ y.1.1
    have hy : y.1.1 = r.1 * (r.1⁻¹ * y.1.1 * r.1⁻¹⁻¹) * r.1⁻¹ := by group
    rw [hη _ x y hy, he, he, ← dotProduct_mulVec, hx, map_inv Y.proj]
    exact congrArg _ (funext fun i => RingHom.map_mulVec _ _ _ i)
  have : e.symm.conj η = toLin' (matrixOver V.ρ ℂ_[p] (Y.proj r)⁻¹)ᵀ :=
    LinearMap.ext fun c => by simp [h, mulVec_transpose]
  rw [← LinearMap.trace_conj' η e.symm, this, trace_toLin'_eq, trace_transpose]

end level

theorem layersAreDual (p : ℕ) [Fact p.Prime] : LayersAreDual p := fun _ _ _ _ Y _ hΔ hX hO =>
  (Summands.nonempty_layer Y hΔ hX).elim fun V => ⟨V, fun _ r _ hH => trace_cohomology hΔ hX V hO hH r⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights

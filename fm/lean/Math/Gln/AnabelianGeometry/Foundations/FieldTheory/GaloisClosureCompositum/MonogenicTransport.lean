import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open IntermediateField

theorem adjoin_simple_map_algEquiv₂ {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) :
    (adjoin k3 {y}).map (σ : L →ₐ[k3] L') = adjoin k3 {σ y} := by
  rw [adjoin_map, Set.image_singleton]; rfl

def adjoinRestrictEquiv {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) : adjoin k3 {y} ≃+* adjoin k3 {σ y} :=
  ((equivMap (adjoin k3 {y}) (σ : L →ₐ[k3] L')).trans (equivOfEq (adjoin_simple_map_algEquiv₂ σ y))).toRingEquiv

theorem adjoinRestrictEquiv_coe {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) (a : adjoin k3 {y}) :
    ((adjoinRestrictEquiv σ y a : adjoin k3 {σ y}) : L') = σ a := rfl

theorem isGalois_adjoin_simple_algEquiv {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) (h : IsGalois (adjoin k3 {y}) L) :
    IsGalois (adjoin k3 {σ y}) L' := by
  refine IsGalois.of_equiv_equiv (f := adjoinRestrictEquiv σ y) (g := σ.toRingEquiv) ?_
  ext a
  rfl

theorem algEquiv_eval_map_aeval₂ {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (G : Polynomial (Polynomial k3)) (y th : L) :
    σ ((G.map (Polynomial.aeval y).toRingHom).eval th) =
      (G.map (Polynomial.aeval (σ y)).toRingHom).eval (σ th) := by
  have hc : (σ : L →+* L').comp (Polynomial.aeval y).toRingHom = (Polynomial.aeval (σ y)).toRingHom :=
    RingHom.ext fun q => (Polynomial.aeval_algHom_apply (σ : L →ₐ[k3] L') y q).symm
  rw [← hc, ← Polynomial.map_map]
  conv_rhs => rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (σ : L →+* L') th).symm

theorem algEquiv_map_Ey {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) (Fs : Finset k3) :
    σ (LinearFactorProduct₃ y Fs) = LinearFactorProduct₃ (σ y) Fs := by
  simp [LinearFactorProduct₃, map_prod, AlgEquiv.commutes]

theorem MD_algEquiv_map {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) (Fs : Finset k3) (th : L) (h : IsMonogenicModelData k3 y Fs th) :
    IsMonogenicModelData k3 (σ y) Fs (σ th) := by
  obtain ⟨hy, h0, htop, Fb, hm, hdeg, hroot, u, hu, hu1⟩ := h
  refine ⟨fun ha => hy ?_, h0, ?_, Fb, hm, ?_, ?_, σ u, ?_, ?_⟩
  · simpa using ha.algHom (σ.symm : L' →ₐ[k3] L)
  · have := congrArg (fun S => S.map (σ : L →ₐ[k3] L')) htop
    simp only [IntermediateField.adjoin_map, Set.image_pair] at this
    have e : IntermediateField.adjoin k3 {σ y, σ th} = (⊤ : IntermediateField k3 L).map (σ : L →ₐ[k3] L') := this
    rw [e]
    ext x; simp only [IntermediateField.mem_top, iff_true]
    exact ⟨σ.symm x, trivial, by simp⟩
  · rw [hdeg]
    have := Algebra.rank_eq_of_equiv_equiv (adjoinRestrictEquiv σ y) σ.toRingEquiv (by ext; rfl)
    exact congrArg Cardinal.toNat this
  · rw [← algEquiv_eval_map_aeval₂, hroot, map_zero]
  · have : σ u ∈ (Algebra.adjoin k3 {y, (LinearFactorProduct₃ y Fs)⁻¹, th}).map (σ : L →ₐ[k3] L') :=
      Subalgebra.mem_map.mpr ⟨u, hu, rfl⟩
    rw [AlgHom.map_adjoin] at this
    convert this using 2
    simp [Set.image_insert_eq, map_inv₀, algEquiv_map_Ey]
  · rw [← algEquiv_eval_map_aeval₂, ← map_mul, hu1, map_one]

end KummerReductionSourceData
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.FiniteTranscendenceDegree

noncomputable section

open Classical

namespace PadicSections.G.ExtensionToAutomorphism

open PadicSections.B PadicSections.G.ThetaVarieties

theorem ext_of {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {E : Type} [Field E]
    [Algebra k E] (hE : (⊤ : IntermediateField k E).FG) (ι τ : E →ₐ[k] Ω) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ x, σ (ι x) = τ x := by
  have hk : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have htr := PadicSections.G.TranscendenceDegreeRange.trdeg_range hk hE ι
  let e : E ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let L' : IntermediateField K Ω := ι.fieldRange.restrictScalars K
  let g : L' → Ω := fun x => τ (e.symm ⟨x.1, x.2⟩)
  have hg : ∀ y : E, ∀ h : ι y ∈ L', g ⟨ι y, h⟩ = τ y := by
    intro y h
    have : (⟨ι y, h⟩ : ι.fieldRange) = e y := rfl
    simp only [g, this, AlgEquiv.symm_apply_apply]
  have hsurj : ∀ x : L', ∃ y : E, ι y = x.1 := by
    intro x
    obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange).1 x.2
    exact ⟨y, hy⟩
  have hg' : ∀ (x : L') (y : E), ι y = x.1 → g x = τ y := by
    rintro ⟨xv, hxv⟩ y hy
    simp only at hy
    subst hy
    exact hg y hxv
  let φ : L' →ₐ[K] Ω :=
    { toFun := g
      map_one' := by
        rw [hg' 1 1 (by simp), map_one]
      map_mul' := by
        intro x y
        obtain ⟨x', hx⟩ := hsurj x
        obtain ⟨y', hy⟩ := hsurj y
        rw [hg' (x * y) (x' * y') (by simp [map_mul, hx, hy]), hg' x x' hx, hg' y y' hy, map_mul]
      map_zero' := by
        rw [hg' 0 0 (by simp), map_zero]
      map_add' := by
        intro x y
        obtain ⟨x', hx⟩ := hsurj x
        obtain ⟨y', hy⟩ := hsurj y
        rw [hg' (x + y) (x' + y') (by simp [map_add, hx, hy]), hg' x x' hx, hg' y y' hy, map_add]
      commutes' := by
        intro c
        have hc : ι (algebraMap k E (algebraMap K k c)) = algebraMap K Ω c := by
          rw [ι.commutes, ← IsScalarTower.algebraMap_apply]
        show g (algebraMap K L' c) = _
        rw [hg' _ (algebraMap k E (algebraMap K k c)) (by rw [hc]; rfl), τ.commutes,
          ← IsScalarTower.algebraMap_apply] }
  obtain ⟨σ, hσ⟩ := placeDivisorTenthStatement_holds p K k Ω hp hU L' htr φ
  refine ⟨σ, fun x => ?_⟩
  have hx : ι x ∈ L' := (AlgHom.mem_fieldRange).2 ⟨x, rfl⟩
  have := hσ ⟨ι x, hx⟩
  exact this.trans (hg x hx)

end PadicSections.G.ExtensionToAutomorphism

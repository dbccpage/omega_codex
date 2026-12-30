import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.Reduction

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover K

theorem decompositionFixesUnramifiedCover_holds : DecompositionFixesUnramifiedCover := by
  intro k K F' Om _ _ _ _ _ _ _ _ _ hU j rs hrel O V hOV τ hτ
  have hmemK : ∀ y : K, algebraMap K Om y ∈ O ↔ y ∈ V.1 := by
    intro y
    rw [← hOV, ValuationSubring.mem_comap]
  let W : HPlace k F' := ⟨O.comap j.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k K F']
      change j (algebraMap K F' (algebraMap k K c)) ∈ O
      rw [AlgHom.commutes, hmemK]
      exact V.2.1 c,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : algebraMap K F' y ∈ O.comap j.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      change j (algebraMap K F' y) ∈ O at h1
      rw [AlgHom.commutes, hmemK] at h1
      exact h1)⟩
  have h1 : HPlace.push (ConstantPreservingAut₄ (k := k) (F := K) (rs τ)) W = HPlace.push (ConstantPreservingAut₄ (k := k) (F := K) 1) W := by
    apply Subtype.ext
    ext x
    change (ConstantPreservingAut₄ (k := k) (F := K) (rs τ)).σ.symm x ∈ O.comap j.toRingHom ↔
      (ConstantPreservingAut₄ (k := k) (F := K) (1 : F' ≃ₐ[K] F')).σ.symm x ∈ O.comap j.toRingHom
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change j ((rs τ).symm x) ∈ O ↔ j ((1 : F' ≃ₐ[K] F').symm x) ∈ O
    have e : j x = τ (j ((rs τ).symm x)) := by rw [hrel]; simp
    have e1 : (1 : F' ≃ₐ[K] F').symm x = x := rfl
    rw [e1]
    rw [e, ← hτ]
  have h2 : rs τ = 1 := hU.hfree W (rs τ) 1 h1
  intro x
  rw [hrel, h2]
  rfl

end FrobeniusTraceConstantExtension
end G
end PadicSections

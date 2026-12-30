import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite

noncomputable section
open Classical IntermediateField

namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem TC0_holds : TC0 := by
  intro Ω F F' _ _ _ _ _ _ _ q hF hF'
  let : Algebra F F' := q.toRingHom.toAlgebra
  have : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (q.commutes c).symm
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : FiniteDimensional F F' := PadicSections.G.FunctionFieldMapFinite.fin_of hF hF'
  let L := AlgebraicClosure F'
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.trans F F' L
  have : IsAlgClosure F L := ⟨inferInstance, inferInstance⟩
  have : Normal F L := IsAlgClosure.normal F L
  let K := normalClosure F F' L
  have : FiniteDimensional F K := inferInstance
  have : IsGalois F K := inferInstance
  let iK : Algebra Ω K := ((algebraMap F K).comp (algebraMap Ω F)).toAlgebra
  have : IsScalarTower Ω F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q₀ : F →ₐ[Ω] K := IsScalarTower.toAlgHom Ω F K
  let eF : (F' →ₐ[F] K) ≃ Fin (Fintype.card (F' →ₐ[F] K)) := Fintype.equivFin _
  let e : Fin (Fintype.card (F' →ₐ[F] K)) → (F' →ₐ[Ω] K) := fun i => (eF.symm i).restrictScalars Ω
  have hcomp : ∀ (φ : F' →ₐ[F] K), (φ.restrictScalars Ω).comp q = q₀ := fun φ => by
    exact AlgHom.ext fun x => φ.commutes x
  refine ⟨K, inferInstance, iK, q₀, Fintype.card (F' →ₐ[F] K), e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let f0 : F' →ₐ[F] L := IsScalarTower.toAlgHom F F' L
    exact Fintype.card_pos_iff.2 ⟨f0.codRestrict _ fun x => f0.fieldRange_le_normalClosure ⟨x, rfl⟩⟩
  · exact (PadicSections.G.sum_ramificationIdx_places_eq_finrank Ω F K hF inferInstance).1
  · intro k; exact hcomp _
  · intro i j h
    exact eF.symm.injective (AlgHom.restrictScalars_injective Ω h)
  · intro φ hφ
    let ψ : F' →ₐ[F] K :=
      { φ.toRingHom with commutes' := fun x => congrArg (fun g : F →ₐ[Ω] K => g x) hφ }
    refine ⟨eF ψ, ?_⟩
    ext x; simp [e, ψ]
  · intro a ha
    have hb : a ∈ (⊥ : IntermediateField F K) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      exact ha (σ.restrictScalars Ω) (AlgHom.ext fun x => σ.commutes x)
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 hb
    exact ⟨b, hb⟩

end PadicSections.G.LocalCurveModels

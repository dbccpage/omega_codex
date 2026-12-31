import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem gen (σ : k →+* ℂ) (e : (InfinitePlace.mk σ).Completion ≃+* 𝕜)
    (hue : ∀ t : 𝕜, pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k) = uS σ (cc t))
    (y : G k n) (h : GL (Fin n) 𝕜) :
    MatrixZetaIntegrals.vec (glInfiniteComponent (y * infinitePlaceEmbedding _ e h)).val = aS σ (glInfiniteComponent y).val h.val ∧ ∀ u, gv u (y * infinitePlaceEmbedding _ e h) = gv u y := by
  obtain ⟨ι, hι⟩ : ∃ ι : 𝕜 → Ad k, ι = fun t => (Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) := ⟨_, rfl⟩
  have hue' : ∀ t, pinf (ι t) = uS σ (cc t) := by subst hι; exact hue
  have hpv : ∀ u t, pv u (ι t) = 0 := by subst hι; exact fun _ _ => rfl
  have hj : ∀ a c, (infinitePlaceEmbedding _ e h : G k n).val a c = (1 : Matrix (Fin n) (Fin n) (Ad k)) a c +
      ι (h.val a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c) := by subst hι; exact fun a c => rfl
  have one1 : ∀ {B : Type} [Ring B] (φ : Ad k →+* B) (a c : Fin n), φ ((1 : Matrix (Fin n) (Fin n) (Ad k)) a c) = (1 : Matrix (Fin n) (Fin n) B) a c := by
    intro B _ φ a c
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  constructor
  · rw [map_mul, Units.val_mul]
    show MatrixZetaIntegrals.vec _ = MatrixZetaIntegrals.vec _
    congr 2
    refine Matrix.ext fun a c => ?_
    show pinf ((infinitePlaceEmbedding _ e h : G k n).val a c) = _
    rw [hj, map_add, hue', one1]
    rfl
  · intro u
    rw [map_mul]
    have : gv u (infinitePlaceEmbedding _ e h) = 1 := by
      apply Units.ext
      refine Matrix.ext fun a c => ?_
      show pv u ((infinitePlaceEmbedding _ e h : G k n).val a c) = _
      rw [hj, map_add, one1, hpv, add_zero]
      rfl
    rw [this, mul_one]

theorem main : AdelicAnalysis.St_bas → DeterminantOperators.ArchimedeanPlaceCoordinates → TranslatedPointCoordinates := by
  intro _ hue k _ _ n σ
  refine ⟨fun e y h => gen σ e (fun t => ?_) y h, fun e he hσ y h => gen σ e (fun t => ?_) y h⟩
  · rw [(hue k σ).1 e t]; simp [cc]
  · rw [(hue k σ).2 e he hσ t]; simp [cc]

end GeneralLinearForms.Proofs₂.GodementJacquetLemma

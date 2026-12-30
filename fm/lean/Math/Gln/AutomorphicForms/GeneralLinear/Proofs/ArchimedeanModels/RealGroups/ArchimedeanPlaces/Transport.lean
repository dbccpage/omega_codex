import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedWhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanPlaceTransport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 𝕂 : Type} [RCLike 𝕜] [RCLike 𝕂] {ι κ : Type} [Fintype ι] [Fintype κ]

def tr (A : UniformInfinitePlaces k 𝕂 ι) (f : 𝕜 ≃+* 𝕂) (σ : κ ≃ ι) (hre : ∀ x, RCLike.re (f x) = RCLike.re x) (hn : ∀ x, ‖f x‖ = ‖x‖)
    (hd : dd 𝕜 = dd 𝕂) : UniformInfinitePlaces k 𝕜 κ where
  E :=
    { toFun := fun x j => f.symm (A.E x (σ j))
      invFun := fun y => A.E.symm fun i => f (y (σ.symm i))
      left_inv := fun x => by simp
      right_inv := fun y => by funext j; simp
      map_mul' := fun x y => by funext j; simp
      map_add' := fun x y => by funext j; simp }
  cont := by
    have hs : Isometry f.symm := AddMonoidHomClass.isometry_of_norm f.symm fun y => by
      rw [← hn, f.apply_symm_apply]
    exact continuous_pi fun j => hs.continuous.comp ((continuous_apply (σ j)).comp A.cont)
  conti := by
    have hs : Isometry f := AddMonoidHomClass.isometry_of_norm f hn
    exact A.conti.comp (continuous_pi fun i => hs.continuous.comp (continuous_apply (σ.symm i)))
  psi := fun x => by
    rw [A.psi, ← σ.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    show ek (A.E x (σ j)) = ek (f.symm (A.E x (σ j)))
    simp only [ek]
    rw [← hre (f.symm _), f.apply_symm_apply, hd]
  nrm := fun x => by
    rw [A.nrm, ← σ.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    show md (A.E x (σ j)) = md (f.symm (A.E x (σ j)))
    simp only [md]
    rw [← hn (f.symm _), f.apply_symm_apply, hd]

theorem main : GeneralLinearForms.ArchimedeanParameters.TotallyRealArchimedeanIdentification → GeneralLinearForms.ArchimedeanParameters.FieldWithSingleComplexPlace → NumberFieldWithOneInfinitePlace := by
  intro hR hC 𝕜 _
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · obtain ⟨A, -⟩ := hR ℚ
    have : Unique (ℚ →+* ℂ) := ⟨⟨algebraMap ℚ ℂ⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨ℚ, inferInstance, inferInstance, ⟨tr A (RCLike.realRingEquiv h) (Equiv.ofUnique _ _) (fun x => rfl)
      (fun x => (RCLike.realLinearIsometryEquiv h).norm_map x) (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq⟩⟩
  · obtain ⟨k, i1, i2, ⟨A⟩⟩ := hC
    exact ⟨k, i1, i2, ⟨tr A (RCLike.complexRingEquiv h) (Equiv.refl _) (fun x => by simp [RCLike.complexRingEquiv])
      (fun x => (RCLike.complexLinearIsometryEquiv h).norm_map x) (RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq⟩⟩

end GeneralLinearForms.Proofs₂.ArchimedeanPlaceTransport

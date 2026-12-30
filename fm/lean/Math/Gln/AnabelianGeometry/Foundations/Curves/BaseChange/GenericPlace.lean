import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.LinearDisjointness

noncomputable section
open scoped Classical TensorProduct

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem exists_place_with_values_algHom [IsAlgClosed k] [IsAlgClosed κ] (hF : IsConstantCompositum k L κ F) (e : L →ₐ[k] κ) :
    ∃ θ : B.HPlace κ F, ∀ f : L, algebraMap L F f ∈ θ.1 ∧
      θ.1.valuation (algebraMap L F f - algebraMap κ F (e f)) < 1 := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  let jL := IsScalarTower.toAlgHom k L F
  let jK := IsScalarTower.toAlgHom k κ F
  let A := jL.range
  let Bk := jK.range
  let eL := AlgEquiv.ofInjective jL (algebraMap L F).injective
  let eK := AlgEquiv.ofInjective jK (algebraMap κ F).injective
  have heK : ∀ g : Bk, algebraMap κ F (eK.symm g) = g.1 := fun g => by
    have h := congrArg Subtype.val (eK.apply_symm_apply g)
    exact h
  have heL : ∀ a : A, algebraMap L F (eL.symm a) = a.1 := fun a => by
    have h := congrArg Subtype.val (eL.apply_symm_apply a)
    exact h
  have hB : LinearIndependent Bk (A.val ∘ (Module.Basis.ofVectorSpace k A)) := by
    let b := Module.Basis.ofVectorSpace k A
    have hv : LinearIndependent k (fun i => eL.symm (b i)) :=
      b.linearIndependent.map' eL.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    have hκ := linearIndependent_constantExtension hF _ _ hv
    rw [linearIndependent_iff'] at hκ ⊢
    intro s g hg i hi
    have h0 := hκ s (fun i => eK.symm (g i)) (by
      rw [← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, heK, heL]
      rfl) i hi
    have : g i = eK (eK.symm (g i)) := (eK.apply_symm_apply _).symm
    rw [this, h0, map_zero]
  have H : A.LinearDisjoint Bk :=
    Subalgebra.LinearDisjoint.of_basis_left_of_commute A Bk _ hB (fun _ _ => Commute.all _ _)
  let fA : A →ₐ[k] κ := e.comp eL.symm.toAlgHom
  let fB : Bk →ₐ[k] κ := eK.symm.toAlgHom
  let ψ : ↥(A ⊔ Bk) →ₐ[k] κ :=
    (Algebra.TensorProduct.lift fA fB (fun _ _ => Commute.all _ _)).comp H.mulMap.symm.toAlgHom
  have hA : ∀ f : L, algebraMap L F f ∈ A ⊔ Bk := fun f => le_sup_left (a := A) ⟨f, rfl⟩
  have hK : ∀ c : κ, algebraMap κ F c ∈ A ⊔ Bk := fun c => le_sup_right (a := A) ⟨c, rfl⟩
  have hψA : ∀ f : L, ψ ⟨algebraMap L F f, hA f⟩ = e f := fun f => by
    have hx : (⟨algebraMap L F f, hA f⟩ : ↥(A ⊔ Bk)) = H.mulMap (eL f ⊗ₜ[k] (1 : Bk)) := by
      apply Subtype.ext
      rw [Subalgebra.LinearDisjoint.val_mulMap_tmul]
      simp only [OneMemClass.coe_one, mul_one]
      rfl
    rw [hx]
    simp [ψ, fA]
  have hψK : ∀ c : κ, ψ ⟨algebraMap κ F c, hK c⟩ = c := fun c => by
    have hx : (⟨algebraMap κ F c, hK c⟩ : ↥(A ⊔ Bk)) = H.mulMap ((1 : A) ⊗ₜ[k] eK c) := by
      apply Subtype.ext
      rw [Subalgebra.LinearDisjoint.val_mulMap_tmul]
      simp only [OneMemClass.coe_one, one_mul]
      rfl
    rw [hx]
    simp [ψ, fB]
  let I : Ideal (A ⊔ Bk).toSubring := RingHom.ker (ψ.toRingHom : ↥(A ⊔ Bk) →+* κ)
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : (A ⊔ Bk).toSubring) ∈ I := h ▸ Submodule.mem_top
    have : ψ 1 = 0 := h1
    simp at this
  obtain ⟨V, hRV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ f : L, algebraMap L F f - algebraMap κ F (e f) ∈ V.nonunits := fun f => by
    apply hIV
    refine ⟨⟨algebraMap L F f, hA f⟩ - ⟨algebraMap κ F (e f), hK (e f)⟩, ?_, rfl⟩
    show ψ.toRingHom (⟨algebraMap L F f, hA f⟩ - ⟨algebraMap κ F (e f), hK (e f)⟩) = 0
    rw [map_sub]
    show ψ _ - ψ _ = 0
    rw [hψA, hψK, sub_self]
  have hVK : ∀ c : κ, algebraMap κ F c ∈ V := fun c => hRV (hK c)
  have hVtop : V ≠ ⊤ := by
    intro htop
    obtain ⟨t, ht⟩ := exists_transcendental_algebraMap_compositum hF
    have hd : algebraMap L F t - algebraMap κ F (e t) ≠ 0 := by
      intro h0
      apply ht
      rw [sub_eq_zero.1 h0]
      exact isAlgebraic_algebraMap _
    have hlt := (ValuationSubring.mem_nonunits_iff _).1 (hmem t)
    exact UltralimitFunctionField.not_valuation_lt_one_of_inv_mem V hd (by rw [htop]; exact ValuationSubring.mem_top _) hlt
  refine ⟨⟨V, hVK, hVtop⟩, fun f => ⟨hRV (hA f), (ValuationSubring.mem_nonunits_iff _).1 (hmem f)⟩⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

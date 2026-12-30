import Mathlib

noncomputable section

namespace PadicSections.G
namespace GenBCOntoA

open scoped TensorProduct

theorem disj_all {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra A' L'] (jL : Lb →+* L')
    (hd : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i)))
    (ι : Type) (b : ι → Lb) (hb : LinearIndependent ka b) :
    LinearIndependent A' (fun i => jL (b i)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := s.equivFin
  have h1 : LinearIndependent ka (b ∘ (Subtype.val : s → ι)) := hb.comp _ Subtype.val_injective
  have h2 : LinearIndependent ka ((b ∘ (Subtype.val : s → ι)) ∘ e.symm) :=
    h1.comp _ e.symm.injective
  have h3 := hd _ _ h2
  exact (linearIndependent_equiv' e.symm (f := fun i : s => jL (b i)) rfl).1 h3

theorem lift_inj {ka A' Lb Ω : Type} [Field ka] [Field A'] [Field Lb] [Field Ω] [Algebra ka A']
    [Algebra ka Lb] [Algebra A' Ω] [Algebra ka Ω] [IsScalarTower ka A' Ω] (f : Lb →ₐ[ka] Ω)
    (hli : ∀ (ι : Type) (b : ι → Lb), LinearIndependent ka b →
      LinearIndependent A' (fun i => f (b i))) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId A' Ω) f
      (fun _ _ => Commute.all _ _)) := by
  classical
  let b := Module.Basis.ofVectorSpace ka Lb
  let B := Algebra.TensorProduct.basis A' b
  have hl := hli _ b b.linearIndependent
  let φ := Algebra.TensorProduct.lift (Algebra.ofId A' Ω) f (fun _ _ => Commute.all _ _)
  refine (injective_iff_map_eq_zero φ).2 fun x h => ?_
  have hx : Finsupp.linearCombination A' (fun i => f (b i)) (B.repr x) = 0 := by
    have h' : φ.toLinearMap x = 0 := h
    rw [← B.linearCombination_repr x, Finsupp.apply_linearCombination] at h'
    convert h' using 2
    congr 1
    funext i
    simp [φ, B, Algebra.TensorProduct.basis_apply]
  have h0 := linearIndependent_iff.1 hl _ hx
  rw [← B.linearCombination_repr x, h0, map_zero]

end GenBCOntoA
end PadicSections.G

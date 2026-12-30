import Mathlib

noncomputable section

open scoped TensorProduct

namespace PadicSections.G.LinearIndependenceInjective

theorem linearIndependent_map_basis {k Ω A E : Type} [Field k] [Field Ω] [Field A] [Field E] [Algebra k Ω]
    [Algebra k A] [Algebra Ω E] [Algebra k E] [IsScalarTower k Ω E] (ι : A →ₐ[k] E)
    (h : ∀ (n : ℕ) (x : Fin n → A), LinearIndependent k x → LinearIndependent Ω (ι ∘ x))
    {I : Type} (b : Module.Basis I k A) : LinearIndependent Ω (fun i => ι (b i)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := s.equivFin
  have hx : LinearIndependent k (fun j : Fin s.card => b (e.symm j : I)) :=
    b.linearIndependent.comp (fun j => (e.symm j : I))
      (fun j j' hj => e.symm.injective (Subtype.ext hj))
  have h2 := (h _ _ hx).comp e e.injective
  convert h2 using 1
  funext i
  simp

theorem inj_of {k Ω A E : Type} [Field k] [Field Ω] [Field A] [Field E] [Algebra k Ω]
    [Algebra k A] [Algebra Ω E] [Algebra k E] [IsScalarTower k Ω E] (ι : A →ₐ[k] E)
    (h : ∀ (n : ℕ) (x : Fin n → A), LinearIndependent k x → LinearIndependent Ω (ι ∘ x)) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId Ω E) ι
      (fun _ _ => Commute.all _ _)) := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  let bT := Algebra.TensorProduct.basis Ω b
  have hv := linearIndependent_map_basis ι h b
  set φ := Algebra.TensorProduct.lift (Algebra.ofId Ω E) ι (fun _ _ => Commute.all _ _)
  have key : φ.toLinearMap = (Finsupp.linearCombination Ω (fun i => ι (b i))).comp
      bT.repr.toLinearMap := by
    apply bT.ext
    intro i
    simp [bT, Algebra.TensorProduct.basis_apply, φ]
  intro t t' htt
  have h1 : Finsupp.linearCombination Ω (fun i => ι (b i)) (bT.repr t) =
      Finsupp.linearCombination Ω (fun i => ι (b i)) (bT.repr t') := by
    have e1 := LinearMap.congr_fun key t
    have e2 := LinearMap.congr_fun key t'
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at e1 e2
    rw [← e1, ← e2]
    exact htt
  exact bT.repr.injective (hv h1)

end PadicSections.G.LinearIndependenceInjective

import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.TensorDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open scoped TensorProduct

section Instances
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] [∀ i, Module.Free R (V i)]

instance piTensorProduct_free : Module.Free R (⨂[R] i, V i) :=
  Module.Free.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis R (V i))

instance piTensorProduct_finite [∀ i, Module.Finite R (V i)] : Module.Finite R (⨂[R] i, V i) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis R (V i))

instance tens_free (X : ι → CategoryTheory.SimplicialObject (ModuleCat.{0} R))
    [∀ i n, Module.Free R ((X i).obj n)] (n : SimplexCategoryᵒᵖ) : Module.Free R ((tens X).obj n) :=
  piTensorProduct_free (V := fun i => ((X i).obj n : Type))

instance tens_finite (X : ι → CategoryTheory.SimplicialObject (ModuleCat.{0} R))
    [∀ i n, Module.Free R ((X i).obj n)] [∀ i n, Module.Finite R ((X i).obj n)] (n : SimplexCategoryᵒᵖ) :
    Module.Finite R ((tens X).obj n) :=
  piTensorProduct_finite (V := fun i => ((X i).obj n : Type))

end Instances

variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

theorem finrank_piTensorProduct_const [StrongRankCondition R] (r : ℕ) :
    Module.finrank R (⨂[R] _ : Fin (r + 1), V) = Module.finrank R V ^ (r + 1) := by
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun _ : Fin (r + 1) => Module.Free.chooseBasis R V),
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Module.finrank_eq_card_chooseBasisIndex]

private theorem const_iff {κ : Type} {r : ℕ} (c : Fin (r + 1) → κ) :
    (∀ i : Fin r, c i.succ = c i.castSucc) ↔ c = fun _ => c 0 := by
  constructor
  · intro h
    funext j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => rw [h i, ih]
  · intro h i
    rw [h]

theorem trace_shift (r : ℕ) (f : V →ₗ[R] V) (S : (⨂[R] _ : Fin (r + 1), V) →ₗ[R] ⨂[R] _ : Fin (r + 1), V)
    (hS : ∀ x : Fin (r + 1) → V, S (⨂ₜ[R] i, x i) = ⨂ₜ[R] i, if i = Fin.last r then f (x 0) else x (i + 1)) :
    LinearMap.trace R _ S = LinearMap.trace R V f := by
  classical
  set b := Module.Free.chooseBasis R V
  set B := Basis.piTensorProduct fun _ : Fin (r + 1) => b
  rw [LinearMap.trace_eq_matrix_trace R B, LinearMap.trace_eq_matrix_trace R b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  set M : Module.Free.ChooseBasisIndex R V → R := fun a => b.repr (f (b a)) a
  have key : ∀ c : Fin (r + 1) → Module.Free.ChooseBasisIndex R V,
      B.repr (S (B c)) c = ∑ a, if c = (fun _ => a) then M a else 0 := by
    intro c
    rw [Basis.piTensorProduct_apply, hS, Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin r, (b.repr (if i.castSucc = Fin.last r then f (b (c 0)) else b (c (i.castSucc + 1))))
        (c i.castSucc) = if c i.succ = c i.castSucc then 1 else 0 := by
      intro i
      rw [if_neg (Fin.castSucc_ne_last i), Fin.coeSucc_eq_succ, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [h1, Finset.prod_boole]
    rw [Finset.sum_eq_single (c 0)]
    · by_cases hc : ∀ i : Fin r, c i.succ = c i.castSucc
      · have hc' := (const_iff c).1 hc
        rw [if_pos (fun i _ => hc i), if_pos hc', one_mul]
        simp only [M]
        rw [hc']
        simp
      · rw [if_neg (fun h => hc fun i => h i (Finset.mem_univ _)), zero_mul, if_neg (fun h => hc ((const_iff c).2 h))]
    · intro a _ ha
      rw [if_neg]
      intro h
      exact ha (by rw [h])
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

end ArtinAllFieldsProofs.DoldKanSimplicialTraces

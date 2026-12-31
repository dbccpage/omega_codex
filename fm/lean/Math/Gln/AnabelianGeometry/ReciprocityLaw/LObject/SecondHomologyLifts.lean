import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.SecondHomology
open Matrix

variable {A B C ι κ ν : Type} [Ring A] [Ring B] [Ring C] [Fintype ι] [Fintype κ] [Fintype ν]
  {π : A →+* B} {x D : ι → A} {x' D' : κ → A} {x'' D'' : ν → A} {a b s t : A}

def Lifts (x D : ι → A) (x' D' : κ → A) (a t : A) : Prop :=
  ∃ U : Matrix ι κ A, x ᵥ* U = a • x' ∧ U *ᵥ D' = fun i => D i * t

theorem map_row (h : IsExact π x D) (i : ι) : π (x i) = 0 := by
  classical
  exact (h.exact₀ _).2 ⟨Pi.single i 1, by simp⟩

theorem row_column (h : IsExact π x D) : x ⬝ᵥ D = 0 := (h.exact₁ D).2 ⟨1, by simp⟩

theorem exists_top (h : IsExact π x D) (hD : x' ⬝ᵥ D' = 0) {U : Matrix ι κ A}
    (hU : x ᵥ* U = a • x') : ∃ t, U *ᵥ D' = fun i => D i * t :=
  ((h.exact₁ (U *ᵥ D')).1 (by rw [dotProduct_mulVec, hU, smul_dotProduct, hD, smul_zero])).imp
    fun _ ht => (funext ht).symm

theorem exists_lifts (h : IsExact π x D) (hx : ∀ j, π (x' j) = 0) (hD : x' ⬝ᵥ D' = 0) (a : A) :
    ∃ t, Lifts x D x' D' a t := by
  choose u hu using fun j => (h.exact₀ (a * x' j)).1 (by simp [hx])
  have hU : x ᵥ* (of u)ᵀ = a • x' := funext hu
  exact (exists_top h hD hU).imp fun _ ht => ⟨_, hU, ht⟩

theorem Lifts.of_commute {x' D' : ι → A} (hx : ∀ i, a * x' i = x i * a)
    (hD : ∀ i, a * D' i = D i * a) : Lifts x D x' D' a a := by
  classical
  exact ⟨diagonal fun _ => a, funext fun i => (vecMul_diagonal ..).trans (hx i).symm,
    funext fun i => (mulVec_diagonal ..).trans (hD i)⟩

theorem Lifts.one : Lifts x D x D 1 1 := .of_commute (by simp) (by simp)

theorem Lifts.mul (h : Lifts x D x' D' a t) (h' : Lifts x' D' x'' D'' b s) :
    Lifts x D x'' D'' (a * b) (t * s) := by
  obtain ⟨U, h₁, h₂⟩ := h
  obtain ⟨V, k₁, k₂⟩ := h'
  refine ⟨U * V, by rw [← vecMul_vecMul, h₁, smul_vecMul, k₁, mul_smul], funext fun i => ?_⟩
  rw [← mulVec_mulVec, k₂, ← mul_assoc, ← congrFun h₂ i]
  simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem Lifts.map (h : Lifts x D x' D' a t) (f : A →+* C) :
    Lifts (f ∘ x) (f ∘ D) (f ∘ x') (f ∘ D') (f a) (f t) := by
  obtain ⟨U, h₁, h₂⟩ := h
  exact ⟨U.map f, funext fun j => by simp [← f.map_vecMul, h₁],
    funext fun i => by simp [← f.map_mulVec, h₂]⟩

theorem Lifts.unique (h : IsExact π x D) (f : A →+* C) (hf : ∀ i, f (D i) = 0)
    (ht : Lifts x D x D a t) (hs : Lifts x D x D b s) (hab : π a = π b) : f t = f s := by
  obtain ⟨U, h₁, h₂⟩ := ht
  obtain ⟨V, k₁, k₂⟩ := hs
  obtain ⟨u, hu⟩ := (h.exact₀ (a - b)).1 (by simp [hab])
  have hx : x ᵥ* (U - V - vecMulVec u x) = 0 := by
    simp [vecMul_sub, vecMul_vecMulVec, h₁, k₁, hu, sub_smul]
  choose v hv using fun j => (h.exact₁ _).1 (congrFun hx j)
  have homotopy : U - V - vecMulVec u x = vecMulVec D v := Matrix.ext fun i j => (hv j i).symm
  have key : t - s - v ⬝ᵥ D = 0 := h.injective _ fun i => by
    simpa [sub_mulVec, vecMulVec_mulVec, h₂, k₂, row_column h, mul_sub, sub_eq_zero] using
      congrArg (fun M => (M *ᵥ D) i) homotopy
  simpa [dotProduct, hf, sub_eq_zero] using congrArg f key

theorem Lifts.independent {k : Type} [CommRing k] (h : IsExact π x D) (h' : IsExact π x' D')
    (f : A →+* k) (hf : ∀ i, f (D i) = 0) (ht : Lifts x D x D a t) (hs : Lifts x' D' x' D' a s) :
    f t = f s := by
  obtain ⟨u, hu⟩ := exists_lifts h (map_row h') (row_column h') 1
  obtain ⟨v, hv⟩ := exists_lifts h' (map_row h) (row_column h) 1
  rw [ht.unique h f hf ((hu.mul hs).mul hv) (by simp), map_mul, map_mul, mul_right_comm,
    ← map_mul, (hu.mul hv).unique h f hf .one (by simp), map_one, one_mul]

theorem isClosed_lifts [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] :
    IsClosed {y : A × A | Lifts x D x' D' y.1 y.2} := by
  have : CompactSpace (Matrix ι κ A) := inferInstanceAs (CompactSpace (ι → κ → A))
  have closed : IsClosed {y : Matrix ι κ A × A × A |
      x ᵥ* y.1 = y.2.1 • x' ∧ y.1 *ᵥ D' = fun i => D i * y.2.2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop))
  convert isClosedMap_snd_of_compactSpace _ closed
  ext ⟨a, t⟩
  simp [Lifts]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.SecondHomology

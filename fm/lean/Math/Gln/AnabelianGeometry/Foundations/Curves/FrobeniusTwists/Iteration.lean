import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Statements

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

section Ops
variable {k M : Type} [Field k] [Field M] [Algebra k M]

theorem constantAutPow_apply (s : ConstantPreservingAut₃ k M) (n : ℕ) (x : M) : (constantAutPow s n).σ x = (⇑s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem push_constantAutComp (s t : ConstantPreservingAut₃ k M) (V : HPlace k M) :
    HPlace.push (constantAutComp₂ s t) V = HPlace.push s (HPlace.push t V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  rfl

theorem push_constantAutId (V : HPlace k M) : HPlace.push (constantAutId : ConstantPreservingAut₃ k M) V = V := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  rfl

theorem push_constantAutPow (s : ConstantPreservingAut₃ k M) (n : ℕ) : HPlace.push (constantAutPow s n) = (HPlace.push s)^[n] := by
  induction n with
  | zero => funext V; exact push_constantAutId V
  | succ n ih =>
    funext V
    rw [Function.iterate_succ_apply', ← ih]
    exact push_constantAutComp s (constantAutPow s n) V

theorem Nf_kpow_eq_Nf_mul (s : ConstantPreservingAut₃ k M) (n j : ℕ) : PlacesFixedByIterate (constantAutPow s n) j = PlacesFixedByIterate s (n * j) := by
  ext V
  simp only [PlacesFixedByIterate, Set.mem_setOf_eq, push_constantAutPow, ← Function.iterate_mul]

theorem nf_one (s : ConstantPreservingAut₃ k M) : PlacesFixedByIterate s 1 = {V | HPlace.push s V = V} := by
  ext V; simp [PlacesFixedByIterate]

end Ops

def restr {k M : Type} [Field k] [Field M] [Algebra k M] (φ : ConstantPreservingAut₃ k M)
    (K0 : IntermediateField k M) (h1 : ∀ x ∈ K0, φ.σ x ∈ K0) (h2 : ∀ x ∈ K0, φ.σ.symm x ∈ K0) :
    ConstantPreservingAut₃ k K0 where
  σ := { toFun := fun x => ⟨φ.σ x, h1 x x.2⟩
         invFun := fun x => ⟨φ.σ.symm x, h2 x x.2⟩
         left_inv := fun x => Subtype.ext (by simp)
         right_inv := fun x => Subtype.ext (by simp)
         map_mul' := fun x y => Subtype.ext (by simp)
         map_add' := fun x y => Subtype.ext (by simp) }
  keep := fun c => by
    obtain ⟨c', h⟩ := φ.keep c
    exact ⟨c', Subtype.ext (by simpa using h)⟩
  keep_symm := fun c => by
    obtain ⟨c', h⟩ := φ.keep_symm c
    exact ⟨c', Subtype.ext (by simpa using h)⟩

theorem restr_apply {k M : Type} [Field k] [Field M] [Algebra k M] (φ : ConstantPreservingAut₃ k M)
    (K0 : IntermediateField k M) (h1 : ∀ x ∈ K0, φ.σ x ∈ K0) (h2 : ∀ x ∈ K0, φ.σ.symm x ∈ K0)
    (x : K0) : ((restr φ K0 h1 h2).σ x : M) = φ.σ x := rfl

def GaloisFixedPlaceCountOfFinite : Prop := ∀ (k K0 M : Type) [Field k] [Field K0] [Field M] [Algebra k K0]
  [Algebra K0 M] [Algebra k M] [IsScalarTower k K0 M] [FiniteDimensional K0 M] [IsGalois K0 M]
  (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0), (∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) →
    ∀ j : ℕ, 1 ≤ j → (∀ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).Finite) →
      (PlacesFixedByIterate ψ j).Finite ∧
      ∑ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).ncard =
        Fintype.card (M ≃ₐ[K0] M) * (PlacesFixedByIterate ψ j).ncard

end FixedPlaceAsymptotics
end G
end PadicSections

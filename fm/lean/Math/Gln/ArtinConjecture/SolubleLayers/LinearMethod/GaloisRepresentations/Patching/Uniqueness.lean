import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.UniquenessTraces
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν k}

theorem Regular.forms_tate [Nonempty ν] (h : Regular A W S) (hQ : IsNew K S Q) (hI : ∀ i, (Q i).w.I ≤ K) {ℓ ℓ' : ι → ν → k}
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (hℓ' : ∀ i, IsLineMat 1 (W.tate A (inK K (Q i).φ)) (ℓ' i) 0 0) :
    forms A W S Q ℓ ⊆ forms A (W.tate A) S Q ℓ' := Dual.forms_tate h hQ hI hℓ hℓ'

theorem Adapted.trace_eq [CharZero k] {A' : Type} [CommRing A'] [CA.IsCNL A'] {_ : Algebra A' k} {W' : MatRep K.toSubgroup ν k}
    {H γ τ l l'} (h : Adapted A W S H γ τ l) (h' : Adapted A' W' S H γ τ l') (hτ : W τ = W' τ)
    (hd : ∀ (n : ℕ) (Q : Fin n → Marked p), InCoset S Q H γ → Separates A W S Q (fun _ => l) →
      ∃ d ∈ forms A W S Q fun _ => l, d ≠ 0 ∧ d ∈ forms A' W' S Q fun _ => l') (g) : (W g).trace = (W' g).trace :=
  Uniq.trace_eq h h' hτ hd g

end ArtinSoluble.L.Rep

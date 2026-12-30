import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.RootAction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  {m : ℕ} (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) {Ω : Type} [Field Ω]
  [Algebra K Ω] [Algebra (RatFunc K) Ω] (N : Subgroup E) [N.Normal] (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N)

def Dat (M : ℕ+) (ζ : Ω) (O : Fin (m + 2) → ValuationSubring Ω) (f x' : Fin (m + 2) → E)
    (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)) (r : Fin (m + 2) → Ω) : Prop := ∀ c : Fin (m + 2),
  IsPlaceOverPoint K (O c) (algebraMap K Ω (y c)) ∧ Onto pr K N π (O c) (f c) (x c.castSucc) ∧ Ine K (O c) (ν c) ∧
    (∀ s : Ω, s ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) → ν c s = ζ * s) ∧
    π (ν c) = ((f c * x' c * (f c)⁻¹ : E) : E ⧸ N) ∧ x' c ∈ ClosedCyclicSubgroup₂ (x c.castSucc) ⊔ N ∧
    r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)

variable {pr x K y N π}

theorem exists_inertia_generator_data [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (hG : InertiaMovesRootsAtPoint)
    {ι : Kb k →+* Ω} (hL : L0d pr x K y ι N π) {M : ℕ+} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (M : ℕ)) :
    ∃ (O : Fin (m + 2) → ValuationSubring Ω) (f x' : Fin (m + 2) → E) (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω))
      (r : Fin (m + 2) → Ω), Dat pr x K y N π M ζ O f x' ν r := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  have H : ∀ c : Fin (m + 2), ∃ (O : ValuationSubring Ω) (f x' : E) (ν : Ω ≃ₐ[RatFunc K] Ω) (r : Ω),
      IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧ Onto pr K N π O f (x c.castSucc) ∧ Ine K O ν ∧
      (∀ s : Ω, s ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) → ν s = ζ * s) ∧
      π ν = ((f * x' * f⁻¹ : E) : E ⧸ N) ∧ x' ∈ ClosedCyclicSubgroup₂ (x c.castSucc) ⊔ N ∧
      r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) := by
    intro c
    obtain ⟨O, f, hA, hO⟩ := hL.2.2.2.2.1 c
    obtain ⟨ν, hν, hνr⟩ := hG K Ω O _ M ζ hA hζ
    obtain ⟨e, he, hπ⟩ := inertia_image_eq_conj hO hν
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) M.pos
    exact ⟨O, f, e, ν, r, hA, hO, hν, hνr, hπ, he, hr⟩
  choose O f x' ν r hD using H
  exact ⟨O, f, x', ν, r, hD⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un

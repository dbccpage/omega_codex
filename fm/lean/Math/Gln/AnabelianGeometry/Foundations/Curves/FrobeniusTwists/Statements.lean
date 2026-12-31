import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

section Ops
variable {k M : Type} [Field k] [Field M] [Algebra k M]

def constantAutComp₂ (s t : ConstantPreservingAut₃ k M) : ConstantPreservingAut₃ k M where
  σ := t.σ.trans s.σ
  keep := fun c => by
    obtain ⟨c₁, h₁⟩ := t.keep c
    obtain ⟨c₂, h₂⟩ := s.keep c₁
    exact ⟨c₂, by simp [h₁, h₂]⟩
  keep_symm := fun c => by
    obtain ⟨c₁, h₁⟩ := s.keep_symm c
    obtain ⟨c₂, h₂⟩ := t.keep_symm c₁
    exact ⟨c₂, by simp [RingEquiv.symm_trans_apply, h₁, h₂]⟩

def constantAutId : ConstantPreservingAut₃ k M := ⟨RingEquiv.refl M, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

def constantAutPow (s : ConstantPreservingAut₃ k M) : ℕ → ConstantPreservingAut₃ k M
  | 0 => constantAutId
  | n + 1 => constantAutComp₂ s (constantAutPow s n)

def ofAlg {K0 : Type} [Field K0] [Algebra k K0] [Algebra K0 M] [IsScalarTower k K0 M]
    (γ : M ≃ₐ[K0] M) : ConstantPreservingAut₃ k M where
  σ := γ.toRingEquiv
  keep := fun c => ⟨c, by
    change γ (algebraMap k M c) = _
    rw [IsScalarTower.algebraMap_apply k K0 M]; exact γ.commutes _⟩
  keep_symm := fun c => ⟨c, by
    change γ.symm (algebraMap k M c) = _
    rw [IsScalarTower.algebraMap_apply k K0 M]; exact γ.symm.commutes _⟩

end Ops

def SeparationProperty₂ : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∃ (b : ℕ) (t : L), 1 ≤ b ∧ (⇑s.σ)^[b] t = t ∧
    Transcendental k t ∧ FiniteDimensional (IntermediateField.adjoin k {t}) L ∧
    Algebra.IsSeparable (IntermediateField.adjoin k {t}) L

def ExistsGaloisClosureFrobenius : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∀ (b : ℕ) (t : L), 1 ≤ b → (⇑s.σ)^[b] t = t →
    Transcendental k t → FiniteDimensional (IntermediateField.adjoin k {t}) L →
    Algebra.IsSeparable (IntermediateField.adjoin k {t}) L →
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M) (_ : IsScalarTower k L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M)
      (_ : FiniteDimensional (IntermediateField.adjoin k {algebraMap L M t}) M)
      (_ : IsGalois (IntermediateField.adjoin k {algebraMap L M t}) M)
      (c g' : ℕ) (φ : ConstantPreservingAut₃ k M), 1 ≤ c ∧ Frob p k M g' (d * (b * c)) φ ∧
      ∀ x : L, φ.σ (algebraMap L M x) = algebraMap L M ((⇑s.σ)^[b * c] x)

def GaloisFixedPlaceCount : Prop := ∀ (k K0 M : Type) [Field k] [Field K0] [Field M] [Algebra k K0]
  [Algebra K0 M] [Algebra k M] [IsScalarTower k K0 M] [FiniteDimensional K0 M] [IsGalois K0 M]
  (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0), (∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) →
    ∀ j : ℕ, 1 ≤ j → (PlacesFixedByIterate ψ j).Finite →
      (∀ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).Finite) ∧
      ∑ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).ncard =
        Fintype.card (M ≃ₐ[K0] M) * (PlacesFixedByIterate ψ j).ncard

def RatFuncFixedPlaceCount : Prop := ∀ (p : ℕ) (k K0 : Type) [Field k] [Field K0] [Algebra k K0] (e : ℕ)
  (t : K0) (ψ : ConstantPreservingAut₃ k K0), p.Prime → IsAlgClosed k → CharP k p → 1 ≤ e → Transcendental k t →
    IntermediateField.adjoin k {t} = ⊤ → ψ.σ t = t →
    (∀ c : k, ψ.σ (algebraMap k K0 c) = algebraMap k K0 (c ^ (p ^ e))) →
    ∀ j : ℕ, 1 ≤ j → (PlacesFixedByIterate ψ j).Finite ∧ (PlacesFixedByIterate ψ j).ncard = (p ^ e) ^ j + 1

def TwistIsFrobenius : Prop := ∀ (p : ℕ) (k K0 M : Type) [Field k] [Field K0] [Field M] [Algebra k K0]
  [Algebra K0 M] [Algebra k M] [IsScalarTower k K0 M] [FiniteDimensional K0 M] (g d : ℕ)
  (φ : ConstantPreservingAut₃ k M), Frob p k M g d φ →
    (∀ x : K0, ∃ y : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M y) →
    ∀ (γ : M ≃ₐ[K0] M) (j : ℕ), 1 ≤ j → Frob p k M g (d * j) (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j))

end FixedPlaceAsymptotics
end G
end PadicSections

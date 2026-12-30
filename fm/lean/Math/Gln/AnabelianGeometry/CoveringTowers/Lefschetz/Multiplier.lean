import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

namespace Lefschetz

variable {R ι : Type} [CommRing R] [IsDomain R] [CharZero R] [Fintype ι]

theorem dotProduct_mulVec_self {Ω : Matrix ι ι R} (h : Ωᵀ = -Ω) (y : ι → R) : Ω *ᵥ y ⬝ᵥ y = 0 := by
  rw [← CharZero.eq_neg_self_iff, ← neg_dotProduct, ← neg_mulVec, ← h, mulVec_transpose,
    ← dotProduct_mulVec, dotProduct_comm]

variable [DecidableEq ι]

theorem transvection_mul_mul_transpose {Ω : Matrix ι ι R} (h : Ωᵀ = -Ω) (v y : ι → R) :
    (1 + vecMulVec v y) * Ω * (1 + vecMulVec v y)ᵀ =
      Ω + (vecMulVec (Ω *ᵥ y) v - vecMulVec v (Ω *ᵥ y)) := by
  rw [add_mul, one_mul, vecMulVec_mul, ← mulVec_transpose, h, transpose_add, transpose_one,
    transpose_vecMulVec, mul_add, mul_one, mul_vecMulVec]
  simp [add_mulVec, neg_mulVec, vecMulVec_mulVec, dotProduct_mulVec_self h]
  abel

theorem exists_eq_smul_J {Ω : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hΩ : Ωᵀ = -Ω)
    (h : ∀ A ∈ symplecticGroup ι R, ∃ m : R, A * Ω * Aᵀ = m • Ω) : ∃ c : R, Ω = c • J ι R := by
  have key (y) : vecMulVec (Ω *ᵥ y) (J ι R *ᵥ y) = vecMulVec (J ι R *ᵥ y) (Ω *ᵥ y) := by
    obtain ⟨m, hm⟩ := h (1 + vecMulVec (J ι R *ᵥ y) y) (SymplecticGroup.mem_iff.2 (by
      rw [transvection_mul_mul_transpose (J_transpose ι R), sub_self, add_zero]))
    rw [transvection_mul_mul_transpose hΩ] at hm
    have : (1 - m) • Ω *ᵥ y = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa [add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec_self hΩ,
        dotProduct_mulVec_self (J_transpose ι R)] using congr($hm *ᵥ y)
    obtain h₁ | h₀ := smul_eq_zero.1 this
    · simpa [← sub_eq_zero.1 h₁, sub_eq_zero] using hm
    · simp [h₀]
  obtain ⟨S, rfl⟩ : ∃ S, Ω = S * J ι R := ⟨-Ω * J ι R, by simp [mul_assoc, J_squared]⟩
  have hS (v : ι ⊕ ι → R) (i j) : (S *ᵥ v) i * v j = v i * (S *ᵥ v) j := by
    simpa [mul_assoc, J_squared, vecMulVec_apply] using congr($(key ((-J ι R) *ᵥ v)) i j)
  have h₀ {i j} (hij : i ≠ j) : S i j = 0 := by simpa [hij] using hS (Pi.single j 1) i j
  have h₁ (i j) : S i i = S j j := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    · have := hS (Pi.single i (1 : R) + Pi.single j (1 : R)) i j
      simpa [mulVec_add, hij, hij.symm, h₀] using this
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (ι ⊕ ι)
  · exact ⟨0, Subsingleton.elim ..⟩
  refine ⟨S i₀ i₀, ?_⟩
  rw [← smul_one_mul]
  congr 1
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp [h₁ i i₀]
  · simp [hij, h₀]

end Lefschetz

theorem FullRepresentation.mul_mul_transpose_eq_smul {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}
    (ρ : FullRepresentation p g G) {Ω : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]} (hΩ : Ωᵀ = -Ω)
    (h : ∀ γ, ∃ m : ℤ_[p], ρ.hom γ * Ω * (ρ.hom γ)ᵀ = m • Ω) (γ : G) :
    ρ.hom γ * Ω * (ρ.hom γ)ᵀ = ρ.multiplier γ • Ω := by
  obtain ⟨c, rfl⟩ := Lefschetz.exists_eq_smul_J hΩ fun A hA => by
    obtain ⟨γ, rfl⟩ := ρ.full A hA
    exact h γ
  rw [mul_smul_comm, smul_mul_assoc, ρ.similitude, smul_comm]

end MainClauses.AnabelianReciprocity.Tower

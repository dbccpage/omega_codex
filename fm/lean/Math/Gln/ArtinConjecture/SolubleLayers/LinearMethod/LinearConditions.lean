import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
namespace ArtinSoluble.L
open ArtinGalois.Data DworkFamily.St
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6}

structure Linear (d8 : I8 d7) : Prop where
  one : ∀ P P', Over d6.l6 P → Over d6.l6 P' → (∃ g ∈ Ine P, d6.c g ≠ 0) → (∃ g ∈ Ine P', d6.c g ≠ 0) → LieOverSamePlace d2.kp P P'
  opposite : ∀ (σ σ' : DworkFamily.St.Qb →+* Ql p) P P', Ind σ P → Ind σ' P' → LieOverSamePlace (d2.k ⊔ d6.M) P P' → (∃ x ∈ d2.k, σ x ≠ σ' x) →
    (LieOverSamePlace d2.k P d3.v1 → d8.w σ + d8.w σ' = 0) ∧
    (LieOverSamePlace d2.k P d3.v0 → d8.w σ + d8.w σ' = d4.κ ∨ (d8.w σ = -(d3.b * d4.κ : ℤ) ∧ d8.w σ' = d8.w σ))

end ArtinSoluble.L

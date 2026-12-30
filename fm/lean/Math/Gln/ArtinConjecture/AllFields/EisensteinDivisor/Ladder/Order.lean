import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.LagrangeIdempotents
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.FlagExistence
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.UnipotentConjugation
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.Splitting
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.FiniteGeneration
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.Existence
namespace ArtinAllFields.EisensteinLadder
open Gal IsLocalRing Polynomial
variable {n : ℕ} {R Ω D Γ : Type} [CommRing R] [Field Ω] [Group D] [Group Γ] {up : Bool}

theorem hasFlag_of_tri {D : Type} (t : Fin n → R) (y : D → Mat n R) (h : ∀ g, y g ∈ tri n R up) :
    HasFlag (fun g => Ot.of t (y g)) fun i g => y g (side up i) (side up i) := ArtinAllFieldsProofs.MatrixOrderBasic.hasFlag_tri t up y h

theorem exists_hasFlag [CharZero Ω] (ρ : D →* Mat n Ω) (δ : Fin (n + 1) → D →* Ω) (h : ∀ g, (ρ g).trace = ∑ i, δ i g)
    (h0 : ∃ g, Function.Injective fun i => δ i g) : ∃ π : Equiv.Perm (Fin (n + 1)), HasFlag ρ fun i => δ (π i) := ArtinAllFieldsProofs.MatrixOrderBasic.exists_hasFlag' ρ δ h h0

theorem HasFlag.eq_side {D : Type} (t : Fin n → Ω) (y : D → Mat n Ω) (h : Submodule.span Ω (Set.range y) = tri n Ω up)
    {π : Equiv.Perm (Fin (n + 1))} (H : HasFlag (fun g => Ot.of t (y g)) fun i g => y g (π i) (π i)) : π = side up := ArtinAllFieldsProofs.MatrixOrderBasic.eq_side' t y h H

theorem HasFlag.exists_uni [IsLocalRing R] [IsDomain R] {t : Fin n → R} (ht : ∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0)
    (x : D →* Ot t) (δ : Fin (n + 1) → D →* R) (H : HasFlag x fun i => δ (side up i))
    (hδ : ∀ i g, (Ot.of t).symm (x g) i i - δ i g ∈ maximalIdeal R)
    (h0 : ∃ g, Function.Injective fun i => residue R (δ i g)) :
    ∃ k, IsUni (!up) k ∧ ∀ g, ∃ y ∈ tri n R up, (∀ i, y i i = δ i g) ∧ x g * Ot.of t k = Ot.of t k * Ot.of t y := ArtinAllFieldsProofs.MatrixOrderBasic.exists_uni' ht x δ H hδ h0

theorem HasFlag.of_normal (ρ : D →* Mat n Ω) (δ : Fin (n + 1) → D →* Ω) (D' : Subgroup D) [D'.Normal] {p : ℕ}
    (hp : ∀ g, g ^ p ∈ D') (hΩ : ∀ z : Ω, z ^ p = 1 → z = 1) (H : HasFlag (fun g : D' => ρ g) fun i g => δ i g)
    (h0 : ∃ g ∈ D', (Function.Injective fun i => δ i g) ∧ (ρ g).charpoly = ∏ i, (X - C (δ i g))) :
    (HasFlag ρ fun i => δ i) ∧ ∀ g, (ρ g).charpoly = ∏ i, (X - C (δ i g)) := ArtinAllFieldsProofs.MatrixOrderBasic.of_normal' ρ δ D' hp hΩ H h0

structure IsOrder [IsLocalRing R] [Algebra R Ω] (ρ : Γ →* Mat n Ω) (T : Γ → R) (χ : Fin (n + 1) → Γ →* ResidueField R) :
    Prop where
  inj : Function.Injective (algebraMap R Ω)
  spans : Submodule.span Ω (Set.range ρ) = ⊤
  trace : ∀ g, (ρ g).trace = algebraMap R Ω (T g)
  res : ∀ g, residue R (T g) = ∑ i, χ i g
  split : ∃ (g : Γ) (δ : Fin (n + 1) → R), (Function.Injective fun i => χ i g) ∧ (∀ i, residue R (δ i) = χ i g) ∧
    (ρ g).charpoly = ∏ i, (X - C (algebraMap R Ω (δ i)))

variable [IsLocalRing R] [IsNoetherianRing R] [Algebra R Ω] {ρ : Γ →* Mat n Ω} {T : Γ → R}
  {χ : Fin (n + 1) → Γ →* ResidueField R}

theorem IsOrder.split_of_flag (h : IsOrder ρ T χ) (j : D →* Γ) (δ : Fin (n + 1) → D →* R)
    (hδ : ∀ i g, residue R (δ i g) = χ i (j g)) (H : HasFlag (fun g => ρ (j g)) fun i => δ (side up i))
    (h0 : ∃ g, Function.Injective fun i => χ i (j g)) {i k} (out : Out up i k) {b : Γ → ResidueField R}
    (hb : IsCoeff R ρ b) (he : IsExt (χ i) (χ k) b) : ∃ c, ∀ g, b (j g) = c * (χ i (j g) - χ k (j g)) := by
  obtain ⟨g₀, hg₀⟩ := h0
  refine ArtinAllFieldsProofs.MatrixOrderSplitting.split_core (ρ) (χ i) (χ k) b hb he (fun g => j g) (fun l g => δ (side up l) g) H
    (side up i) (side up k) ?_ (fun g => ?_) (fun g => ?_) g₀ ?_
  · cases up <;> simp [side, Out, Fin.rev_lt_rev] at out ⊢ <;> exact out
  · cases up <;> simp [side, hδ]
  · cases up <;> simp [side, hδ]
  · intro a c e
    simp only [hδ] at e
    exact (side up).injective (hg₀ e)

theorem IsOrder.fg_coeff (h : IsOrder ρ T χ) (A : Type) [CommRing A] [IsNoetherianRing A] [Algebra A R] (I : Ideal R)
    (hT : ∀ k : ℕ, (Submodule.span A (Set.range fun g => Ideal.Quotient.mk (I ^ k) (T g))).FG)
    {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {k : ℕ}
    (hM : ∀ a ∈ I ^ k, ∀ m : M, a • m = 0) {b : Γ → M} (hb : IsCoeff R ρ b) : (Submodule.span A (Set.range b)).FG :=
  ArtinAllFieldsProofs.MatrixOrderSplitting.fg_core ρ T h.inj h.spans h.trace A I hT hM hb

theorem IsOrder.exists_ot_representation_conj (h : IsOrder ρ T χ)
    (far : ∀ i k : Fin (n + 1), i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → ∀ b : Γ → ResidueField R, IsCoeff R ρ b →
      IsExt (χ i) (χ k) b → ∃ c, ∀ g, b g = c * (χ i g - χ k g))
    (adj : ∀ i k : Fin (n + 1), i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 → ∃ b₀ : Γ → ResidueField R, ∀ b : Γ → ResidueField R,
      IsCoeff R ρ b → IsExt (χ i) (χ k) b → ∃ a c, ∀ g, b g = a * b₀ g + c * (χ i g - χ k g)) :
    ∃ (t : Fin n → R) (x : Γ →* Ot t) (P : (Mat n Ω)ˣ), (∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0) ∧
      Submodule.span R (Set.range x) = ⊤ ∧ (∀ g i, residue R ((Ot.of t).symm (x g) i i) = χ i g) ∧
      ∀ g, (Ot.mat t (x g)).map (algebraMap R Ω) * P = P * ρ g :=
  ArtinAllFieldsProofs.MatrixOrderSplitting.exists_representation_in_order h.inj h.spans h.trace h.res h.split
    (fun i k hik b hb => far i k hik b hb.1 hb.2)
    (fun i k hik => (adj i k hik).imp fun b₀ hb₀ b hb => hb₀ b hb.1 hb.2)

end ArtinAllFields.EisensteinLadder

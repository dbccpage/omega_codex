import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.FiniteTestPoints

noncomputable section

open Classical

namespace PadicSections.G.RelationSpacesByTuples

variable {F Ω M : Type} [Field F] [Field Ω] [Algebra F Ω] [Zero M] {N : ℕ}

variable (F) in
def IdD (D : ℕ) (ψ : M → Fin N → Ω) : Set (MvPolynomial (Fin N) F) :=
  {G | G.IsHomogeneous D ∧ ∀ x, MvPolynomial.aeval (ψ x) G = 0}

theorem tuples (D : ℕ) (𝒥 : Set (Set (MvPolynomial (Fin N) F))) (h𝒥 : 𝒥.Finite) :
    ∃ (R : ℕ) (𝒮 : Set (Fin R → Fin N → Ω)), 𝒮.Finite ∧ ∀ ψ : M → Fin N → Ω, IdD F D ψ ∈ 𝒥 →
      ∃ Tp ∈ 𝒮, ∀ G : MvPolynomial (Fin N) F, G.IsHomogeneous D →
        ((∀ ρ, MvPolynomial.aeval (Tp ρ) G = 0) ↔ ∀ x, MvPolynomial.aeval (ψ x) G = 0) := by
  let ch : Set (MvPolynomial (Fin N) F) → M → Fin N → Ω := fun I =>
    if h : ∃ ψ : M → Fin N → Ω, IdD F D ψ = I then Classical.choose h else fun _ _ => 0
  let sI : Set (MvPolynomial (Fin N) F) → Finset M := fun I =>
    Classical.choose (PadicSections.G.FiniteTestPoints.pts (F := F) D (ch I))
  have hsI : ∀ I G, G.totalDegree ≤ D → (∀ x ∈ sI I, MvPolynomial.aeval (ch I x) G = 0) →
      ∀ x, MvPolynomial.aeval (ch I x) G = 0 := fun I =>
    Classical.choose_spec (PadicSections.G.FiniteTestPoints.pts (F := F) D (ch I))
  let R : ℕ := h𝒥.toFinset.sup fun I => (sI I).card
  let Tp : Set (MvPolynomial (Fin N) F) → Fin R → Fin N → Ω := fun I ρ =>
    if h : ρ.val < (sI I).card then ch I ((sI I).equivFin.symm ⟨ρ.val, h⟩) else ch I 0
  refine ⟨R, Tp '' 𝒥, h𝒥.image _, fun ψ hψ => ⟨Tp (IdD F D ψ), Set.mem_image_of_mem _ hψ, fun G hG => ?_⟩⟩
  have hex : ∃ ψ' : M → Fin N → Ω, IdD F D ψ' = IdD F D ψ := ⟨ψ, rfl⟩
  have hch : IdD F D (ch (IdD F D ψ)) = IdD F D ψ := by
    simp only [ch, dif_pos hex]
    exact Classical.choose_spec hex
  have key : (∀ x, MvPolynomial.aeval (ch (IdD F D ψ) x) G = 0) ↔ ∀ x, MvPolynomial.aeval (ψ x) G = 0 := by
    constructor
    · intro h0
      have : G ∈ IdD F D (ch (IdD F D ψ)) := ⟨hG, h0⟩
      rw [hch] at this
      exact this.2
    · intro h0
      have : G ∈ IdD F D ψ := ⟨hG, h0⟩
      rw [← hch] at this
      exact this.2
  rw [← key]
  constructor
  · intro hρ
    refine hsI _ G hG.totalDegree_le fun x hx => ?_
    have hcard : (sI (IdD F D ψ)).card ≤ R :=
      Finset.le_sup (f := fun I => (sI I).card) ((Set.Finite.mem_toFinset h𝒥).2 hψ)
    let e := (sI (IdD F D ψ)).equivFin ⟨x, hx⟩
    have h1 := hρ ⟨e.val, lt_of_lt_of_le e.isLt hcard⟩
    simp only [Tp, dif_pos e.isLt] at h1
    have h2 : (sI (IdD F D ψ)).equivFin.symm ⟨e.val, e.isLt⟩ = ⟨x, hx⟩ := by
      simp [e]
    rw [h2] at h1
    exact h1
  · intro h0 ρ
    simp only [Tp]
    split_ifs
    · exact h0 _
    · exact h0 _

end PadicSections.G.RelationSpacesByTuples

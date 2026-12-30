import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeights

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter Matrix Module Submodule Weights

variable {L : Type} [Field L] {p N N' : ℕ} [Fact p.Prime]

theorem exists_place_of_embedding [NumberField L] (j : L →+* PadicAlgCl p) :
    ∃ v : Place L, (p : 𝓞 L) ∈ v.asIdeal ∧ ∀ x ∈ v.asIdeal, ‖j x‖ < 1 := by
  let I : Ideal (𝓞 L) :=
    { carrier := {x | ‖j x‖ < 1}
      zero_mem' := by simp
      add_mem' {x y} hx hy := by
        simpa using (IsUltrametricDist.norm_add_le_max (j x) (j y)).trans_lt (max_lt hx hy)
      smul_mem' c x hx := by
        simpa using (mul_le_of_le_one_left (norm_nonneg (j x)) (Embedding.norm_le_one j c)).trans_lt hx }
  have hI (x) : x ∈ I ↔ ‖j x‖ < 1 := Iff.rfl
  have hp : (p : 𝓞 L) ∈ I := by simpa [hI] using Embedding.norm_prime_lt_one (ℓ := p)
  refine ⟨⟨I, ⟨I.ne_top_iff_one.2 (by simp [hI]), fun {x y} h => ?_⟩,
    I.ne_bot_iff.2 ⟨_, hp, NeZero.ne _⟩⟩, hp, fun _ => id⟩
  simp only [hI, map_mul, norm_mul] at h ⊢
  contrapose! h
  exact one_le_mul_of_one_le_of_one_le h.1 h.2

theorem exists_induces [NumberField L] (κ : AlgebraicClosure L →+* PadicAlgCl p) :
    ∃ v : Place L, (p : 𝓞 L) ∈ v.asIdeal ∧ Induces κ v :=
  exists_place_of_embedding (κ.comp (algebraMap L _))

theorem exists_isOver (K : Type) [Field K] [NumberField K] [NumberField L] [Algebra K L]
    (ι : AlgebraicClosure L →+* ℂ_[p]) : ∃ v : Place K, (p : 𝓞 K) ∈ v.asIdeal ∧ IsOver ι v := by
  obtain ⟨κ, rfl⟩ := Embedding.exists_factorization ι
  obtain ⟨v, hp, hv⟩ := exists_place_of_embedding (κ.comp (algebraMap K _))
  exact ⟨v, hp, fun x hx => by simpa using hv x hx⟩

namespace Parts

theorem exists_basis {k : Type} [Field k] (S : ℕ → Set (Fin N → k))
    (h : span k (S 0) ⊔ span k (S 1) = ⊤) : ∃ (b : Basis (Fin N) k (Fin N → k)) (w : Fin N → ℕ),
      (span k (S 1) ≠ ⊥ → ∃ i, w i = 1) ∧ ∀ i, w i ≤ 1 ∧ b i ∈ S (w i) := by
  by_cases h1 : span k (S 1) = ⊥
  · rw [h1, sup_bot_eq] at h
    let b := Basis.ofSpan h.ge
    exact ⟨b.reindex (b.indexEquiv (Pi.basisFun k _)), 0, fun h => (h h1).elim,
      fun i => ⟨zero_le_one, Basis.ofSpan_subset h.ge ⟨_, (b.reindex_apply _ i).symm⟩⟩⟩
  obtain ⟨I, _, b, w, ⟨i, hi⟩, hb⟩ := DualBasis.exists_basis S h h1
  let e := b.indexEquiv (Pi.basisFun k _)
  exact ⟨b.reindex e, w ∘ e.symm, fun _ => ⟨e i, by simpa using hi⟩, fun j => by simpa using hb _⟩

variable {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]} {ρ' : GaloisGroup L →ₜ* GL (Fin N') ℚ_[p]}
  {ι : AlgebraicClosure L →+* ℂ_[p]}

theorem hodgeTate_of_forms [NumberField L] (h : hodgeTateForms ρ ι 0 ⊔ hodgeTateForms ρ ι 1 = ⊤) :
    hodgeTatePart ρ ι 0 ⊔ hodgeTatePart ρ ι 1 = ⊤ := by
  obtain ⟨A, w, hw, hA⟩ := Semilinear.exists_matrix h
  rw [eq_top_iff, ← (linearIndependent_cols_iff_isUnit.2 A.isUnit).span_eq_top_of_card_eq_finrank'
    (by simp), span_le]
  rintro _ ⟨i, rfl⟩
  have : A.val.col i ∈ hodgeTatePart ρ ι (w i) := Semilinear.mem_hodgeTatePart <| hA.mono
    fun g hg => funext fun j => (congrFun₂ hg j i).trans ((mul_diagonal ..).trans (mul_comm _ _))
  obtain hi | hi := hw i
  · exact mem_sup_left (hi ▸ this)
  · exact mem_sup_right (hi ▸ this)

theorem map_hodgeTatePart_le {A : Matrix (Fin N') (Fin N) ℚ_[p]}
    (hA : ∀ σ, A * (ρ σ).val = (ρ' σ).val * A) (w : ℕ) :
    (hodgeTatePart ρ ι w).map (A.map (algebraMap _ ℂ_[p])).mulVecLin ≤ hodgeTatePart ρ' ι w := by
  refine (map_span_le ..).2 fun x hx => subset_span fun σ s hs hσ => ?_
  have : s ∘ (A.map (algebraMap _ ℂ_[p]) *ᵥ x) = A.map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ x) := by
    ext i
    simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, map_apply,
      Semilinear.apply_algebraMap hs]
  rw [mulVecLin_apply, this, ← mulVec_smul, ← hx σ s hs hσ]
  simp only [mulVec_mulVec, matrixOver, ← Matrix.map_mul, hA]

theorem hodgeTate_of_surjective {A : Matrix (Fin N') (Fin N) ℚ_[p]}
    (hs : Function.Surjective A.mulVec) (hA : ∀ σ, A * (ρ σ).val = (ρ' σ).val * A)
    (h : hodgeTatePart ρ ι 0 ⊔ hodgeTatePart ρ ι 1 = ⊤) :
    hodgeTatePart ρ' ι 0 ⊔ hodgeTatePart ρ' ι 1 = ⊤ := by
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.1 hs
  refine eq_top_mono (sup_le_sup (map_hodgeTatePart_le hA 0) (map_hodgeTatePart_le hA 1)) ?_
  rw [← Submodule.map_sup, h, Submodule.map_top, LinearMap.range_eq_top]
  exact mulVec_surjective_iff_exists_right_inverse.2
    ⟨B.map (algebraMap _ _), by rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]⟩

end Parts
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong

import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section fld

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem mem_gal_adj {x : Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {x}) ↔ g x = x := by
  unfold Gal
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, IntermediateField.adjoin_simple_le_iff,
    IntermediateField.mem_fixedField_iff]
  constructor
  · intro h; exact h g (Subgroup.mem_zpowers g)
  · intro h f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have : ∀ k : ℕ, (g ^ k) x = x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]
    rcases k with k | k
    · simpa using this k
    · have h1 := this (k + 1)
      rw [zpow_negSucc, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
      exact h1.symm

theorem mem_gal_adjoinField_iff {δ : Qb} {F : Fld} {g : G} : g ∈ Gal (kF δ F) ↔ g ∈ Gal F ∧ g δ = δ := by
  unfold kF Gal
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  exact and_congr Iff.rfl mem_gal_adj

theorem chi_one {δ : Qb} {g : G} (h : g δ = δ) : chi δ g = 1 := if_pos h

theorem chi_neg {δ : Qb} {g : G} (h : g δ ≠ δ) : chi δ g = -1 := if_neg h

theorem sq_rat {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) (g : G) : g δ = δ ∨ g δ = -δ := by
  have h1 : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hd, map_neg, map_ratCast]
  have : (g δ - δ) * (g δ + δ) = 0 := by ring_nf; rw [h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · left; exact sub_eq_zero.1 h
  · right; exact eq_neg_of_add_eq_zero_left h

theorem finiteDimensional_adjoinField {δ : Qb} {F : Fld} (hF : FiniteDimensional ℚ F) : FiniteDimensional ℚ (kF δ F) := by
  unfold kF
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  exact IntermediateField.finiteDimensional_sup _ _

theorem not_mem_tr {δ : Qb} {F : Fld} (hF : TR F) {d : ℚ} (hd0 : 0 < d) (hd : δ ^ 2 = -(d : Qb)) :
    δ ∉ F := by
  intro hδ
  obtain ⟨hfd, htr⟩ := hF
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  let φ : F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := F)).toRingHom
  have hr : NumberField.ComplexEmbedding.IsReal φ :=
    (NumberField.InfinitePlace.isReal_mk_iff (φ := φ)).1 (htr.isReal _)
  set z := φ ⟨δ, hδ⟩ with hz
  have h1 : z ^ 2 = -(d : ℂ) := by
    have : (⟨δ, hδ⟩ : F) ^ 2 = -((d : ℚ) : F) := Subtype.ext (by simpa using hd)
    rw [hz, ← map_pow, this, map_neg, map_ratCast]
  have h2 : (starRingEnd ℂ) z = z := by
    have := congrArg (fun f : F →+* ℂ => f ⟨δ, hδ⟩) hr
    simpa [NumberField.ComplexEmbedding.conjugate] using this
  have him : z.im = 0 := Complex.conj_eq_iff_im.1 h2
  have h3 := congrArg Complex.re h1
  simp only [pow_two, Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re, Complex.ratCast_re] at h3
  have : (0 : ℝ) ≤ z.re * z.re := mul_self_nonneg _
  have h4 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  linarith

theorem exists_move {δ : Qb} {F : Fld} (hδ : δ ∉ F) : ∃ c ∈ Gal F, c δ ≠ δ := by
  by_contra h
  push Not at h
  apply hδ
  rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  exact fun c => h c c.2

end fld
end ArtinGaloisProofs.LiftingIterationStep

import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
set_option autoImplicit false
open scoped Classical

namespace ArtinGaloisProofs.ShuffleImageUniqueness
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet

variable {x : LocalCorrespondence.LF} {n i : ℕ}

theorem not_both {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ}
    (hP : IsPair χ i A B) (hAp : Apart ϖ i A B) {c : x.Kˣ →* ℂˣ} {k : Fin i} {l : Fin (n - i)}
    (ha : Agree (A k) c) (hb : Agree (B l) c) : False := by
  have heq : ∀ z : x.K, z ≠ 0 → B l z = A k z := by
    intro z hz
    have h1 := ha (Units.mk0 z hz)
    have h2 := hb (Units.mk0 z hz)
    simp only [Units.val_mk0] at h1 h2
    rw [h2, h1]
  have hur : ∀ u : x.K, Valued.v u = 1 → B l u = 1 := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, map_zero] at hu; exact zero_ne_one hu
    rw [heq u hu0]
    exact hP.1 k u hu
  exact (hAp k l hur).1 (heq _ ϖ.ne_zero).symm

theorem image_eq {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ}
    (hP : IsPair χ i A B) (hAp : Apart ϖ i A B) {C : Fin n → (x.Kˣ →* ℂˣ)}
    {e : Fin i ⊕ Fin (n - i) ≃ Fin n} (he : IsConcatenationAlong C A B e) (j : Fin n) :
    j ∈ (Finset.univ.image fun k => e (.inl k)) ↔ ∃ k, Agree (A k) (C j) := by
  constructor
  · intro hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨k, he.1 k⟩
  · rintro ⟨k, hk⟩
    obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl k' => exact Finset.mem_image.2 ⟨k', Finset.mem_univ _, rfl⟩
    | inr l => exact (not_both hP hAp hk (he.2 l)).elim

end ArtinGaloisProofs.ShuffleImageUniqueness

theorem ArtinGalois.PrincipalSeriesJacquet.shuffleSummand_holds : ArtinGalois.PrincipalSeriesJacquet.ShuffleCountEqOne := by
  unfold ArtinGalois.PrincipalSeriesJacquet.ShuffleCountEqOne
  intro x n i c ϖ χ _ _ _ A B hP hAp C hC
  unfold ArtinGalois.PrincipalSeriesJacquet.ShuffleCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ?_⟩
  · rintro ⟨S, e, he, rfl⟩ ⟨T, e', he', rfl⟩
    apply Subtype.ext
    ext j
    exact (ArtinGaloisProofs.ShuffleImageUniqueness.image_eq hP hAp he j).trans (ArtinGaloisProofs.ShuffleImageUniqueness.image_eq hP hAp he' j).symm
  · obtain ⟨e, he⟩ := hC
    exact ⟨⟨_, e, he, rfl⟩⟩

theorem ArtinGalois.PrincipalSeriesJacquet.shuffleCountPos_holds : ArtinGalois.PrincipalSeriesJacquet.ShuffleCountPos := by
  unfold ArtinGalois.PrincipalSeriesJacquet.ShuffleCountPos
  intro x n i A B C hC
  unfold ArtinGalois.PrincipalSeriesJacquet.ShuffleCount
  obtain ⟨e, he⟩ := hC
  exact @Nat.card_pos _ ⟨⟨_, e, he, rfl⟩⟩ inferInstance

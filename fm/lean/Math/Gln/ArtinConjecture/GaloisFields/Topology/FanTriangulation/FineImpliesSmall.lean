import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.ComparableLengths
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem near_convex (X : Setup K N) (ε : ℝ) (x : X.H) : Convex ℝ {y | Near X ε x y} := by
  rintro y₁ ⟨s₁, hs₁, h₁⟩ y₂ ⟨s₂, hs₂, h₂⟩ a b ha hb hab
  have hS : 0 < a * s₁ + b * s₂ := by
    rcases ha.lt_or_eq with ha' | ha'
    · positivity
    · subst ha'; simp at hab; subst hab; simpa using hs₂
  refine ⟨a * s₁ + b * s₂, hS, fun σ => ?_⟩
  have ey : hm ((a • y₁ + b • y₂) σ) = (a : ℂ) • hm (y₁ σ) + (b : ℂ) • hm (y₂ σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_map_add, hermitianMatrix_map_smul, hermitianMatrix_map_smul]
  have hac : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hbc : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  constructor
  · have e : hm ((a • y₁ + b • y₂) σ) - (((1 - ε) * (a * s₁ + b * s₂) : ℝ) : ℂ) • hm (x σ) =
        (a : ℂ) • (hm (y₁ σ) - (((1 - ε) * s₁ : ℝ) : ℂ) • hm (x σ)) +
        (b : ℂ) • (hm (y₂ σ) - (((1 - ε) * s₂ : ℝ) : ℂ) • hm (x σ)) := by
      rw [ey]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [e]; exact ((h₁ σ).1.smul hac).add ((h₂ σ).1.smul hbc)
  · have e : (((1 + ε) * (a * s₁ + b * s₂) : ℝ) : ℂ) • hm (x σ) - hm ((a • y₁ + b • y₂) σ) =
        (a : ℂ) • ((((1 + ε) * s₁ : ℝ) : ℂ) • hm (x σ) - hm (y₁ σ)) +
        (b : ℂ) • ((((1 + ε) * s₂ : ℝ) : ℂ) • hm (x σ) - hm (y₂ σ)) := by
      rw [ey]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [e]; exact ((h₁ σ).2.smul hac).add ((h₂ σ).2.smul hbc)

theorem scaleFreeLength_near (X : Setup K N) {z z' : X.Z} (hz : z.2 = z'.2) (hx : z.1 ∈ X.cone)
    (h : Near X (1 / 4) z.1 z'.1) (v : Fin N → K) : X.scaleFreeLength z' v ≤ 5 / 3 * X.scaleFreeLength z v := by
  obtain ⟨s, hs, hh⟩ := h
  have := scaleFreeLength_le X hz (α := (1 - 1 / 4) * s) (β := (1 + 1 / 4) * s) (by positivity) (by positivity) hx
    (fun σ => (hh σ).1) (fun σ => (hh σ).2) v
  have e : (1 + 1 / 4) * s / ((1 - 1 / 4) * s) = 5 / 3 := by field_simp; ring
  rwa [e] at this

theorem lat_one (X : Setup K N) : ∃ v : Fin N → K, v ≠ 0 ∧ Setup.InLat (1 : FiniteAdelicGeneralLinear₂ K N) v := by
  refine ⟨Pi.single ⟨0, X.pos⟩ 1, fun h => one_ne_zero (congrFun h ⟨0, X.pos⟩ |>.trans (by simp)), ?_⟩
  intro w i
  simp only [map_one, inv_one, Units.val_one, one_mulVec]
  by_cases hi : i = ⟨0, X.pos⟩
  · subst hi; simp
  · simp [hi]

theorem fineSmall : FineSmall := by
  intro K _ _ N X _
  refine ⟨1 / 4, by norm_num, fun c hc σ hσ => ⟨fun i j v => ?_, fun e k hk => ?_⟩⟩
  · have h := scaleFreeLength_near X ((hσ.2.1 j i)) (hσ.1 j) (hσ.2.2 j i) v
    have h0 := scaleFreeLength_nonneg X (hσ.1 j) v
    linarith
  · set τ : Fin (Fintype.card X.ι - 1) → X.Z := fun a => σ (e ▸ k.succAbove a) with hτ
    rcases Nat.eq_zero_or_pos (Fintype.card X.ι - 1) with h0 | h0
    · obtain ⟨v, hv, hl⟩ := lat_one X
      refine ⟨1, fun z hz => ?_, v, hv, hl, fun y hy => ?_⟩
      · obtain ⟨a, -, -⟩ := Finset.mem_image.1 hz
        exact absurd a.2 (by omega)
      · have : (Finset.univ.image τ) = ∅ := by
          rw [Finset.image_eq_empty, Finset.univ_eq_empty_iff]
          exact ⟨fun a => absurd a.2 (by omega)⟩
        rw [this] at hy
        simp at hy
    · set i0 : Fin (Fintype.card X.ι - 1) := ⟨0, h0⟩
      have hshort : X.Short (c / 2) (τ i0) := by
        by_contra hn
        refine hk ⟨Pi.single i0 1, fun j => ?_, i0, by simp, ?_⟩
        · by_cases hj : j = i0 <;> simp [hj]
        · have : (∑ j, (Pi.single i0 (1 : ℝ) : Fin (Fintype.card X.ι - 1) → ℝ) j • (τ j).1) = (τ i0).1 := by
            simp [Pi.single_apply]
          rw [this]; exact hn
      obtain ⟨v, hv, hl, hlt⟩ := hshort
      have hcomp : ∀ a, (τ a).2 = (τ i0).2 := fun a => hσ.2.1 _ _
      refine ⟨(τ i0).2.out, fun z hz => ?_, v, hv, hl, fun y hy => ?_⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        rw [hcomp a, QuotientGroup.out_eq']
      · have hsub : (↑((Finset.univ.image τ).image Prod.fst) : Set X.H) ⊆ {y | Near X (1 / 4) (τ i0).1 y} := by
          intro p hp
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
          exact hσ.2.2 _ _
        have hy' := convexHull_min hsub (near_convex X _ _) hy
        have hb := scaleFreeLength_near X (z := τ i0) (z' := (y, (τ i0).2)) rfl (hσ.1 _) hy' v
        rw [QuotientGroup.out_eq']
        linarith

end ArtinGaloisProofs.FineTriangulationFan

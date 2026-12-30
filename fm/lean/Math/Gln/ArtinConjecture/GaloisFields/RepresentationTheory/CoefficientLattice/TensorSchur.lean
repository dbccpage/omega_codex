import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.BurnsideSymmetricFunctions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

variable {L : Type} [Field L] [IsAlgClosed L] {N : ℕ}

theorem span_rep {d : ℕ} (hd : 0 < d) (ξ : GL (Fin N) L →* Matrix (Fin d) (Fin d) L)
    (hirr : ∀ W : Submodule L (Fin d → L), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Submodule.span L (Set.range ξ) = ⊤ := by
  have : NeZero d := ⟨hd.ne'⟩
  have h := ArtinGaloisProofs.f7_71.burnside (L := L) (Q := Fin d → L) (Set.range fun g => Matrix.toLin' (ξ g))
    ⟨1, by show Matrix.toLin' (ξ 1) = 1; rw [map_one, Matrix.toLin'_one]; rfl⟩
    (by
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g * h, by show Matrix.toLin' (ξ (g * h)) = Matrix.toLin' (ξ g) * Matrix.toLin' (ξ h); rw [map_mul, Matrix.toLin'_mul]; rfl⟩)
    (fun W hW => hirr W fun g v hv => by
      have := hW _ ⟨g, rfl⟩ v hv
      simpa [Matrix.toLin'_apply] using this)
  rw [eq_top_iff]
  intro M _
  have hM : Matrix.toLin' M ∈ Submodule.span L (Set.range fun g => Matrix.toLin' (ξ g)) := h ▸ Submodule.mem_top
  have e : (Set.range fun g => Matrix.toLin' (ξ g)) = (Matrix.toLin' : Matrix (Fin d) (Fin d) L ≃ₗ[L] _) '' Set.range ξ := by
    rw [← Set.range_comp]; rfl
  rw [e, ← LinearEquiv.coe_coe, Submodule.span_image] at hM
  obtain ⟨M', hM', e'⟩ := hM
  rw [← Matrix.toLin'.injective e']
  exact hM'

variable {S : Type} [Fintype S] [DecidableEq S]

def kroneckerOfTransposes {d : S → ℕ} (M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) L) :
    Matrix (∀ s, Fin (d s)) (∀ s, Fin (d s)) L := Matrix.of fun a b => ∏ s, M s (b s) (a s)

theorem commute_kT_of_mem_span {d : S → ℕ} (ξ : ∀ s, GL (Fin N) L →* Matrix (Fin (d s)) (Fin (d s)) L)
    (B : Matrix (∀ s, Fin (d s)) (∀ s, Fin (d s)) L) (hB : ∀ x : S → GL (Fin N) L,
      B * kroneckerOfTransposes (fun s => ξ s (x s)) = kroneckerOfTransposes (fun s => ξ s (x s)) * B)
    (M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) L) (hM : ∀ s, M s ∈ Submodule.span L (Set.range (ξ s))) :
    B * kroneckerOfTransposes M = kroneckerOfTransposes M * B := by
  classical
  choose c hc using fun s => Finsupp.mem_span_range_iff_exists_finsupp.1 (hM s)
  have e : kroneckerOfTransposes M = ∑ f ∈ Fintype.piFinset (fun s => (c s).support),
      (∏ s, c s (f s)) • kroneckerOfTransposes (fun s => ξ s (f s)) := by
    ext a b
    simp only [kroneckerOfTransposes, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [← hc, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hB]

theorem kT_single_eq_single {d : S → ℕ} (i j : ∀ s, Fin (d s)) :
    kroneckerOfTransposes (fun s => (single (i s) (j s) (1 : L))) = single j i 1 := by
  ext a b
  simp only [kroneckerOfTransposes, Matrix.of_apply, Matrix.single_apply]
  by_cases h : j = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ s, ¬ (i s = b s ∧ j s = a s) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun s => (hc s).2, funext fun s => (hc s).1⟩
    obtain ⟨s, hs⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

theorem comm_scalar {d : S → ℕ} (hd : ∀ s, 0 < d s) (ξ : ∀ s, GL (Fin N) L →* Matrix (Fin (d s)) (Fin (d s)) L)
    (hirr : ∀ s, ∀ W : Submodule L (Fin (d s) → L), (∀ g, ∀ v ∈ W, ξ s g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (B : Matrix (∀ s, Fin (d s)) (∀ s, Fin (d s)) L) (hB : ∀ x : S → GL (Fin N) L,
      B * kroneckerOfTransposes (fun s => ξ s (x s)) = kroneckerOfTransposes (fun s => ξ s (x s)) * B) : ∃ c : L, B = c • 1 := by
  have hs : ∀ j i : ∀ s, Fin (d s), Commute (single j i (1 : L)) B := by
    intro j i
    have := commute_kT_of_mem_span ξ B hB (fun s => single (i s) (j s) 1) fun s => by
      rw [span_rep (hd s) (ξ s) (hirr s)]; exact Submodule.mem_top
    rw [kT_single_eq_single] at this
    exact this.symm
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := B) fun j i _ => hs j i
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

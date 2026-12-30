import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InvariantSeparatedNet
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]

lemma act_mul (act : G →* (E ≃L[ℝ] E)) (a b : G) (x : E) : act (a * b) x = act a (act b x) := by
  rw [map_mul]; rfl

lemma act_one (act : G →* (E ≃L[ℝ] E)) (x : E) : act 1 x = x := by
  rw [map_one]; rfl

lemma act_mem {Z : Set E} (act : G →* (E ≃L[ℝ] E)) (hZ : ∀ γ, (act γ : E → E) '' Z = Z)
    (γ : G) {x : E} (hx : x ∈ Z) : act γ x ∈ Z := by
  rw [← hZ γ]; exact Set.mem_image_of_mem _ hx

lemma sep_finite {Z K A : Set E} {d : E → E → ℝ} (hK : IsCompact K) (hKZ : K ⊆ Z)
    (hsym : ∀ x ∈ Z, ∀ y ∈ Z, d x y = d y x ∧ 0 ≤ d x y) (hdiag : ∀ x ∈ Z, d x x = 0)
    (htri : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, d x z ≤ d x y + d y z)
    (hcont : ContinuousOn (fun p : E × E => d p.1 p.2) (Z ×ˢ Z))
    (hA : A ⊆ K) (hsep : ∀ a ∈ A, ∀ b ∈ A, d a b < 1 → a = b) : A.Finite := by
  have hU : ∀ x (hx : x ∈ K), {y | d x y < 1 / 2} ∈ nhdsWithin x K := by
    intro x hx
    have hxZ : x ∈ Z := hKZ hx
    have hc : ContinuousOn (fun y => d x y) Z :=
      hcont.comp (f := fun y : E => (x, y)) (Continuous.continuousOn (by fun_prop)) (fun y hy => ⟨hxZ, hy⟩)
    have h1 : ContinuousWithinAt (fun y => d x y) Z x := hc x hxZ
    have h2 : ∀ᶠ y in nhdsWithin x Z, d x y < 1 / 2 := by
      apply h1.eventually (p := fun r => r < 1 / 2)
      show ∀ᶠ r in nhds (d x x), r < 1 / 2
      rw [hdiag x hxZ]; exact Iio_mem_nhds (by norm_num)
    exact nhdsWithin_mono x hKZ h2
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover' (fun x _ => {y | d x y < 1 / 2}) hU
  have hsub : A ⊆ ⋃ c ∈ t, A ∩ {y | d (c : E) y < 1 / 2} := by
    intro a ha
    have := ht (hA ha)
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, hac⟩ := this
    exact Set.mem_biUnion hc ⟨ha, hac⟩
  refine Set.Finite.subset (Set.Finite.biUnion t.finite_toSet fun c _ => ?_) hsub
  apply Set.Subsingleton.finite
  intro a ha b hb
  have hcZ : (c : E) ∈ Z := hKZ c.2
  have haZ : a ∈ Z := hKZ (hA ha.1)
  have hbZ : b ∈ Z := hKZ (hA hb.1)
  apply hsep a ha.1 b hb.1
  have h1 := htri a haZ c hcZ b hbZ
  have h2 := (hsym a haZ c hcZ).1
  have h3 : d c a < 1 / 2 := ha.2
  have h4 : d c b < 1 / 2 := hb.2
  linarith

end ArtinGaloisProofs.InvariantSeparatedNet

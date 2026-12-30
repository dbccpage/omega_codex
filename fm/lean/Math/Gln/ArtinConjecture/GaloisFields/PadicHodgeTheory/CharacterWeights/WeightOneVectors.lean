import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.LogarithmDecomposition
set_option autoImplicit false
open PadicHodge ArtinSoluble.P Filter Topology ArtinGalois.DualNumberPointsTangent
open scoped Classical
namespace ArtinGaloisProofs.CharacterWeightGaloisCosets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lamHom_eq {σ : Type} [Fintype σ] (π : Γ p → σ → ℤ_[p]) (lam : σ → Qp p) (g : Γ p) :
    lamHom π lam g = ∑ i, lam i * algebraMap ℚ_[p] (Qp p) (π g i) := rfl

theorem exD {f : ℕ} {σ : Type} [Fintype σ] (L : Layer p f σ) (w : L.W) :
    ∃ D : σ → Qp p, (∀ s, HasWt (lamHom (L.π w) D) s (if s ∈ L.G w then 1 else 0)) ∧
      ∀ w', w' ≠ w → ∀ g ∈ L.G w', lamHom (L.π w') D g = 0 := by
  have ho := (L.isExt w).1
  obtain ⟨μ, ch, fx, hw⟩ := lt_wt (L.G w) ho
  obtain ⟨d, l, a, hl, he⟩ := dec ho ch fx
  have := fun i => L.span (fun w' => if w' = w then l i else fun _ => 0) (fun w' => by
    by_cases h : w' = w
    · subst h; simpa using hl i
    · simp only [h, if_false]; exact ⟨fun _ _ _ _ => by simp, continuousOn_const⟩)
  choose c hc using this
  have key : ∀ w', ∀ g ∈ L.G w', lamHom (L.π w') (fun j => ∑ i, a i * algebraMap ℚ_[p] (Qp p) (c i j)) g =
      ∑ i, a i * algebraMap ℚ_[p] (Qp p) ((if w' = w then l i else fun _ => 0) g) := fun w' g hg => by
    rw [lamHom_eq]
    simp_rw [← hc _ w' g hg, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun j => ∑ i, a i * algebraMap ℚ_[p] (Qp p) (c i j), fun s => ?_, fun w' hw' g hg => ?_⟩
  · rw [← hw s]
    refine (ch.hasWt ho s).congr ((ClassFieldsTheory.LA.ev_open ho).mono fun g hg => ?_)
    rw [key w g hg, he g hg]
    simp
  · rw [key w' g hg]
    simp [hw']

end
end ArtinGaloisProofs.CharacterWeightGaloisCosets

import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.WhittakerKernelExpansion

theorem list_tsum {α β : Type} (l : List α) (c : α → ℂ) (f : α → β → ℂ) (hf : ∀ p ∈ l, Summable (f p)) :
    Summable (fun s => (l.map fun p => c p * f p s).sum) ∧
    (l.map fun p => c p * ∑' s, f p s).sum = ∑' s, (l.map fun p => c p * f p s).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h1 := hf p (by simp)
    obtain ⟨hs, he⟩ := ih fun q hq => hf q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(h1.mul_left (c p)).add hs, ?_⟩
    rw [he, Summable.tsum_add (h1.mul_left (c p)) hs, tsum_mul_left]

theorem finprod_split {ι : Type} (f : ι → ℂ) (a : ι) (hf : (Function.mulSupport f).Finite) :
    ∏ᶠ i, f i = f a * ∏ᶠ (i) (_ : i ≠ a), f i :=
  (mul_finprod_cond_ne a hf).symm

theorem finprod_ne_congr {ι : Type} (f g : ι → ℂ) (a : ι) (h : ∀ i, i ≠ a → f i = g i) :
    ∏ᶠ (i) (_ : i ≠ a), f i = ∏ᶠ (i) (_ : i ≠ a), g i :=
  finprod_congr fun i => finprod_congr fun hi => h i hi

end ArtinGaloisProofs.WhittakerKernelExpansion

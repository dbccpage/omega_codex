import Mathlib

namespace AbsoluteGrothendieck.W82.Ff
open Filter Topology
noncomputable section
set_option autoImplicit false

open Classical in
theorem sum_ite_mem_range_eq {n m : ℕ} {R : Type} [AddCommMonoid R] (ι : Fin m ↪ Fin n) (F : Fin n → R) :
    ∑ l, (if l ∈ Set.range ι then F l else 0) = ∑ j, F (ι j) := by
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun l => l ∈ Set.range ι) = Finset.univ.map ι := by
    ext l
    simp
  rw [e, Finset.sum_map]

open Classical in
theorem tendsto_weighted_sum_sub_sum_zero {n m : ℕ} {CC : Type} [NormedField CC] (ι : Fin m ↪ Fin n) (𝒰 : Filter ℕ) (θ : Fin n → CC)
    (w : ℕ → Fin n → CC) (a : ℕ → Fin n → CC)
    (hw : ∀ l, Tendsto (fun N => w N l) 𝒰 (𝓝 (if l ∈ Set.range ι then 1 else 0)))
    (ha : ∀ l, ∃ C : ℝ, ∀ᶠ N in 𝒰, ‖a N l‖ ≤ C) :
    Tendsto (fun N => ∑ l, θ l * (w N l * a N l) - ∑ j, θ (ι j) * a N (ι j)) 𝒰 (𝓝 0) := by
  have e : ∀ N, ∑ j, θ (ι j) * a N (ι j) =
      ∑ l, θ l * ((if l ∈ Set.range ι then 1 else 0) * a N l) := fun N => by
    rw [← sum_ite_mem_range_eq ι (fun l => θ l * a N l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have key : Tendsto (fun N => ∑ l, θ l * ((w N l - (if l ∈ Set.range ι then 1 else 0)) * a N l)) 𝒰
      (𝓝 (∑ _l : Fin n, (0 : CC))) := by
    refine tendsto_finsetSum _ fun l _ => ?_
    have h1 : Tendsto (fun N => w N l - (if l ∈ Set.range ι then 1 else 0)) 𝒰 (𝓝 0) := by
      simpa using (hw l).sub_const (if l ∈ Set.range ι then (1 : CC) else 0)
    obtain ⟨C, hC⟩ := ha l
    have h2 := h1.zero_mul_isBoundedUnder_le (g := fun N => a N l) ⟨C, hC⟩
    simpa using h2.const_mul (θ l)
  rw [Finset.sum_const_zero] at key
  refine key.congr fun N => ?_
  rw [e N, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

end
end AbsoluteGrothendieck.W82.Ff

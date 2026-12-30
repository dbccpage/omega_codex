import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.LineZeros

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [DecidableEq K]

theorem card_torsion_zeros_fibre_le (p : ℕ) (hp : p.Prime) {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) (hpr : ‖(p : K)‖ ≤ r) {d : ℕ}
    (f : (Fin d →₀ ℕ) → K) (ms : Fin d →₀ ℕ) (hf0 : f ms ≠ 0) (hfle : ∀ m : Fin d →₀ ℕ, ‖f m‖ ≤ ‖f ms‖)
    (e : Fin d → ℕ)
    (hW : ∀ m : Fin d →₀ ℕ, ‖f m‖ = ‖f ms‖ → m ≠ ms →
      ∑ i : Fin d, p ^ e i * ms i < ∑ i : Fin d, p ^ e i * m i)
    (i0 : Fin d) (Zf : Finset (Fin d → K)) (hZ1 : ∀ ζ ∈ Zf, ∀ i : Fin d, ‖ζ i - 1‖ ≤ r)
    (hZ0 : ∀ ζ ∈ Zf, ∀ i : Fin d, ζ i ≠ 0)
    (hZs : ∀ ζ ∈ Zf, HasSum (fun m : Fin d →₀ ℕ => f m * ∏ i : Fin d, (ζ i - 1) ^ m i) 0)
    (b : Fin d → K) (hb : ∀ i : Fin d, ‖b i - 1‖ ≤ r) :
    (Zf.filter (fun ζ : Fin d → K => (fun i : Fin d => ζ i * (ζ i0 ^ p ^ e i)⁻¹) = b)).card ≤
      ∑ i : Fin d, p ^ e i * ms i := by
  set F := Zf.filter (fun ζ : Fin d → K => (fun i : Fin d => ζ i * (ζ i0 ^ p ^ e i)⁻¹) = b) with hF
  have hline : ∀ ζ ∈ F, ∀ i : Fin d, ζ i = b i * ζ i0 ^ p ^ e i := by
    intro ζ hζ i
    obtain ⟨hζZ, hζb⟩ := Finset.mem_filter.mp hζ
    rw [← hζb]
    exact (inv_mul_cancel_right₀ (pow_ne_zero _ (hZ0 ζ hζZ i0)) (ζ i)).symm
  by_contra hlt
  rw [not_le] at hlt
  have hinj : Set.InjOn (fun ζ : Fin d → K => ζ i0 - 1) (F : Set (Fin d → K)) := by
    intro ζ hζ ζ' hζ' h
    have h0 : ζ i0 = ζ' i0 := sub_left_injective h
    funext i
    rw [hline ζ hζ i, hline ζ' hζ' i, h0]
  have hcard : (F.image fun ζ : Fin d → K => ζ i0 - 1).card = F.card := Finset.card_image_of_injOn hinj
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (s := F.image fun ζ : Fin d → K => ζ i0 - 1)
    (n := ∑ i : Fin d, p ^ e i * ms i + 1) (by rw [hcard]; omega)
  refine false_of_many_zeros_on_line p hp hr hr0 hr hpr f ms hf0 hfle e hW b hb T hTc ?_ ?_
  · intro t ht
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp (hTs ht)
    exact hZ1 ζ (Finset.mem_filter.mp hζ).1 i0
  · intro t ht
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp (hTs ht)
    have h1 : ∀ i : Fin d, b i * (1 + (ζ i0 - 1)) ^ p ^ e i - 1 = ζ i - 1 := by
      intro i; rw [add_sub_cancel, ← hline ζ hζ i]
    simp only [h1]
    exact hZs ζ (Finset.mem_filter.mp hζ).1

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros

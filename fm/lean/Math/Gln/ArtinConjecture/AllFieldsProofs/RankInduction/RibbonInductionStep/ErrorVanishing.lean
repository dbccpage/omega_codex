import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonErrorCalculus
open ArtinAllFields.EF

theorem err_eq_zero {O R U : Type} [CommRing O] [CommRing R] [CommRing U] [Algebra O R] [Algebra O U]
    {w : R} {I : ℕ → Ideal R} (f : R →ₐ[O] U) {G G' : ℕ → Ideal U} {Y : Ideal U} {W : U} {m : ℕ}
    (hG : IsRibbon W G Y) (hG' : IsRibbon W G' Y) (hm : G m = G' m) (m0 : 0 < m) (hw : f w = W)
    {r : R} {x z u' c a α β : U}
    (ht : f r - x ∈ G (m + 1)) (ht' : f r - x ∈ G' (m + 1))
    (hz : u' * x - W * z ∈ G (m + 1))
    (hz' : c * (u' * x - W * z) - a * u' * W ^ m ∈ G' (m + 1))
    (hY : a * β + c * α ∈ Y) (hc : c * β * u' ∉ Y)
    (hE : Err w I f G m r α β) : Err w I f G' m r 0 1 := by
  intro u s hx
  have e := hE u s hx
  simp only [Jet, map_sub, map_mul, hw] at e ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set X := f u * f r - W * f s with hX
  set Q := f u * z - u' * f s with hQ
  have hA : W * (β * Q - α * f u * u' * W ^ k) ∈ G (k + 1 + 1) := by
    have : W * (β * Q - α * f u * u' * W ^ k) =
        u' * (β * X - α * f u * W ^ (k + 1)) - (β * f u) * (u' * x - W * z) - (β * u' * f u) * (f r - x) := by
      simp only [hX, hQ]; ring
    rw [this]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ e) (Ideal.mul_mem_left _ _ hz)) (Ideal.mul_mem_left _ _ ht)
  have hB : W * (β * Q - α * f u * u' * W ^ k) ∈ G' (k + 1 + 1) :=
    (hG'.mul _ _).2 (hm ▸ (hG.mul _ _).1 hA)
  have hY' : W ^ (k + 1) * (f u * u' * (a * β + c * α)) ∈ G' (k + 1 + 1) := by
    have h1 : f u * u' * (a * β + c * α) ∈ G' 1 := by rw [hG'.one]; exact Ideal.mul_mem_left _ _ hY
    exact (hG'.pow_mul (k + 1) 1 _).2 h1
  have hC : (c * β * u') * X ∈ G' (k + 1 + 1) := by
    have : (c * β * u') * X = (β * f u) * (c * (u' * x - W * z) - a * u' * W ^ (k + 1)) + c * (W * (β * Q - α * f u * u' * W ^ k))
        + (c * β * u' * f u) * (f r - x) + W ^ (k + 1) * (f u * u' * (a * β + c * α)) := by
      simp only [hX, hQ]; ring
    rw [this]
    exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ hz') (Ideal.mul_mem_left _ _ hB)) (Ideal.mul_mem_left _ _ ht')) hY'
  have hD : X ∈ G' (k + 1 + 1) := hG'.cancel _ _ _ hc hC
  simpa using hD

end ArtinAllFieldsProofs.RibbonErrorCalculus

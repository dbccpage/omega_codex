import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.TranscendenceDegree

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open MvPolynomial

noncomputable section
variable {n : ℕ}

def chT {R : Type} [CommRing R] (k0 : Fin n) (z a : Fin n → R) : Fin n → R :=
  fun i => z k0 * a i - if i = k0 then ∑ l, a l * z l else 0

theorem T_perp {R : Type} [CommRing R] (k0 : Fin n) (z a : Fin n → R) : ∑ i, chT k0 z a i * z i = 0 := by
  simp only [chT, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_assoc, ← Finset.mul_sum]
  ring

theorem chT_inv_mul_self {R : Type} [Field R] {k0 : Fin n} {z t : Fin n → R} (hk : z k0 ≠ 0) (ht : ∑ i, t i * z i = 0) :
    chT k0 z (fun i => (z k0)⁻¹ * t i) = t := by
  funext i
  simp only [chT, mul_assoc, ← Finset.mul_sum, ht, mul_zero, ite_self, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]

variable {k : Type} [Field k]

theorem algHom_aeval_sum_elim {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S)
    (t w : Fin n → R) (t' w' : Fin n → S) (ht : ∀ i, φ (t i) = t' i) (hw : ∀ i, φ (w i) = w' i)
    (G : MvPolynomial (Fin n ⊕ Fin n) k) : φ (aeval (Sum.elim t w) G) = aeval (Sum.elim t' w') G := by
  have h2 := AlgHom.congr_fun (comp_aeval (Sum.elim t w) φ) G
  have e : (fun v => φ (Sum.elim t w v)) = Sum.elim t' w' := by
    funext v; cases v
    exacts [ht _, hw _]
  rw [AlgHom.comp_apply, e] at h2
  exact h2

theorem map_chT {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (k0 : Fin n)
    (z a : Fin n → R) (i : Fin n) : φ (chT k0 z a i) = chT k0 (fun j => φ (z j)) (fun j => φ (a j)) i := by
  simp only [chT, map_sub, map_mul]
  split_ifs <;> simp

theorem eq_zero_of_aeval_algebraMap_eq_zero [Infinite k] {Ω σ : Type} [Field Ω] [Algebra k Ω] (Q : MvPolynomial σ Ω)
    (h : ∀ a : σ → k, aeval (fun v => algebraMap k Ω (a v)) Q = 0) : Q = 0 := by
  refine funext_set (fun _ => Set.range (algebraMap k Ω))
    (fun _ => Set.infinite_range_of_injective (algebraMap k Ω).injective) fun x hx => ?_
  choose a ha using fun v => hx v trivial
  have := h a
  simp only [ha] at this
  rw [map_zero]; exact this

theorem aeval_sum_elim_eq_zero_of_specialization [Infinite k] {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
    {G : MvPolynomial (Fin n ⊕ Fin n) k} {D : ℕ} (hG : G.IsHomogeneous D) {y : Fin n → Ω} {y' : Fin n → Ω'}
    (hz : ∀ t w : Fin n → Ω, ∑ i, t i * y i = 0 → ∑ i, w i * y i = 0 → aeval (Sum.elim t w) G = 0)
    (H : ∀ (d : ℕ) (g : MvPolynomial (Fin n) k), g.IsHomogeneous d → aeval y g = 0 → aeval y' g = 0)
    (hy' : y' ≠ 0) (t w : Fin n → Ω') (ht : ∑ i, t i * y' i = 0) (hw : ∑ i, w i * y' i = 0) :
    aeval (Sum.elim t w) G = 0 := by
  obtain ⟨k0, hk⟩ := Function.ne_iff.mp hy'
  have hhom : ∀ (a : Fin n → k) (i : Fin n),
      (chT k0 X (fun j => C (a j)) i : MvPolynomial (Fin n) k).IsHomogeneous 1 := by
    intro a i
    refine IsHomogeneous.sub ?_ ?_
    · rw [mul_comm]; exact isHomogeneous_C_mul_X _ _
    · split_ifs
      · exact IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
  have h1 : ∀ a b : Fin n → k, aeval (Sum.elim (chT k0 y' fun j => algebraMap k Ω' (a j))
      (chT k0 y' fun j => algebraMap k Ω' (b j))) G = 0 := by
    intro a b
    have := H _ _ (hG.aeval (Sum.elim (chT k0 X fun j => C (a j)) (chT k0 X fun j => C (b j)))
      (by rintro (i | i); exacts [hhom a i, hhom b i])) (by
        rw [algHom_aeval_sum_elim _ _ _ _ _ (map_chT _ k0 _ _) (map_chT _ k0 _ _)]
        simp only [aeval_X]
        exact hz _ _ (T_perp _ _ _) (T_perp _ _ _))
    rw [algHom_aeval_sum_elim _ _ _ _ _ (map_chT _ k0 _ _) (map_chT _ k0 _ _)] at this
    simpa only [aeval_X, aeval_C] using this
  let Q : MvPolynomial (Fin n ⊕ Fin n) Ω' := aeval (Sum.elim (chT k0 (fun j => C (y' j)) fun j => X (Sum.inl j))
    (chT k0 (fun j => C (y' j)) fun j => X (Sum.inr j))) G
  have hQ : ∀ x : Fin n ⊕ Fin n → Ω', aeval x Q =
      aeval (Sum.elim (chT k0 y' fun j => x (Sum.inl j)) (chT k0 y' fun j => x (Sum.inr j))) G := by
    intro x
    have := algHom_aeval_sum_elim ((aeval (R := Ω') x).restrictScalars k) _ _ _ _
      (map_chT _ k0 (fun j => C (y' j)) fun j => X (Sum.inl j))
      (map_chT _ k0 (fun j => C (y' j)) fun j => X (Sum.inr j)) G
    simpa only [AlgHom.restrictScalars_apply, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using this
  have hQ0 : Q = 0 := eq_zero_of_aeval_algebraMap_eq_zero (k := k) Q fun a => (hQ _).trans (h1 _ _)
  have := hQ (Sum.elim (fun i => (y' k0)⁻¹ * t i) fun i => (y' k0)⁻¹ * w i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  rw [chT_inv_mul_self hk ht, chT_inv_mul_self hk hw, hQ0, map_zero] at this
  exact this.symm

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms

import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.HullInequalityStatement
set_option autoImplicit false

namespace ArtinAllFieldsLemmas.KostantHullInequality

theorem abel : ∀ (n : ℕ) (a d : Fin (n+1) → ℤ), Antitone a →
    (∀ m : Fin (n+1), 0 ≤ ∑ k ∈ Finset.Iic m, d k) →
    a (Fin.last n) * ∑ k, d k ≤ ∑ k, a k * d k := by
  intro n
  induction n with
  | zero => intro a d _ _; simp
  | succ n ih =>
    intro a d ha hd
    have e : ∀ m : Fin (n+1), ∑ k ∈ Finset.Iic m.castSucc, d k
        = ∑ k ∈ Finset.Iic m, d k.castSucc := by
      intro m
      rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map]
      rfl
    have h1 := ih (fun k => a k.castSucc) (fun k => d k.castSucc)
      (fun i j h => ha (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun m => by simpa [e] using hd m.castSucc)
    have h2 := hd (Fin.last n).castSucc
    rw [e, show Finset.Iic (Fin.last n) = Finset.univ from by ext x; simp [Fin.le_last]] at h2
    have h3 : a (Fin.last (n+1)) ≤ a (Fin.last n).castSucc := ha (Fin.le_last _)
    rw [Fin.sum_univ_castSucc (f := d), Fin.sum_univ_castSucc (f := fun k => a k * d k)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) h2]

end ArtinAllFieldsLemmas.KostantHullInequality

theorem ArtinAllFieldsProofs.P3_11.kosHull_holds : ArtinAllFieldsProofs.P3_11.KosHull := by
  intro n lam ν h ξ σ hξ
  rcases n with _ | n
  · simp
  · obtain ⟨hp, ht⟩ := h σ
    have h0 := ArtinAllFieldsLemmas.KostantHullInequality.abel n (ξ ∘ σ) (fun k => lam k - ν (σ k)) hξ
      (fun m => by rw [Finset.sum_sub_distrib]; exact sub_nonneg.mpr (hp m))
    simp only [Finset.sum_sub_distrib, Function.comp_apply, mul_sub, ht, sub_self] at h0
    rw [← Equiv.sum_comp σ (fun k => ξ k * ν k)]
    linarith

import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open Polynomial

variable {R : Type} [CommRing R] {c : R[X]} {a b : R[X]} {I J : Ideal R}

def VanishingModuloIdeal (c : R[X]) (I : Ideal R) : Ideal R[X] := Ideal.span {c} ⊔ I.map C

theorem VanishingModuloIdeal.dvd (h : c ∣ a) (I : Ideal R) : a ∈ VanishingModuloIdeal c I := Ideal.mem_sup_left (Ideal.mem_span_singleton.2 h)
theorem VanishingModuloIdeal.C_mul {r : R} (h : r ∈ I) (a : R[X]) : C r * a ∈ VanishingModuloIdeal c I :=
  Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h))
theorem VanishingModuloIdeal.mono (h : I ≤ J) : VanishingModuloIdeal c I ≤ VanishingModuloIdeal c J := sup_le_sup_left (Ideal.map_mono h) _
theorem VanishingModuloIdeal.mul (ha : a ∈ VanishingModuloIdeal c I) (hb : b ∈ VanishingModuloIdeal c J) : a * b ∈ VanishingModuloIdeal c (I * J) := by
  have : VanishingModuloIdeal c I * VanishingModuloIdeal c J ≤ VanishingModuloIdeal c (I * J) := by
    rw [VanishingModuloIdeal, VanishingModuloIdeal, VanishingModuloIdeal, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← Ideal.map_mul]
    exact sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left))
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)
  exact this (Ideal.mul_mem_mul ha hb)

theorem VanishingModuloIdeal.coeff (hc : c.Monic) (h : a ∈ VanishingModuloIdeal c I) (hd : a.degree < c.degree) (i : ℕ) : a.coeff i ∈ I := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hx
  rcases subsingleton_or_nontrivial (R ⧸ I) with s | s
  · exact Ideal.Quotient.eq_zero_iff_mem.1 (Subsingleton.elim _ _)
  let π := Ideal.Quotient.mk I
  have hy0 : y.map π = 0 := by
    ext j
    rw [coeff_map, coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_C_iff.1 hy j)
  have e : (c * q + y).map π = c.map π * q.map π := by simp [hy0]
  have z : (c * q + y).map π = 0 := by
    have dd : c.map π ∣ (c * q + y).map π := e ▸ dvd_mul_right _ _
    have := (modByMonic_eq_zero_iff_dvd (hc.map π)).2 dd
    rwa [(modByMonic_eq_self_iff (hc.map π)).2 (by rw [hc.degree_map]; exact degree_map_le.trans_lt hd)] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, z, coeff_zero]

theorem VanishingModuloIdeal.basis {n : ℕ} (hc : c.Monic) (hn : c.natDegree = n + 1) {η : Fin (n + 1) → R}
    (h : ∑ i : Fin (n + 1), C (η i) * (X - 1) ^ (i : ℕ) ∈ VanishingModuloIdeal c I) (i : Fin (n + 1)) : η i ∈ I := by
  rcases subsingleton_or_nontrivial R with s | s
  · rw [Subsingleton.elim (η i) 0]; exact I.zero_mem
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j : Fin (n + 1), C (η j) * (X : R[X]) ^ (j : ℕ) := ⟨_, rfl⟩
  have e : ∑ j : Fin (n + 1), C (η j) * (X - 1) ^ (j : ℕ) = G.comp (X - 1) := by simp [hG, sum_comp]
  have d : (G.comp (X - 1)).degree < c.degree := by
    have h1 : (X - 1 : R[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
    have h2 : G.natDegree ≤ n := by
      rw [hG]
      exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [degree_eq_natDegree hc.ne_zero, hn]
    refine degree_le_natDegree.trans_lt ?_
    have := (natDegree_comp_le (p := G) (q := X - 1))
    rw [h1, mul_one] at this
    exact_mod_cast Nat.lt_succ_of_le (this.trans h2)
  rw [e] at h
  have k : (G.comp (X - 1)).map (Ideal.Quotient.mk I) = 0 := Polynomial.ext fun j => by
    rw [coeff_map, coeff_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (VanishingModuloIdeal.coeff hc h d j)
  have k' : G.map (Ideal.Quotient.mk I) = 0 := by
    have := congrArg (fun f => f.comp (X + 1)) k
    simpa [map_comp, comp_assoc] using this
  have := congrArg (fun f => f.coeff i.1) k'
  simpa [hG, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj, Ideal.Quotient.eq_zero_iff_mem] using this

theorem cancel_X (h0 : IsUnit (c.coeff 0)) (h : c ∣ X * a) : c ∣ a := by
  obtain ⟨r, hr⟩ := h0.exists_left_inv
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (show (c - C (c.coeff 0)).coeff 0 = 0 by simp)
  have : C r * C (c.coeff 0) = 1 := by rw [← C_mul, hr, C_1]
  have e : a = C r * a * c - C r * q * (X * a) := by linear_combination (-(a * this)) - C r * a * hq
  rw [e]
  exact dvd_sub (dvd_mul_left _ _) (h.mul_left _)

end ArtinAllFieldsProofs.YRes2
end

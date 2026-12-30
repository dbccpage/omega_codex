import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.ValuationEstimates

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

section Interp

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

def integralElementsSubring : Subring N where
  carrier := {z | 0 ≤ v z}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb => le_addValuation_add v ha hb
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ v (a * b); simpa using add_le_addValuation_mul_withTop v ha hb
  neg_mem' := fun {a} ha => by show 0 ≤ v (-a); rw [v.map_neg]; exact ha

theorem nodal_coeff {ι : Type*} (t : Finset ι) (xs : ι → N)
    (h : ∀ k ∈ t, 0 ≤ v (xs k)) (i : ℕ) : 0 ≤ v ((Lagrange.nodal t xs).coeff i) := by
  have hl : Lagrange.nodal t xs ∈ Polynomial.lifts (integralElementsSubring v).subtype := by
    rw [Lagrange.nodal]
    refine Subsemiring.prod_mem _ (fun k hk => ?_)
    rw [Polynomial.mem_lifts]
    exact ⟨X - C ⟨xs k, h k hk⟩, by simp⟩
  obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hl i
  rw [← hy]; exact y.2

theorem addValuation_coeff_bound_of_interpolation (K : Subfield N) (p : ℕ) (xs : ℕ → N)
    (hinj : Set.InjOn xs (Finset.range p : Set ℕ))
    (F : K[X]) (hFm : F.Monic) (hFd : F.natDegree = p)
    (hroot : ∀ j ∈ Finset.range p, aeval (xs j) F = 0)
    (hint : ∀ j ∈ Finset.range p, 0 ≤ v (xs j))
    (x : N) (σ : ℕ → (N ≃ₐ[K] N)) (hσ : ∀ j ∈ Finset.range p, σ j x = xs j)
    (hv : ∀ (τ : N ≃ₐ[K] N) z, v (τ z) = v z) (c1 : N)
    (hc1 : ∀ j ∈ Finset.range p,
      0 ≤ v (c1 * (eval (xs j) (derivative (F.map (algebraMap K N))))⁻¹))
    (g : K[X]) (hg : g.degree < p) (hgv : 0 ≤ v (aeval x g)) (i : ℕ) :
    0 ≤ v (c1 * algebraMap K N (g.coeff i)) := by
  classical
  set s := Finset.range p with hs
  set Fh := F.map (algebraMap K N) with hFh
  have hFh_monic : Fh.Monic := hFm.map _
  have hFh_deg : Fh.natDegree = p := by rw [hFh, natDegree_map]; exact hFd
  have hnodal : Lagrange.nodal s xs = Fh := by
    apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := s) (v := xs) hinj
    · have h1 : (Lagrange.nodal s xs).degree = p := by
        rw [Lagrange.degree_nodal, hs, Finset.card_range]
      have h2 : Fh.degree = p := by rw [degree_eq_natDegree hFh_monic.ne_zero, hFh_deg]
      rw [hs, Finset.card_range, ← h1]
      exact degree_sub_lt (by rw [h1, h2]) Lagrange.nodal_monic.ne_zero
        (by rw [Lagrange.nodal_monic.leadingCoeff, hFh_monic.leadingCoeff])
    · intro j hj
      rw [Lagrange.eval_nodal_at_node hj, hFh, eval_map_algebraMap, hroot j hj]
  set gh := g.map (algebraMap K N) with hgh_def
  have hgh : gh.degree < s.card := by
    rw [hs, Finset.card_range, hgh_def, degree_map]; exact hg
  have hI := Lagrange.eq_interpolate hinj hgh
  have hcoeff : algebraMap K N (g.coeff i) = gh.coeff i := (coeff_map _ _).symm
  rw [hcoeff, hI, Lagrange.interpolate_apply, finsetSum_coeff, Finset.mul_sum]
  apply le_addValuation_sum
  intro j hj
  rw [coeff_C_mul, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj, coeff_C_mul,
    ← Lagrange.nodal_erase_eq_nodal_div hj, Lagrange.nodalWeight_eq_eval_derivative_nodal hj,
    hnodal]
  have e1 : 0 ≤ v (eval (xs j) gh) := by
    have ha : aeval (σ j x) g = σ j (aeval x g) := aeval_algHom_apply (σ j).toAlgHom x g
    rw [hgh_def, eval_map_algebraMap, ← hσ j hj, ha, hv]; exact hgv
  have e2 := hc1 j hj
  have e3 := nodal_coeff v (s.erase j) xs
    (fun k hk => hint k (Finset.mem_of_mem_erase hk)) i
  have e : c1 * (eval (xs j) gh * ((eval (xs j) (derivative Fh))⁻¹ *
      (Lagrange.nodal (s.erase j) xs).coeff i)) =
      eval (xs j) gh * ((c1 * (eval (xs j) (derivative Fh))⁻¹) *
      (Lagrange.nodal (s.erase j) xs).coeff i) := by ring
  rw [e]
  have := add_le_addValuation_mul_withTop v e1 (add_le_addValuation_mul_withTop v e2 e3)
  simpa using this

end Interp

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂

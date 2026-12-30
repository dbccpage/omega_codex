import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.FiniteFlatCover

namespace ArthurParameters.Tower

open RamanujanBound Variety Average Polynomial Finset Function

noncomputable section

variable {k : Type} [Field k] {P : Variety k}

class Symmetric {B : P.Params} (R : Roots B) : Prop where
  out (i) : ∃ s : Finset (Fin R.s), i ∈ s ∧ ∀ n, (∏ j ∈ s, (X + C (MvPolynomial.X j))).coeff n ∈ Algebra.adjoin k (.range R.sym)

open Stage Cover

theorem symmetric_sym (B : P.Params) {s : ℕ} (e : Fin s ≃ B.τ) (i) :
    ∃ s : Finset (Fin s), i ∈ s ∧ ∀ n, (∏ j ∈ s, (X + C (MvPolynomial.X j))).coeff n ∈ Algebra.adjoin k (.range (sym B e)) := by
  classical
  refine ⟨(blk B (B.block (e i))).map e.symm.toEmbedding, by simp, fun n => ?_⟩
  have (T : Finset B.τ) : ∏ u ∈ T, (X + C (MvPolynomial.X (R := k) (e.symm u))) = (∏ u ∈ T, lin ![1, MvPolynomial.X (R := k) (e.symm u)]).reverse := by
    induction T using Finset.induction with
    | empty => exact (reverse_C 1).symm
    | insert u T h ih =>
      rw [prod_insert h, prod_insert h, reverse_mul_of_domain, ih]
      congr 1
      have : lin ![1, MvPolynomial.X (R := k) (e.symm u)] = C (MvPolynomial.X (e.symm u)) * X + C 1 := by simp [lin, add_comm]
      rw [this, reverse_add_C, reverse_mul_X]; simp [add_comm]
  simp only [prod_map, Equiv.toEmbedding_apply]
  rw [this, coeff_reverse]
  generalize revAt _ n = d
  obtain rfl | ⟨v, eq, rfl⟩ | l := idx_cases B (B.block (e i)) d
  · simp [coeff_zero_prod, lin]
  · exact eq ▸ Algebra.subset_adjoin ⟨v, rfl⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_twistedLinearizations ..).trans_lt l)]; exact zero_mem _

open Classical in
theorem exists_symmetric (B : P.Params) [P.Projective] [Infinite k] : ∃ R : Roots B, Symmetric R :=
  let e := (Fintype.equivFin B.τ).symm
  let first (v) := if rep B v = v then B.lead (B.block v) else 1
  ⟨{Q := Q B
    π := π B
    affine := ⟨(irr_eq B).ge.trans Ideal.le_radical⟩
    flat := flat B
    polarises := polarises B
    s := _
    L i := line B (e i)
    e
    deg_eq v := ((finsum_comp_equiv e (f := fun u => ∑ᶠ _ : B.block u = B.block v, degree B u)).trans
      ((finsum_cond_eq_sum_of_cond_iff (degree B) fun _ => (mem_blk B).symm).trans (sum_degree B v))).symm
    sym := sym B e
    independent := independent_of_integral e (isIntegral_X B e)
    constantCoeff v := by simpa [lin, coeff_one] using (coeff_sym B e (.id k) 0 (fun _ => ![1, 0]) (by simp) v).symm
    generic_iff w := (Family.horizontal_lines fun i => line B (e i)).symm.trans (horizontal_iff B e w)
    lead_eq v := (π_lead B v).trans ((finprod_comp_equiv e (f := fun u => ∏ᶠ _ : B.block u = B.block v, x B u 0)).trans
      (finprod_cond_eq_prod_of_cond_iff (x B · 0) fun _ => (mem_blk B).symm)).symm
    retract := retract B
    retract_deg := retract_deg B
    first i := first (e i)
    first_mem i := by
      simp only [line, retract_degree, first]
      split_ifs
      exacts [B.lead_mem _, P.one_mem]
    first_dvd i := by simp only [first]; split_ifs <;> simp
    degrees := by rw [← degrees B, ← e.surjective.range_comp (degree B)]; rfl
    generate := top_unique fun a _ => mem_of_x B (fun a => Subring.subset_closure (.inl ⟨a, rfl⟩))
      (fun v σ => Subring.subset_closure (.inr ⟨(e.symm v, σ), by simp [line]⟩)) a
    lift φ a h := by
      have lead (v) : ∏ u ∈ blk B (B.block v), φ (first u) = φ (B.lead (B.block v)) := by rw [← map_prod, prod_rep]
      obtain ⟨ψ, c, eq⟩ := exists_lift B φ (fun u => ![φ (first u), a (e.symm u) * φ (first u)]) fun v => Polynomial.ext fun d => by
        rw [coeff_map]
        obtain rfl | ⟨u, eq, rfl⟩ | l := idx_cases B (B.block v) d
        · simp [coeff_zero_prod, lin, form_zero, lead]
        · rw [← eq, form_idx, h, ← lead, coeff_sym B e (φ.comp (algebraMap k _)) a _ fun _ => rfl]; rfl
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_form B).trans_lt l), coeff_eq_zero_of_natDegree_lt ((natDegree_twistedLinearizations ..).trans_lt l), map_zero]
      exact ⟨ψ, RingHom.congr_fun c, by simp [line, eq]⟩ }, ⟨symmetric_sym B e⟩⟩

end

end ArthurParameters.Tower

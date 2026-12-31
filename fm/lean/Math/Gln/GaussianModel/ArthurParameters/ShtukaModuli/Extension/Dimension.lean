import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.ValuationCentres
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective]
  {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
open MvPolynomial

set_option backward.isDefEq.respectTransparency true in
theorem le_trdeg {d} (r : Fin (d + 1) → R) (h : ∀ (p : MvPolynomial _ k) (n : ℕ), p.IsHomogeneous n → p.aeval r = 0 → p = 0) : d ≤ Algebra.trdeg k R := by
  have key {p : MvPolynomial _ k} {n} (h : p.IsHomogeneous n) : p.aeval (fun i => Polynomial.C (r i) * .X) = .C (p.aeval r) * .X ^ n := by
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, p, q, add_mul]
    | monomial e c h =>
      simp [aeval_monomial, ← h, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum_fintype, mul_assoc]
  have : AlgebraicIndependent k fun i => Polynomial.C (r i) * .X := algebraicIndependent_iff.2 fun p z => by
    rw [← p.sum_homogeneousComponent] at z ⊢
    refine Finset.sum_eq_zero fun n m => h _ n (homogeneousComponent_isHomogeneous n p) ?_
    simpa only [map_sum, key (homogeneousComponent_isHomogeneous _ p), Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, m,
      ite_true, Polynomial.coeff_zero] using congr(($z).coeff n)
  simpa [← trdeg_add_eq k R (A := Polynomial R)] using this.cardinalMk_le_trdeg

theorem Param.dim_le (φ : Param X R) : φ.generic.dim ≤ Algebra.trdeg k R := by
  obtain ⟨S, -, -, onto⟩ := (X.cut φ.generic.ideal).exists_noether
  let ψ : (X.cut φ.generic.ideal).A →ₐ[k] R := Ideal.Quotient.liftₐ _ φ.eval (le_of_forms (J := RingHom.ker φ.eval) fun s => (φ.mem_generic s.mem).1)
  rw [← dim_cut_point]
  refine le_trdeg (fun i => ψ (S.val i)) fun p n h z => ?_
  have mem : p ∈ (space k _).deg (n : ℤ) := fun e ne => by simp [← h ne, Finsupp.weight_apply]
  obtain ⟨a, d, e : _ = p.aeval S.val⟩ := S.map.map_mem mem
  rw [← comp_aeval_apply, ← e] at z
  have : IsDomain (space k (Fin ((X.cut φ.generic.ideal).dim + 1))).A := inferInstanceAs (IsDomain (MvPolynomial _ k))
  refine (space k _).generic_eq_bot.le (S.map.pt_generic onto ▸ (S.map.mem_pt mem).2 ?_)
  rw [show S.map.ring p = 0 from e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ((φ.mem_generic d).2 z))]; exact zero_mem _

end ArthurParameters.Carrier.Extend

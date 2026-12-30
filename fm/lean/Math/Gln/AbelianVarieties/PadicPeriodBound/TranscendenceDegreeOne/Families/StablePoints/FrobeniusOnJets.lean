import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.HurwitzSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.OnCover

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Mq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LU Lf
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open JetModuleSystems.UltrafilterModuleSystem hiding X
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem isUnit_hermite_interpolation_matrix {K : Type} [Field K] (w : K) {N p s : ℕ} (e : N = p * s) (h : ∀ a < s, ∀ b < s, (a : K) = b → a = b) :
    IsUnit (Matrix.of fun y z : Fin N => ((z : ℕ).choose (y % p) : K) * (w + (y / p : ℕ)) ^ (z - y % p : ℕ)) := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun u z => ?_)
  let f : Polynomial K := ∑ i, .monomial i.1 (u i)
  have d : ∏ a ∈ Finset.range s, (.X - .C (w + a : K)) ^ p ∣ f := Finset.prod_dvd_of_coprime
    (fun a m b m' n => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun q => n (h a (by simpa using m) b (by simpa using m') (add_left_cancel q))).isUnit).pow) fun a m => by
      refine Polynomial.X_sub_C_pow_dvd_iff.2 (Polynomial.X_pow_dvd_iff.2 fun r l => ?_)
      have m := Finset.mem_range.1 m
      have := congrFun z ⟨r + p * a, by nlinarith⟩
      simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l),
        Nat.div_eq_of_lt l, zero_add] at this
      rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff]
      simp only [f, map_sum, Polynomial.hasseDeriv_monomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
      exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have z : f = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt d (by
    rw [Polynomial.degree_prod, Finset.sum_congr rfl fun a _ => show _ = (p : WithBot ℕ) by rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]]
    simp only [f, ← Polynomial.C_mul_X_pow_eq_monomial]
    exact (Polynomial.degree_sum_fin_lt u).trans_eq (by simp [e, mul_comm]))
  ext i
  simpa [f, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · i.1) z
section
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
theorem isUnit_pi_kronecker {N : V → ℕ} {t : ∀ v, Matrix (Fin (N v)) (Fin (N v)) R} (h : ∀ v, IsUnit (t v)) : IsUnit (Matrix.of fun y z : ExponentBox₅ N => ∏ v, t v (y v) (z v)) :=
  .of_mul_eq_one (Matrix.of fun y z => ∏ v, (t v)⁻¹ (y v) (z v)) (by
    ext y z
    simp only [mul_apply, of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun v u => t v (y v) u * (t v)⁻¹ u (z v)]
    simp only [← mul_apply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h _)), one_apply, Finset.prod_boole, funext_iff]
    simp)
theorem co_sh (w : V → R) (x : V → ℕ) (s : V →₀ ℕ) : (∏ u, (C (w u) + X u) ^ x u : MvPolynomial V R).coeff s = ∏ u, ((x u).choose (s u) : R) * w u ^ (x u - s u) := by
  have := congrArg (eval w) (sh_mon (k := R) (Finsupp.equivFunOnFinite.symm x) s)
  rw [← coeff_map, Vl.sh, aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)] at this
  simpa [add_comm, Finset.prod_mul_distrib] using this
def itw {S ν ν' : Type} [CommRing S] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] (A : S →+* Matrix ν' ν' R) (B : S →+* Matrix ν ν R) (m : Matrix ν' ν R) : Subring S where
  carrier := {x | A x * m = m * B x}
  mul_mem' a b := by rw [Set.mem_setOf_eq, map_mul, map_mul, Matrix.mul_assoc, b, ← Matrix.mul_assoc, a, Matrix.mul_assoc]
  one_mem' := by simp
  add_mem' a b := by rw [Set.mem_setOf_eq, map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  zero_mem' := by simp
  neg_mem' a := by rw [Set.mem_setOf_eq, map_neg, map_neg, Matrix.neg_mul, Matrix.mul_neg, a]
theorem mem_intertwiner_comp_iff {S ν ν' : Type} [CommRing S] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {A : S →+* Matrix ν' ν' R} {B : S →+* Matrix ν ν R} {m φ x} :
    x ∈ itw (A.comp φ) B m ↔ A (φ x) * m = m * B x := .rfl
theorem jet_X_pow_intertwines {e e' : V → ℕ} {N : ℕ} (h : ∀ v, e' v = e v * N) (u) : Vl.J R e' (X u ^ N) * Vl.bw R (fun _ => N) e' e = Vl.bw R (fun _ => N) e' e * Vl.J R e (X u) := by
  rw [blockMatrix_mul_jet_eq_expand h, AlgHom.comp_apply, Vl.ex, aeval_X]
end
variable {n : ℕ} {Ax R : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] {p p' a : Ax → ℕ} {o o' : Fin n → ℕ}
theorem jetMatrix_coe_polynomial (P : MvPolynomial (Fin n) R) : jm o (P : PS n R) = Vl.J R o P := by
  ext y x; rw [J_apply, jm, ← coeff_coe, coe_mul, coe_monomial]
theorem jetMulMatrix_C (r : R) : jm o (.C r) = r • 1 := by rw [← coe_C, jetMatrix_coe_polynomial, algHom_C, Algebra.algebraMap_eq_smul_one]
theorem jetMatrix_eq_zero_of_vanishing {L} {F : PS n R} (h : Van L F) (l : ∀ i, o i = L) : jm o F = 0 := by
  ext y x; rw [jm, MvPowerSeries.coeff_mul_monomial]
  split_ifs; exacts [by rw [h _ fun i => (Nat.sub_le _ _).trans_lt (l i ▸ (y i).2), zero_mul]; rfl, rfl]
theorem jetRepresentation_C (F : PS n R) : jetMatrixRepresentation p o (C F) = oneKronecker _ (jm o F) := by
  change via (jH o) (Vl.J _ p (C F)) = _
  rw [algHom_C, Algebra.algebraMap_eq_smul_one, via_smul]; rfl
theorem jetRepresentation_X (u d) : jetMatrixRepresentation (R := R) p o (X u ^ d) = Vl.J R p (X u ^ d) ⊗ₖ 1 := by
  ext y x
  have := congrFun₂ (cutOrCyclicModule_map (e := p) (MvPowerSeries.C (σ := Fin n) (R := R)) false (X u ^ d)) y.1 x.1
  rw [map_pow (MvPolynomial.map _), map_X] at this
  exact (congrArg (jm o · y.2 x.2) this.symm).trans (by rw [map_apply, jetMulMatrix_C]; rfl)
theorem jetMatrix_frobenius_intertwines {N L : ℕ} (φ : PS n R →+* PS n R) (f : ∀ x, φ x = x ^ N) (r : ∀ x : R, x ^ N = x) (l : ∀ i, o i = L) (h : ∀ i, o' i = o i * N) (F) :
    jm o' (φ F) * Vl.bw R (fun _ => N) o' o = Vl.bw R (fun _ => N) o' o * jm o F := by
  obtain ⟨P, -, v, -⟩ := (series_vanishing_holds n L R F).2 0
  have a : pat 0 P ∈ itw ((jH o').comp φ) (jH o) (Vl.bw R (fun _ => N) o' o) := by
    clear v
    induction P using MvPolynomial.induction_on with
    | C x =>
      rw [algHom_C]; change jm _ (φ (.C x)) * _ = _ * jm _ (.C x)
      rw [f, ← map_pow, r, jetMulMatrix_C, jetMulMatrix_C]; simp
    | add _ _ x y => rw [map_add]; exact add_mem x y
    | mul_X _ i x =>
      rw [map_mul]; refine mul_mem x ?_
      rw [pat, aeval_X, Pi.zero_apply, map_zero, zero_add]; change jm _ (φ _) * _ = _ * jm _ _
      rw [f, ← coe_X, ← coe_pow, jetMatrix_coe_polynomial, jetMatrix_coe_polynomial, jet_X_pow_intertwines h]
  have b : pat 0 P - F ∈ itw ((jH o').comp φ) (jH o) (Vl.bw R (fun _ => N) o' o) := by
    rw [mem_intertwiner_comp_iff, show jH o _ = 0 from jetMatrix_eq_zero_of_vanishing v l, show jH o' (φ _) = 0 from (Ideal.span_le (I := RingHom.ker ((jH o').comp φ))).2 ?_ ((series_vanishing_holds n L R _).1.1 v),
      Matrix.zero_mul, Matrix.mul_zero]
    rintro _ ⟨i, rfl⟩
    exact jetMatrix_eq_zero_of_vanishing (L := L * N) ((series_vanishing_holds n _ R _).1.2 (Ideal.subset_span ⟨i, (pow_mul _ _ _).trans (f _).symm⟩)) fun i => l i ▸ h i
  have := sub_mem a b
  rwa [sub_sub_cancel] at this
theorem frobenius_mem_intertwiner_jetRep {N L : ℕ} (φ : PS n R →+* PS n R) (f : ∀ x, φ x = x ^ N) (ψ : Aj Ax n R →+* Aj Ax n R) (f' : ∀ x, ψ x = x ^ N) (r : ∀ x : R, x ^ N = x) (l : ∀ i, o i = L)
    (h : ∀ i, o' i = o i * N) (h' : ∀ u, p' u = p u * N) (x) : x ∈ itw ((jetMatrixRepresentation p' o').comp ψ) (jetMatrixRepresentation p o) (Vl.bw R (fun _ => N) p' p ⊗ₖ Vl.bw R (fun _ => N) o' o) := by
  induction x using MvPolynomial.induction_on with
  | C F =>
    rw [mem_intertwiner_comp_iff, f', ← map_pow, ← f, jetRepresentation_C, jetRepresentation_C, ← mul_kronecker_mul, ← mul_kronecker_mul, jetMatrix_frobenius_intertwines φ f r l h, Matrix.one_mul, Matrix.mul_one]
  | add _ _ x y => exact add_mem x y
  | mul_X _ u x =>
    refine mul_mem x ?_
    rw [mem_intertwiner_comp_iff, f', jetRepresentation_X, ← pow_one (X u : Aj Ax n R), jetRepresentation_X, ← mul_kronecker_mul, ← mul_kronecker_mul, jet_X_pow_intertwines h', Matrix.one_mul, Matrix.mul_one, pow_one]
abbrev GridJetAlgebra (Ax : Type) (n : ℕ) (R : Type) [CommRing R] := (Ax → ℕ) → Aj Ax n R
variable (p o a) in
def ch : GridJetAlgebra Ax n R →+* Matrix ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) R :=
  (blockDiagonalRingHom _ _ _).comp (Pi.ringHom fun s => (jetMatrixRepresentation p o).comp (Pi.evalRingHom (fun _ : Ax → ℕ => Aj Ax n R) (s ·)))
theorem gridJetMatrix_apply (t : GridJetAlgebra Ax n R) (y x) : ch p a o t y x = if y.2 = x.2 then jetMatrixRepresentation p o (t (y.2 ·)) y.1 x.1 else 0 := rfl
theorem jetRep_apply_zero_eq_coeff {z : ExponentBox₅ p × ExponentBox₅ o} (h : mon z.1 = 0 ∧ mon z.2 = 0) (t : Aj Ax n R) (y) : jetMatrixRepresentation p o t y z = MvPowerSeries.coeff (mon y.2) (t.coeff (mon y.1)) := by
  change MvPowerSeries.coeff _ ((t * monomial (mon z.1) 1).coeff _ * .monomial (mon z.2) 1) = _
  rw [h.1, h.2]; simp
theorem her {F : Type} [Field F] (y : Fin n → F) (w : Ax → PS n F) {e : Ax → ℕ} (h : ∀ u, e u = p u * a u) (d : ∀ u, ∀ s < a u, ∀ s' < a u, (s : F) = s' → s = s')
    {z : ExponentBox₅ p × ExponentBox₅ o} (hz : mon z.1 = 0 ∧ mon z.2 = 0) {I : Type} [Fintype I] [DecidableEq I] (g : I → ExponentBox₅ e × ExponentBox₅ o) (hg : g.Injective) {t : Matrix ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) I F}
    (ht : ∀ x i, t x i = jetMatrixRepresentation p o (C (∏ v, (.C (y v) + .X v) ^ ((g i).2 v : ℕ)) * ∏ u, (C (w u + (x.2 u : ℕ)) + X u) ^ ((g i).1 u : ℕ)) x.1 z) : ∃ s : Matrix I ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) F, s * t = (1 : Matrix I I F) := by
  have N := isUnit_pi_kronecker (R := PS n F) (N := e) (t := fun u => .of fun b c => ((c : ℕ).choose (b % p u) : PS n F) * (w u + (b / p u : ℕ)) ^ (c - b % p u : ℕ)) fun u => by
    rw [isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
    convert isUnit_hermite_interpolation_matrix (MvPowerSeries.constantCoeff (w u)) (h u) (d u); ext; simp
  obtain ⟨M, M'⟩ := ((N.map (blockMatrixHom (jH o) _)).mul (isUnit_one.kronecker (isUnit_pi_kronecker (N := o) fun i => isUnit_hermite_interpolation_matrix (y i) (mul_one (o i)).symm (by omega)))).exists_left_inv
  let f : ExponentBox₅ e × ExponentBox₅ o → (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a := fun x => ((fun u => ⟨x.1 u % p u, Nat.mod_lt _ (z.1 u).pos⟩, x.2), fun u => ⟨x.1 u / p u, Nat.div_lt_of_lt_mul (h u ▸ (x.1 u).2)⟩)
  refine ⟨(mx F g)ᵀ * M * (mx F f)ᵀ, (Matrix.mul_assoc _ _ _).trans ((Matrix.mul_assoc _ _ _).trans (Eq.trans (congrArg _ ?_) (transpose_indexMatrix_mul_self hg)))⟩
  rw [← Matrix.one_mul (mx F g), ← M', Matrix.mul_assoc]
  congr 1
  ext x i
  rw [Vl.mul_functionMatrix, show ((mx F f)ᵀ * t) x i = t (f x) i by simp [Matrix.mul_apply, mx], ht, jetRep_apply_zero_eq_coeff hz, coeff_C_mul, co_sh, mul_comm, cut_ser o, Matrix.mul_apply, sum_prod_type,
    Finset.sum_eq_single (g i).1 (fun _ _ m => by simp [one_apply_ne m]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => congrArg₂ _ rfl ?_
  have := co_sh y (fun v => (g i).2 v) (mon b)
  rw [← coeff_coe, ← coeToMvPowerSeries.ringHom_apply, map_prod] at this
  simp only [map_pow, map_add, coeToMvPowerSeries.ringHom_apply, coe_C, coe_X] at this
  rw [this]; simp [Nat.mod_eq_of_lt, Nat.div_eq_of_lt, JetModuleSystems.mon]

end TranscendenceDegreeOne.E.Mq

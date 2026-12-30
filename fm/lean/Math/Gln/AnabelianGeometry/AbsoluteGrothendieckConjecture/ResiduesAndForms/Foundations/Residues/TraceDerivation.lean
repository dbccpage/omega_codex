import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ExactForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Char

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem char_der_smul {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (c : RatFunc k) (z : F) :
    D (c • z) = c • D z + ratDeriv c • z := by
  rw [Algebra.smul_def, Derivation.leibniz, hD]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem char_repr_der {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc k) F) (z : F) (i : ι) :
    b.repr (D z) i = ratDeriv (b.repr z i) + ∑ l, b.repr (D (b l)) i * b.repr z l := by
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [char_der_smul hD, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => mul_comm _ _)

theorem char_trace_der {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (y : F) :
    Algebra.trace (RatFunc k) F (D y) = ratDeriv (Algebra.trace (RatFunc k) F y) := by
  let b := Module.finBasis (RatFunc k) F
  apply (algebraMap (RatFunc k) F).injective
  rw [← hD, Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  suffices key : ∑ i, b.repr (D y * b i) i = ∑ i, ratDeriv (b.repr (y * b i) i) by
    simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
    rw [key, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hD _).symm
  have h1 : ∀ i, b.repr (D y * b i) i = b.repr (D (y * b i)) i - b.repr (y * D (b i)) i := by
    intro i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.add_apply, mul_comm (b i)]
    ring
  have h2 : ∀ i, b.repr (y * D (b i)) i = ∑ l, b.repr (D (b i)) l * b.repr (y * b l) i := by
    intro i
    conv_lhs => rw [← b.sum_repr (D (b i))]
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h4 : ∀ i, b.repr (D y * b i) i = ratDeriv (b.repr (y * b i) i) +
      (∑ l, b.repr (D (b l)) i * b.repr (y * b i) l) -
      ∑ l, b.repr (D (b i)) l * b.repr (y * b l) i := by
    intro i
    rw [h1, char_repr_der hD b, h2]
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun i l => b.repr (D (b i)) l * b.repr (y * b l) i)]
  ring

theorem extendsRatFuncDeriv_dx_of_exists (h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D) : ExtendsRatFuncDeriv (dx k F) := by
  unfold dx
  rw [dif_pos h]
  exact h.choose_spec

theorem trace_dx_eq_ratDeriv_trace (h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D) (y : F) :
    Algebra.trace (RatFunc k) F (dx k F y) = ratDeriv (Algebra.trace (RatFunc k) F y) :=
  char_trace_der (extendsRatFuncDeriv_dx_of_exists h) y

def char_IntAt (A : ValuationSubring (RatFunc k)) (z : F) : Prop :=
  ∀ W : ValuationSubring F, (∀ a ∈ A, algebraMap (RatFunc k) F a ∈ W) → z ∈ W

variable {A : ValuationSubring (RatFunc k)}

theorem char_intAt_alg {a : RatFunc k} (ha : a ∈ A) :
    char_IntAt A (algebraMap (RatFunc k) F a) := fun _ hW => hW a ha

theorem char_intAt_add {x y : F} (hx : char_IntAt A x) (hy : char_IntAt A y) :
    char_IntAt A (x + y) := fun W hW => add_mem (hx W hW) (hy W hW)

theorem char_intAt_sub {x y : F} (hx : char_IntAt A x) (hy : char_IntAt A y) :
    char_IntAt A (x - y) := fun W hW => sub_mem (hx W hW) (hy W hW)

theorem char_intAt_mul {x y : F} (hx : char_IntAt A x) (hy : char_IntAt A y) :
    char_IntAt A (x * y) := fun W hW => mul_mem (hx W hW) (hy W hW)

theorem char_intAt_smul {a : RatFunc k} (ha : a ∈ A) {x : F} (hx : char_IntAt A x) :
    char_IntAt A (a • x) := by
  rw [Algebra.smul_def]; exact char_intAt_mul (char_intAt_alg ha) hx

theorem char_intAt_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, char_IntAt A (f i)) :
    char_IntAt A (∑ i ∈ s, f i) := fun W hW => sum_mem fun i hi => h i hi W hW

theorem char_mem_of_monic (W : ValuationSubring F) (m : F[X]) (hm : m.Monic)
    (hc : ∀ n, m.coeff n ∈ W) {w : F} (hw : m.eval w = 0) : w ∈ W := by
  have hc' : (m.coeffs : Set F) ⊆ W.toSubring := by
    intro c hc0
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc0
    exact hc n
  have hint : IsIntegral W w := by
    refine ⟨m.toSubring W.toSubring hc', (Polynomial.monic_toSubring _ _ _).mpr hm, ?_⟩
    have h1 := Polynomial.map_toSubring m W.toSubring hc'
    have h2 : Polynomial.eval₂ (RingHom.id F) w
        ((m.toSubring W.toSubring hc').map W.toSubring.subtype) = 0 := by
      rw [h1]; exact hw
    rw [Polynomial.eval₂_map] at h2
    exact h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem char_clear {ι : Type*} [Fintype ι] (c : ι → RatFunc k) :
    ∃ s ∈ A, s ≠ 0 ∧ ∀ i, s * c i ∈ A := by
  suffices H : ∀ S : Finset ι, ∃ s ∈ A, s ≠ 0 ∧ ∀ i ∈ S, s * c i ∈ A by
    obtain ⟨s, hs, hs0, h⟩ := H Finset.univ
    exact ⟨s, hs, hs0, fun i => h i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S _ ih =>
    obtain ⟨s, hs, hs0, h⟩ := ih
    by_cases ha : s * c a ∈ A
    · refine ⟨s, hs, hs0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · exact h i hi
    · have hinv : (s * c a)⁻¹ ∈ A := (A.mem_or_inv_mem (s * c a)).resolve_left ha
      have hne : s * c a ≠ 0 := fun h0 => ha (h0 ▸ A.zero_mem)
      refine ⟨s * (s * c a)⁻¹, mul_mem hs hinv, mul_ne_zero hs0 (inv_ne_zero hne),
        fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [mul_assoc, mul_comm _ (c i), ← mul_assoc, mul_inv_cancel₀ hne]; exact A.one_mem
      · rw [mul_comm s, mul_assoc]; exact mul_mem hinv (h i hi)

theorem char_intAt_scale (z : F) :
    ∃ s ∈ A, s ≠ 0 ∧ char_IntAt A (algebraMap (RatFunc k) F s * z) := by
  set p := minpoly (RatFunc k) z
  have hz : IsIntegral (RatFunc k) z := Algebra.IsIntegral.isIntegral z
  have hpm : p.Monic := minpoly.monic hz
  obtain ⟨s, hs, hs0, hc⟩ := char_clear (A := A) (fun j : Fin p.natDegree => p.coeff j)
  refine ⟨s, hs, hs0, fun W hW => ?_⟩
  have hroot := Polynomial.scaleRoots_aeval_eq_zero (A := F) (minpoly.aeval (RatFunc k) z) (r := s)
  refine char_mem_of_monic W ((p.scaleRoots s).map (algebraMap (RatFunc k) F))
    (((Polynomial.monic_scaleRoots_iff s).mpr hpm).map _) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy n p.natDegree with hn | hn | hn
    · obtain ⟨e, he⟩ : ∃ e, p.natDegree - n = e + 1 := ⟨p.natDegree - n - 1, by omega⟩
      rw [he, pow_succ, ← mul_assoc, mul_comm (p.coeff n), mul_assoc, map_mul]
      refine mul_mem (hW _ (A.pow_mem hs e)) ?_
      rw [mul_comm]
      exact hW _ (hc ⟨n, hn⟩)
    · rw [hn, ← Polynomial.leadingCoeff, hpm.leadingCoeff, Nat.sub_self, pow_zero, mul_one,
        map_one]
      exact W.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul, map_zero]
      exact W.zero_mem
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hroot

theorem char_trace_mem {h : F} (hh : char_IntAt A h) : Algebra.trace (RatFunc k) F h ∈ A := by
  let _ : Algebra A F := ((algebraMap (RatFunc k) F).comp A.subtype).toAlgebra
  have _ : IsScalarTower A (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A h := by
    by_contra hni
    have hnot : h ∉ (integralClosure A F).toSubring := hni
    obtain ⟨W, hRW, hW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
    apply hW
    apply hh W
    intro a ha
    exact hRW (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have htr : IsIntegral A (Algebra.trace (RatFunc k) F h) := Algebra.isIntegral_trace hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  rw [← hy]
  exact y.2

theorem char_der_bdd (hδ : ∀ a ∈ A, ratDeriv a ∈ A) {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) :
    ∃ s ∈ A, s ≠ 0 ∧ ∀ z : F, char_IntAt A z → char_IntAt A (s • D z) := by
  let b0 := Module.finBasis (RatFunc k) F
  choose σ hσA hσ0 hσI using fun i => char_intAt_scale (A := A) (b0 i)
  let b := b0.unitsSMul (fun i => Units.mk0 (σ i) (hσ0 i))
  have hb : ∀ i, char_IntAt A (b i) := by
    intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, Algebra.smul_def]
    exact hσI i
  have hB := traceForm_nondegenerate (RatFunc k) F
  let c := (Algebra.traceForm (RatFunc k) F).dualBasis hB b
  obtain ⟨s1, hs1, hs10, hs1c⟩ := char_clear (A := A) (fun ij : _ × _ => b.repr (c ij.1) ij.2)
  have hcoord : ∀ z, char_IntAt A z → ∀ j, b.repr (s1 • z) j ∈ A := by
    intro z hz j
    have hz' : z = ∑ i, (c.repr z i) • c i := (c.sum_repr z).symm
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hz', map_sum, Finsupp.finsetSum_apply,
      Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearMap.BilinForm.dualBasis_repr_apply,
      Algebra.traceForm_apply, mul_left_comm]
    exact mul_mem (char_trace_mem (char_intAt_mul hz (hb i))) (hs1c (i, j))
  obtain ⟨t, ht, ht0, htC⟩ := char_clear (A := A) (fun ij : _ × _ => b.repr (D (b ij.2)) ij.1)
  have hlat : ∀ w, (∀ j, b.repr w j ∈ A) → char_IntAt A (t • D w) := by
    intro w hw
    rw [← b.sum_repr (t • D w)]
    refine char_intAt_sum _ _ fun i _ => char_intAt_smul ?_ (hb i)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, char_repr_der hD b, mul_add, Finset.mul_sum]
    refine add_mem (mul_mem ht (hδ _ (hw i))) (sum_mem fun l _ => ?_)
    rw [← mul_assoc]
    exact mul_mem (htC (i, l)) (hw l)
  refine ⟨t * s1, mul_mem ht hs1, mul_ne_zero ht0 hs10, fun z hz => ?_⟩
  have h1 := hlat (s1 • z) (hcoord z hz)
  have e : (t * s1) • D z = t • D (s1 • z) - (t * ratDeriv s1) • z := by
    rw [char_der_smul hD s1 z, smul_add, mul_smul, mul_smul]
    abel
  rw [e]
  exact char_intAt_sub h1 (char_intAt_smul (mul_mem ht (hδ _ hs1)) hz)

theorem intAt_mul_derivation_of_approx_idempotent (hδ : ∀ a ∈ A, ratDeriv a ∈ A) {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D)
    {π : RatFunc k} (hπ : π ∈ A) (hπ0 : π ≠ 0)
    (hpow : ∀ h : F, ∃ M : ℕ, char_IntAt A (algebraMap (RatFunc k) F π ^ M * h)) (g : F) :
    ∃ N : ℕ, ∀ e : F, 1 - 2 * e ≠ 0 →
      char_IntAt A ((algebraMap (RatFunc k) F π ^ N)⁻¹ * (e * (1 - e))) →
      char_IntAt A (1 - 2 * e)⁻¹ → char_IntAt A (g * D e) := by
  obtain ⟨s, hs, hs0, hsD⟩ := char_der_bdd hδ hD
  have hS0 : algebraMap (RatFunc k) F s ≠ 0 := (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hs0
  have hP0 : algebraMap (RatFunc k) F π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hπ0
  obtain ⟨M, hM⟩ := hpow ((algebraMap (RatFunc k) F s)⁻¹ * g)
  refine ⟨M + 1, fun e he2 hz hu => ?_⟩
  set P := algebraMap (RatFunc k) F π with hPdef
  set S := algebraMap (RatFunc k) F s with hSdef
  set z := (P ^ (M + 1))⁻¹ * (e * (1 - e)) with hzdef
  have hez : e * (1 - e) = P ^ (M + 1) * z := by
    rw [hzdef, mul_inv_cancel_left₀ (pow_ne_zero _ hP0)]
  have hDe : D e = (1 - 2 * e)⁻¹ * D (e * (1 - e)) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hDz : D (P ^ (M + 1) * z) = P ^ M * (P * D z + ((M + 1 : ℕ) : F) * z * D P) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel, smul_eq_mul]
    ring
  have key : g * D e = (1 - 2 * e)⁻¹ * (P ^ M * (S⁻¹ * g)) *
      (P * (s • D z) + ((M + 1 : ℕ) : F) * z * (S * D P)) := by
    rw [hDe, hez, hDz, Algebra.smul_def, ← hSdef]
    field_simp
  have hSP : char_IntAt A (S * D P) := by
    rw [hPdef, hD, hSdef, ← map_mul]
    exact char_intAt_alg (mul_mem hs (hδ π hπ))
  have hnat : char_IntAt A (((M + 1 : ℕ) : F)) := fun W _ => natCast_mem W _
  rw [key]
  exact char_intAt_mul (char_intAt_mul hu hM)
    (char_intAt_add (char_intAt_mul (char_intAt_alg hπ) (hsD z hz))
      (char_intAt_mul (char_intAt_mul hnat hz) hSP))


theorem resF_dx_eq_zero_of_isCut (hex : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D) (V : Place k F) {g e : F}
    (hc : IsCut V (dx k F g) e)
    (hfin : ∀ p : k[X], p.Monic → Irreducible p → LiesOver V p →
      ∀ W : Place k F, LiesOver W p → g * dx k F e ∈ W.1)
    (hinf : LiesOverInfty V → ∀ W : Place k F, LiesOverInfty W →
      g * dx k F e ∈ W.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * (g * dx k F e) ∈ W.1) :
    placeResidue V (dx k F g) = 0 := by
  have he : e * dx k F g = dx k F (e * g) - g * dx k F e := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [resF_eq_baseRes_trace_of_isCut V hc, he, map_sub, trace_dx_eq_ratDeriv_trace hex]
  by_cases hV : LiesOverInfty V
  · rw [baseRes_of_liesOverInfty hV]
    have hs := principal_resInfty_add
      (ratDeriv (Algebra.trace (RatFunc k) F (e * g)) - Algebra.trace (RatFunc k) F (g * dx k F e))
      (Algebra.trace (RatFunc k) F (g * dx k F e))
    rw [sub_add_cancel, resInfty_ratDeriv_thm,
      resInfty_trace_eq_zero_of_forall_mem (hinf hV), add_zero] at hs
    exact hs.symm
  · obtain ⟨p, hp, hirr, hVp⟩ := places_exists_lt V hV
    rw [baseRes_of_liesOver hp hirr hVp]
    have hs := principal_res_add hp hirr
      (ratDeriv (Algebra.trace (RatFunc k) F (e * g)) - Algebra.trace (RatFunc k) F (g * dx k F e))
      (Algebra.trace (RatFunc k) F (g * dx k F e))
    rw [sub_add_cancel, res_ratDeriv_thm hp hirr,
      res_trace_eq_zero_of_forall_mem hp hirr (hfin p hp hirr hVp), add_zero] at hs
    exact hs.symm

end Char

section Rat

variable {k : Type*} [Field k] [CharZero k]

theorem char_ratDeriv_denom {p : k[X]} (hp : Prime p) {g : RatFunc k} (hg : ¬ p ∣ g.denom) :
    ¬ p ∣ (ratDeriv g).denom := by
  intro h
  unfold ratDeriv at h
  rw [← map_pow] at h
  exact hg (hp.dvd_of_dvd_pow (h.trans (RatFunc.denom_div_dvd _ _)))

theorem char_ratDeriv_intDegree {g : RatFunc k} (hg : g.intDegree ≤ 0) :
    (ratDeriv g).intDegree ≤ 0 := by
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hdeg : g.num.natDegree ≤ g.denom.natDegree := by
    have := hg
    unfold RatFunc.intDegree at this
    omega
  by_cases hN : derivative g.num * g.denom - g.num * derivative g.denom = 0
  · unfold ratDeriv
    rw [hN, map_zero, zero_div, RatFunc.intDegree_zero]
  · have hN' : algebraMap k[X] (RatFunc k)
        (derivative g.num * g.denom - g.num * derivative g.denom) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hN
    have hd2 : (algebraMap k[X] (RatFunc k) g.denom) ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hd)
    have h1 : (derivative g.num * g.denom - g.num * derivative g.denom).natDegree ≤
        g.num.natDegree + g.denom.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le g.num; omega)
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le g.denom; omega)
    unfold ratDeriv
    rw [div_eq_mul_inv, RatFunc.intDegree_mul hN' (inv_ne_zero hd2), RatFunc.intDegree_inv,
      ← map_pow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_pow]
    omega

end Rat

section GoodCut

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem char_val_two_mul {W : ValuationSubring F} {x : F} (hx : W.valuation x < 1) :
    W.valuation (2 * x) < 1 := by
  have h2 : (2 : F) ∈ W := by
    have := add_mem W.one_mem W.one_mem
    rwa [one_add_one_eq_two] at this
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr h2)) hx

theorem char_inv_mem_of_val {W : ValuationSubring F} {y : F} (hy : W.valuation y = 1) :
    y⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, hy, inv_one]

theorem char_mem_of_val_lt {W : ValuationSubring F} {y : F} (hy : W.valuation y < 1) : y ∈ W :=
  (W.valuation_le_one_iff _).mp hy.le

theorem char_mem_of_intAt_fin {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) {z : F}
    (hz : char_IntAt (cutFin p hirr.prime) z) {W : Place k F} (hW : LiesOver W p) : z ∈ W.1 :=
  hz W.1 (fun a ha => mem_of_liesOver hp hirr hW ((cutFin_mem_iff _ a).mp ha))

theorem char_intAt_fin_of {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) {z : F}
    (h : ∀ W : Place k F, LiesOver W p → z ∈ W.1) : char_IntAt (cutFin p hirr.prime) z := by
  intro W hW
  by_cases hne : W = ⊤
  · rw [hne]; trivial
  · obtain ⟨V, rfl, hV⟩ := cut_place_of_fin hp hirr W hW hne
    exact h V hV

theorem char_pow_fin {p : k[X]} (hirr : Irreducible p) (h : F) :
    ∃ M : ℕ, char_IntAt (cutFin p hirr.prime)
      (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ^ M * h) := by
  obtain ⟨σ, -, hσ0, hI⟩ := char_intAt_scale (A := cutFin p hirr.prime) h
  obtain ⟨n, hn⟩ := cutFin_exists_pow hirr.prime σ⁻¹
  refine ⟨n, ?_⟩
  have hσ0' : algebraMap (RatFunc k) F σ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hσ0
  have e : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ^ n * h =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (p ^ n) * σ⁻¹) *
        (algebraMap (RatFunc k) F σ * h) := by
    rw [map_mul, map_pow, map_pow, map_inv₀]
    field_simp
  rw [e]
  exact char_intAt_mul (char_intAt_alg hn) hI

theorem resF_dx_eq_zero_of_liesOver (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (g : F) : placeResidue V (dx k F g) = 0 := by
  have hex : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).exists
  have hD := extendsRatFuncDeriv_dx_of_exists hex
  set P := algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) with hPdef
  have hp0 : algebraMap k[X] (RatFunc k) p ≠ 0 := by simpa using hirr.ne_zero
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hp0
  have hδ : ∀ a ∈ cutFin p hirr.prime, ratDeriv a ∈ cutFin p hirr.prime :=
    fun a ha => char_ratDeriv_denom hirr.prime ha
  obtain ⟨N, hN⟩ := intAt_mul_derivation_of_approx_idempotent hδ hD (cutFin_algebraMap hirr.prime p) hp0
    (char_pow_fin hirr) g
  obtain ⟨N', hN'⟩ := char_pow_fin hirr (dx k F g)
  obtain ⟨e, hc⟩ := exists_isCut_thm V (P ^ (N + N' + 1))⁻¹
  have hK1 : (P ^ (N + N' + 1))⁻¹ * P ^ (N + N' + 1) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hP0)
  have hsplit : ∀ x y : F, x * y = (x * (P ^ (N + N' + 1))⁻¹) * (P ^ (N + N' + 1) * y) := by
    intro x y
    rw [show (x * (P ^ (N + N' + 1))⁻¹) * (P ^ (N + N' + 1) * y) =
      x * y * ((P ^ (N + N' + 1))⁻¹ * P ^ (N + N' + 1)) by ring, hK1, mul_one]
  have hPW : ∀ W : Place k F, LiesOver W p → W.1.valuation P < 1 := fun W hW => hW
  have hPK : ∀ W : Place k F, LiesOver W p → W.1.valuation (P ^ (N + N' + 1)) < 1 := by
    intro W hW
    rw [map_pow]
    exact pow_lt_one₀ zero_le (hPW W hW) (by omega)
  have hPdx : ∀ W : Place k F, LiesOver W p → P ^ (N + N' + 1) * dx k F g ∈ W.1 := by
    intro W hW
    rw [show N + N' + 1 = (N + 1) + N' by omega, pow_add, mul_assoc]
    exact mul_mem (pow_mem (char_mem_of_val_lt (hPW W hW)) _)
      (char_mem_of_intAt_fin hp hirr hN' hW)
  have hsmall : ∀ W : Place k F, LiesOver W p → ∀ x : F, x * (P ^ (N + N' + 1))⁻¹ ∈ W.1 →
      W.1.valuation x < 1 := by
    intro W hW x hx
    have e1 : x = P ^ (N + N' + 1) * (x * (P ^ (N + N' + 1))⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hP0), one_mul]
    rw [e1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).mpr hx))
      (hPK W hW)
  have hcV := hc.1
  have hcW := hc.2
  have hVe1 : V.1.valuation (e - 1) < 1 := hsmall V hV _ hcV.1
  have hWe : ∀ W : Place k F, LiesOver W p → W ≠ V →
      W.1.valuation e < 1 ∧ e * (P ^ (N + N' + 1))⁻¹ ∈ W.1 := by
    intro W hW hne
    have hm := (hcW W hne (comap_eq_of_liesOver hp hirr hW hV)).1
    exact ⟨hsmall W hW _ hm, hm⟩
  have hcut : IsCut V (dx k F g) e := by
    refine ⟨⟨?_, ?_⟩, fun W hne hcom => ?_⟩
    · rw [hsplit]; exact mul_mem hcV.1 (hPdx V hV)
    · rw [hsplit (e - 1), ← mul_assoc]; exact mul_mem hcV.2 (hPdx V hV)
    · have hW := liesOver_of_comap_eq hV hcom
      have h2 := hcW W hne hcom
      refine ⟨?_, ?_⟩
      · rw [hsplit]; exact mul_mem h2.1 (hPdx W hW)
      · rw [hsplit e, ← mul_assoc]; exact mul_mem h2.2 (hPdx W hW)
  have hpowK : P ^ (N + N' + 1) = P ^ N * P ^ (N' + 1) := by
    rw [← pow_add]; congr 1
  have hz : char_IntAt (cutFin p hirr.prime) ((P ^ N)⁻¹ * (e * (1 - e))) := by
    apply char_intAt_fin_of hp hirr
    intro W hW
    by_cases hWV : W = V
    · rw [hWV]
      have eq1 : (P ^ N)⁻¹ * (e * (1 - e)) =
          -(e * ((e - 1) * (P ^ (N + N' + 1))⁻¹) * P ^ (N' + 1)) := by
        rw [hpowK]; field_simp; ring
      have heV : e ∈ V.1 := by
        have := add_mem (char_mem_of_val_lt hVe1) V.1.one_mem
        rwa [sub_add_cancel] at this
      rw [eq1]
      exact neg_mem (mul_mem (mul_mem heV hcV.1) (pow_mem (char_mem_of_val_lt (hPW V hV)) _))
    · obtain ⟨hv, hm⟩ := hWe W hW hWV
      have eq2 : (P ^ N)⁻¹ * (e * (1 - e)) =
          (e * (P ^ (N + N' + 1))⁻¹) * (1 - e) * P ^ (N' + 1) := by
        rw [hpowK]; field_simp
      rw [eq2]
      exact mul_mem (mul_mem hm (sub_mem W.1.one_mem (char_mem_of_val_lt hv)))
        (pow_mem (char_mem_of_val_lt (hPW W hW)) _)
  have hval : ∀ W : Place k F, LiesOver W p → W.1.valuation (1 - 2 * e) = 1 := by
    intro W hW
    by_cases hWV : W = V
    · rw [hWV]
      have e3 : 1 - 2 * e = -(1 - 2 * (1 - e)) := by ring
      have e4 : V.1.valuation (1 - e) < 1 := by
        rw [show 1 - e = -(e - 1) by ring, Valuation.map_neg]; exact hVe1
      rw [e3, Valuation.map_neg, V.1.valuation.map_one_sub_of_lt (char_val_two_mul e4)]
    · exact W.1.valuation.map_one_sub_of_lt (char_val_two_mul (hWe W hW hWV).1)
  have hu : char_IntAt (cutFin p hirr.prime) (1 - 2 * e)⁻¹ :=
    char_intAt_fin_of hp hirr fun W hW => char_inv_mem_of_val (hval W hW)
  have h12 : 1 - 2 * e ≠ 0 := by
    intro h0
    have := hval V hV
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hint := hN e h12 hz hu
  refine resF_dx_eq_zero_of_isCut hex V hcut (fun q hq hqi hVq W hW => ?_)
    (fun hinf => absurd hinf (places_not_infty_of_liesOver V hp hirr hV))
  have hqp : q = p := liesOver_unique_thm V hq hqi hp hirr hVq hV
  exact char_mem_of_intAt_fin hp hirr hint (hqp ▸ hW)

end GoodCut

section GoodCutInf

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem char_mem_of_intAt_inf {z : F} (hz : char_IntAt (cutInf : ValuationSubring (RatFunc k)) z)
    {W : Place k F} (hW : LiesOverInfty W) : z ∈ W.1 :=
  hz W.1 (fun a ha => by
    rcases (cutInf_mem_iff a).mp ha with h0 | h0
    · rw [h0, map_zero]; exact W.1.zero_mem
    · exact mem_of_liesOverInfty hW (by unfold RatFunc.intDegree at h0; omega))

theorem char_intAt_inf_of {z : F} (h : ∀ W : Place k F, LiesOverInfty W → z ∈ W.1) :
    char_IntAt (cutInf : ValuationSubring (RatFunc k)) z := by
  intro W hW
  by_cases hne : W = ⊤
  · rw [hne]; trivial
  · obtain ⟨V, rfl, hV⟩ := cut_place_of_inf W hW hne
    exact h V hV

theorem inv_X_mem_cutInf : (RatFunc.X⁻¹ : RatFunc k) ∈ (cutInf : ValuationSubring (RatFunc k)) := by
  rw [cutInf_mem_iff, RatFunc.intDegree_inv, RatFunc.intDegree_X]
  right; norm_num

theorem char_ratDeriv_cutInf {a : RatFunc k} (ha : a ∈ (cutInf : ValuationSubring (RatFunc k))) :
    ratDeriv a ∈ (cutInf : ValuationSubring (RatFunc k)) := by
  rw [cutInf_mem_iff] at ha ⊢
  right
  apply char_ratDeriv_intDegree
  rcases ha with h0 | h0
  · rw [h0, RatFunc.intDegree_zero]
  · exact h0

theorem char_pow_inf (h : F) :
    ∃ M : ℕ, char_IntAt (cutInf : ValuationSubring (RatFunc k))
      (algebraMap (RatFunc k) F RatFunc.X⁻¹ ^ M * h) := by
  obtain ⟨σ, -, hσ0, hI⟩ := char_intAt_scale (A := (cutInf : ValuationSubring (RatFunc k))) h
  obtain ⟨n, hn⟩ := cutInf_exists_pow σ⁻¹
  refine ⟨n, ?_⟩
  have hσ0' : algebraMap (RatFunc k) F σ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hσ0
  have e : algebraMap (RatFunc k) F RatFunc.X⁻¹ ^ n * h =
      algebraMap (RatFunc k) F ((RatFunc.X⁻¹) ^ n * σ⁻¹) * (algebraMap (RatFunc k) F σ * h) := by
    rw [map_mul, map_pow, map_inv₀ _ σ]
    field_simp
  rw [e]
  exact char_intAt_mul (char_intAt_alg hn) hI

theorem resF_dx_eq_zero_of_liesOverInfty (V : Place k F) (hV : LiesOverInfty V) (g : F) :
    placeResidue V (dx k F g) = 0 := by
  have hex : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).exists
  have hD := extendsRatFuncDeriv_dx_of_exists hex
  set P := algebraMap (RatFunc k) F RatFunc.X⁻¹ with hPdef
  have hp0 : (RatFunc.X⁻¹ : RatFunc k) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hp0
  have hδ : ∀ a ∈ (cutInf : ValuationSubring (RatFunc k)),
      ratDeriv a ∈ (cutInf : ValuationSubring (RatFunc k)) := fun a ha => char_ratDeriv_cutInf ha
  obtain ⟨N1, hN1⟩ := intAt_mul_derivation_of_approx_idempotent hδ hD inv_X_mem_cutInf hp0 char_pow_inf g
  obtain ⟨N2, hN2⟩ := intAt_mul_derivation_of_approx_idempotent hδ hD inv_X_mem_cutInf hp0 char_pow_inf
    (algebraMap (RatFunc k) F RatFunc.X ^ 2 * g)
  obtain ⟨N', hN'⟩ := char_pow_inf (k := k) (dx k F g)
  set K := N1 + N2 + N' + 1 with hKdef
  obtain ⟨e, hc⟩ := exists_isCut_thm V (P ^ K)⁻¹
  have hK1 : (P ^ K)⁻¹ * P ^ K = 1 := inv_mul_cancel₀ (pow_ne_zero _ hP0)
  have hsplit : ∀ x y : F, x * y = (x * (P ^ K)⁻¹) * (P ^ K * y) := by
    intro x y
    rw [show (x * (P ^ K)⁻¹) * (P ^ K * y) = x * y * ((P ^ K)⁻¹ * P ^ K) by ring, hK1, mul_one]
  have hPW : ∀ W : Place k F, LiesOverInfty W → W.1.valuation P < 1 := by
    intro W hW
    rw [hPdef, map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hW
  have hPK : ∀ W : Place k F, LiesOverInfty W → W.1.valuation (P ^ K) < 1 := by
    intro W hW
    rw [map_pow]
    exact pow_lt_one₀ zero_le (hPW W hW) (by omega)
  have hPdx : ∀ W : Place k F, LiesOverInfty W → P ^ K * dx k F g ∈ W.1 := by
    intro W hW
    rw [hKdef, show N1 + N2 + N' + 1 = (N1 + N2 + 1) + N' by omega, pow_add, mul_assoc]
    exact mul_mem (pow_mem (char_mem_of_val_lt (hPW W hW)) _)
      (char_mem_of_intAt_inf hN' hW)
  have hsmall : ∀ W : Place k F, LiesOverInfty W → ∀ x : F, x * (P ^ K)⁻¹ ∈ W.1 →
      W.1.valuation x < 1 := by
    intro W hW x hx
    have e1 : x = P ^ K * (x * (P ^ K)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hP0), one_mul]
    rw [e1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).mpr hx))
      (hPK W hW)
  have hcV := hc.1
  have hcW := hc.2
  have hVe1 : V.1.valuation (e - 1) < 1 := hsmall V hV _ hcV.1
  have hWe : ∀ W : Place k F, LiesOverInfty W → W ≠ V →
      W.1.valuation e < 1 ∧ e * (P ^ K)⁻¹ ∈ W.1 := by
    intro W hW hne
    have hm := (hcW W hne (comap_eq_of_liesOverInfty hW hV)).1
    exact ⟨hsmall W hW _ hm, hm⟩
  have hcut : IsCut V (dx k F g) e := by
    refine ⟨⟨?_, ?_⟩, fun W hne hcom => ?_⟩
    · rw [hsplit]; exact mul_mem hcV.1 (hPdx V hV)
    · rw [hsplit (e - 1), ← mul_assoc]; exact mul_mem hcV.2 (hPdx V hV)
    · have hW := cutex_liesOverInfty_of_comap hV hcom
      have h2 := hcW W hne hcom
      refine ⟨?_, ?_⟩
      · rw [hsplit]; exact mul_mem h2.1 (hPdx W hW)
      · rw [hsplit e, ← mul_assoc]; exact mul_mem h2.2 (hPdx W hW)
  have hz : ∀ N0 : ℕ, N0 ≤ N1 + N2 →
      char_IntAt (cutInf : ValuationSubring (RatFunc k)) ((P ^ N0)⁻¹ * (e * (1 - e))) := by
    intro N0 hN0
    obtain ⟨r, hr⟩ : ∃ r, K = N0 + (r + 1) := ⟨K - N0 - 1, by omega⟩
    have hpowK : P ^ K = P ^ N0 * P ^ (r + 1) := by rw [hr, pow_add]
    apply char_intAt_inf_of
    intro W hW
    by_cases hWV : W = V
    · rw [hWV]
      have eq1 : (P ^ N0)⁻¹ * (e * (1 - e)) =
          -(e * ((e - 1) * (P ^ K)⁻¹) * P ^ (r + 1)) := by
        rw [hpowK]; field_simp; ring
      have heV : e ∈ V.1 := by
        have := add_mem (char_mem_of_val_lt hVe1) V.1.one_mem
        rwa [sub_add_cancel] at this
      rw [eq1]
      exact neg_mem (mul_mem (mul_mem heV hcV.1) (pow_mem (char_mem_of_val_lt (hPW V hV)) _))
    · obtain ⟨hv, hm⟩ := hWe W hW hWV
      have eq2 : (P ^ N0)⁻¹ * (e * (1 - e)) =
          (e * (P ^ K)⁻¹) * (1 - e) * P ^ (r + 1) := by
        rw [hpowK]; field_simp
      rw [eq2]
      exact mul_mem (mul_mem hm (sub_mem W.1.one_mem (char_mem_of_val_lt hv)))
        (pow_mem (char_mem_of_val_lt (hPW W hW)) _)
  have hval : ∀ W : Place k F, LiesOverInfty W → W.1.valuation (1 - 2 * e) = 1 := by
    intro W hW
    by_cases hWV : W = V
    · rw [hWV]
      have e3 : 1 - 2 * e = -(1 - 2 * (1 - e)) := by ring
      have e4 : V.1.valuation (1 - e) < 1 := by
        rw [show 1 - e = -(e - 1) by ring, Valuation.map_neg]; exact hVe1
      rw [e3, Valuation.map_neg, V.1.valuation.map_one_sub_of_lt (char_val_two_mul e4)]
    · exact W.1.valuation.map_one_sub_of_lt (char_val_two_mul (hWe W hW hWV).1)
  have hu : char_IntAt (cutInf : ValuationSubring (RatFunc k)) (1 - 2 * e)⁻¹ :=
    char_intAt_inf_of fun W hW => char_inv_mem_of_val (hval W hW)
  have h12 : 1 - 2 * e ≠ 0 := by
    intro h0
    have := hval V hV
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hint1 := hN1 e h12 (hz N1 (by omega)) hu
  have hint2 := hN2 e h12 (hz N2 (by omega)) hu
  refine resF_dx_eq_zero_of_isCut hex V hcut
    (fun q hq hqi hVq _ _ => absurd hVq (places_not_liesOver_of_infty V hV hq hqi))
    (fun _ W hW => ⟨char_mem_of_intAt_inf hint1 hW, ?_⟩)
  rw [← mul_assoc]
  exact char_mem_of_intAt_inf hint2 hW

theorem resF_dx_eq_zero (V : Place k F) (g : F) : placeResidue V (dx k F g) = 0 := by
  by_cases h : ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p
  · obtain ⟨p, hp, hirr, hV⟩ := h
    exact resF_dx_eq_zero_of_liesOver V hp hirr hV g
  · exact resF_dx_eq_zero_of_liesOverInfty V ((liesOverInfty_iff_thm V).mpr h) g

end GoodCutInf

end AbsoluteGrothendieck.ResiduesAndForms.C.Res

import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FormalSeriesDifferenceOperators
variable {n : ℕ}

abbrev A (n : ℕ) := Module.End ℂ (W n → ℂ)

def sh (w : W n) : A n where
  toFun c β := c (β - w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mu (q : W n → ℤ) : A n where
  toFun c β := (q β : ℂ) * c β
  map_add' _ _ := by funext β; simp [mul_add]
  map_smul' _ _ := by funext β; simp; ring

@[simp] theorem sh_apply (w : W n) (c : W n → ℂ) (β : W n) : sh w c β = c (β - w) := rfl
@[simp] theorem mu_apply (q : W n → ℤ) (c : W n → ℂ) (β : W n) : mu q c β = (q β : ℂ) * c β := rfl

theorem sh_zero : sh (0 : W n) = 1 := by ext c β; simp

theorem sh_add (a b : W n) : sh (a + b) = sh a * sh b := by
  ext c β; simp [sub_sub]

theorem mu_mul (p q : W n → ℤ) : mu (p * q) = mu p * mu q := by
  ext c β; simp [mul_assoc]

theorem mu_one : mu (1 : W n → ℤ) = 1 := by ext c β; simp

def rho : IntLaurentPolynomialRing n →+* A n := (AddMonoidAlgebra.lift ℤ (A n) (W n)
  { toFun := fun w => sh (Multiplicative.toAdd w)
    map_one' := sh_zero
    map_mul' := fun _ _ => sh_add _ _ }).toRingHom

theorem rho_monomial_eq_shift (w : W n) : rho (laurentMonomial₃ w) = sh w := by
  simp [rho, laurentMonomial₃]

theorem rho_e1 : rho (e1 n) = ∑ r, sh (er r) := by
  simp [e1, map_sum, rho_monomial_eq_shift]

def dl (E x : A n) : A n := E * x - x * E

theorem operatorDerivation_mul (E x y : A n) : dl E (x * y) = dl E x * y + x * dl E y := by
  simp only [dl, mul_sub, sub_mul, mul_assoc]; abel

theorem operatorDerivation_add (E x y : A n) : dl E (x + y) = dl E x + dl E y := by
  simp only [dl, mul_add, add_mul]; abel

theorem operatorDerivation_zero (E : A n) : dl E 0 = 0 := by simp [dl]

theorem dl_natCast_mul (E x : A n) (k : ℕ) : dl E ((k : A n) * x) = (k : A n) * dl E x := by
  simp only [dl, mul_sub, ← mul_assoc, (Nat.cast_commute k E).eq]

theorem dl_iterate_mul_leibniz (E d : A n) (hd : dl E (dl E d) = 0) :
    ∀ (m : ℕ) (X : A n), (dl E)^[m + 1] (d * X) =
      d * (dl E)^[m + 1] X + ((m + 1 : ℕ) : A n) * (dl E d * (dl E)^[m] X) := by
  intro m
  induction m with
  | zero => intro X; simp [operatorDerivation_mul]; abel
  | succ m ih =>
    intro X
    rw [Function.iterate_succ_apply', ih, operatorDerivation_add, operatorDerivation_mul, dl_natCast_mul, operatorDerivation_mul, hd]
    simp only [← Function.iterate_succ_apply' (f := dl E), zero_mul, zero_add]
    push_cast
    simp only [add_mul, one_mul]
    abel

def Nice (E D : A n) (N : ℕ) (F : IntLaurentPolynomialRing n) : Prop :=
  (dl E)^[N + 1] D = 0 ∧ (dl E)^[N] D = (N.factorial : A n) * rho F

theorem nice_one (E : A n) : Nice E 1 0 1 := by
  refine ⟨?_, by simp⟩
  simp [dl]

theorem nice_step (E d D : A n) (N : ℕ) (f F : IntLaurentPolynomialRing n) (hd : dl E d = rho f) (hf : dl E (rho f) = 0)
    (h : Nice E D N F) : Nice E (d * D) (N + 1) (f * F) := by
  have hd2 : dl E (dl E d) = 0 := by rw [hd, hf]
  refine ⟨?_, ?_⟩
  · rw [dl_iterate_mul_leibniz E d hd2 (N + 1), Function.iterate_succ_apply', h.1, operatorDerivation_zero]; simp
  · rw [dl_iterate_mul_leibniz E d hd2 N, h.1, hd, h.2, map_mul, Nat.factorial_succ]
    have hc := (Nat.cast_commute N.factorial (rho f)).eq
    rw [Nat.cast_mul, ← mul_assoc (rho f), ← hc]
    simp only [mul_assoc, mul_zero, zero_add]

end FormalSeriesDifferenceOperators
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FormalSeriesDifferenceOperators
variable {n : ℕ}

def ell (x : (Fin n × Fin n) × ℤ) : W n → ℤ := fun β => β x.1.2 - β x.1.1 - x.2

def gg (x : (Fin n × Fin n) × ℤ) : IntLaurentPolynomialRing n := laurentMonomial₃ (er x.1.1) - laurentMonomial₃ (er x.1.2)

def OffDiagonalShiftIndices (n C : ℕ) : Finset ((Fin n × Fin n) × ℤ) :=
  (Finset.univ : Finset (Fin n)).offDiag ×ˢ Finset.Icc (-(C : ℤ)) C

theorem E_apply (v : W n → ℂ) (β : W n) : rho (e1 n) v β = ∑ r, v (β - er r) := by
  rw [rho_e1, LinearMap.sum_apply]; simp [Finset.sum_apply]

theorem operatorDerivation_rho_eq_zero (f : IntLaurentPolynomialRing n) : dl (rho (e1 n)) (rho f) = 0 := by
  simp only [dl, ← map_mul, mul_comm (e1 n), sub_self]

theorem dl_rho_mu_ell_eq_rho_gg (x : (Fin n × Fin n) × ℤ) (hne : x.1.1 ≠ x.1.2) :
    dl (rho (e1 n)) (mu (ell x)) = rho (gg x) := by
  ext c β
  have key : ∀ r, ((ell x (β - er r) : ℤ) : ℂ) * c (β - er r) - (ell x β : ℂ) * c (β - er r) =
      (if x.1.1 = r then c (β - er r) else 0) - (if x.1.2 = r then c (β - er r) else 0) := by
    intro r
    simp only [ell, er, Pi.sub_apply, Pi.single_apply]
    by_cases h1 : x.1.1 = r <;> by_cases h2 : x.1.2 = r
    · exact absurd (h1.trans h2.symm) hne
    all_goals (simp [h1, h2]; try ring)
  simp only [dl, gg, LinearMap.sub_apply, Module.End.mul_apply, map_sub, rho_monomial_eq_shift, Pi.sub_apply,
    sh_apply, mu_apply, E_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, key]
  rw [Finset.sum_sub_distrib]; simp

theorem nice_prod (C : ℕ) : ∃ N, Nice (rho (e1 n)) (mu (∏ x ∈ OffDiagonalShiftIndices n C, ell x)) N (∏ x ∈ OffDiagonalShiftIndices n C, gg x) := by
  refine Finset.induction_on' (OffDiagonalShiftIndices n C) ⟨0, by simpa [mu_one] using nice_one _⟩ ?_
  intro a s ha _ has ih
  obtain ⟨N, h⟩ := ih
  refine ⟨N + 1, ?_⟩
  rw [Finset.prod_insert has, Finset.prod_insert has, mu_mul]
  exact nice_step _ _ _ N _ _ (dl_rho_mu_ell_eq_rho_gg _ (Finset.mem_offDiag.1 (Finset.mem_product.1 ha).1).2.2) (operatorDerivation_rho_eq_zero _) h

theorem prod_ell_eq_zero (C : ℕ) (β : W n) (hb : ¬ Far C β) : (∏ x ∈ OffDiagonalShiftIndices n C, ell x) β = 0 := by
  simp only [Far, not_forall, not_le] at hb
  obtain ⟨i, j, hij, h⟩ := hb
  rw [abs_lt] at h
  rw [Finset.prod_apply]
  refine Finset.prod_eq_zero (i := ((i, j), β j - β i)) ?_ (by simp [ell])
  simp only [OffDiagonalShiftIndices, Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨hij, by linarith, by linarith⟩

theorem prod_offDiagonalShiftIndices_eq_pow (C : ℕ) : ∏ x ∈ OffDiagonalShiftIndices n C, gg x = Del n ^ (Finset.Icc (-(C : ℤ)) C).card := by
  rw [OffDiagonalShiftIndices, Finset.prod_product]
  simp only [gg, Finset.prod_const, Finset.prod_pow, Del]

end FormalSeriesDifferenceOperators
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FormalSeriesDifferenceOperators
variable {n : ℕ}

theorem rho_apply (F : IntLaurentPolynomialRing n) (c : W n → ℂ) (β : W n) :
    rho F c β = F.coeff.sum fun w a => (a : ℂ) * c (β - w) := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial F]
  simp [Finsupp.sum, map_sum, rho_monomial_eq_shift, LinearMap.sum_apply, Finset.sum_apply]

theorem fourierCoeff_eval_mul_eq_rho (F : IntLaurentPolynomialRing n) {g : T n → ℂ} (hg : Integrable g (dz n)) (β : W n) :
    fc (fun t => ev t F * g t) β = rho F (fc g) β := by
  rw [fourierCoeff_eval_mul F hg, rho_apply]

def V (n : ℕ) : AddSubgroup (W n → ℂ) where
  carrier := {c | (∀ β, ∃ z : ℤ, c β = z) ∧ (Function.support c).Finite}
  add_mem' {a b} ha hb := ⟨fun β => by
      obtain ⟨x, hx⟩ := ha.1 β; obtain ⟨y, hy⟩ := hb.1 β; exact ⟨x + y, by simp [hx, hy]⟩,
    (ha.2.union hb.2).subset (Function.support_add _ _)⟩
  zero_mem' := ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  neg_mem' {a} ha := ⟨fun β => by obtain ⟨x, hx⟩ := ha.1 β; exact ⟨-x, by simp [hx]⟩,
    ha.2.subset fun β hβ => by simpa using hβ⟩

theorem sh_mem (w : W n) {c : W n → ℂ} (hc : c ∈ V n) : sh w c ∈ V n :=
  ⟨fun β => hc.1 (β - w), hc.2.preimage fun _ _ _ _ h => sub_left_injective h⟩

theorem E_mem {c : W n → ℂ} (hc : c ∈ V n) : rho (e1 n) c ∈ V n := by
  rw [rho_e1, LinearMap.sum_apply]
  exact AddSubgroup.sum_mem _ fun r _ => sh_mem _ hc

theorem step0 (C : ℕ) (u : T n → ℂ) (hu : Integrable u (dz n))
    (hF : ∀ j : ℕ, FZ C fun t => ev t (e1 n ^ j) * u t) (j : ℕ) :
    mu (∏ x ∈ OffDiagonalShiftIndices n C, ell x) ((rho (e1 n) ^ j) (fc u)) ∈ V n := by
  have hx : ∀ β, (rho (e1 n) ^ j) (fc u) β = fc (fun t => ev t (e1 n ^ j) * u t) β := fun β => by
    rw [fourierCoeff_eval_mul_eq_rho _ hu, map_pow]
  refine ⟨fun β => ?_, (hF j).2.subset fun β hβ => ?_⟩
  · by_cases hb : Far C β
    · obtain ⟨z, hz⟩ := (hF j).1 β hb
      exact ⟨(∏ x ∈ OffDiagonalShiftIndices n C, ell x) β * z, by rw [mu_apply, hx, hz]; push_cast; rfl⟩
    · exact ⟨0, by simp [prod_ell_eq_zero C β hb]⟩
  · have h2 : ((∏ x ∈ OffDiagonalShiftIndices n C, ell x) β : ℂ) * (rho (e1 n) ^ j) (fc u) β ≠ 0 := hβ
    rw [mul_ne_zero_iff, hx] at h2
    refine ⟨by_contra fun hb => h2.1 (by rw [prod_ell_eq_zero C β hb]; simp), h2.2⟩

theorem step1 (C : ℕ) (u : T n → ℂ) (hu : Integrable u (dz n))
    (hF : ∀ j : ℕ, FZ C fun t => ev t (e1 n ^ j) * u t) (m : ℕ) :
    ∀ j : ℕ, ((dl (rho (e1 n)))^[m] (mu (∏ x ∈ OffDiagonalShiftIndices n C, ell x))) ((rho (e1 n) ^ j) (fc u)) ∈ V n := by
  induction m with
  | zero => exact step0 C u hu hF
  | succ m ih =>
    intro j
    rw [Function.iterate_succ_apply', dl, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply (rho (e1 n)) (rho (e1 n) ^ j), ← pow_succ']
    exact AddSubgroup.sub_mem _ (E_mem (ih j)) (ih (j + 1))

end FormalSeriesDifferenceOperators

theorem differenceOperatorStatement_holds : DifferenceOperatorStatement := by
  intro n C u hu hF
  have hu1 : Integrable u (dz n) := hu.integrable (by norm_num)
  obtain ⟨N, h⟩ := FormalSeriesDifferenceOperators.nice_prod (n := n) C
  set K := (Finset.Icc (-(C : ℤ)) C).card
  set g : T n → ℂ := fun t => (N.factorial : ℂ) * ev t (Del n ^ K) * u t
  have hV : fc g ∈ FormalSeriesDifferenceOperators.V n := by
    have h1 := FormalSeriesDifferenceOperators.step1 C u hu1 hF N 0
    rw [h.2, FormalSeriesDifferenceOperators.prod_offDiagonalShiftIndices_eq_pow, pow_zero, Module.End.one_apply, Module.End.mul_apply,
      Module.End.natCast_apply] at h1
    convert h1 using 1
    funext β
    simp only [g, mul_assoc]
    rw [torusFourierCoeff_const_mul, FormalSeriesDifferenceOperators.fourierCoeff_eval_mul_eq_rho _ hu1, Pi.smul_apply, nsmul_eq_mul]
  replace hV : (∀ β, ∃ z : ℤ, fc g β = z) ∧ (Function.support (fc g)).Finite := hV
  have hfin : (Function.support fun β => Classical.choose (hV.1 β)).Finite :=
    hV.2.subset fun β hβ h0 => hβ (by
      have h1 : ((Classical.choose (hV.1 β) : ℤ) : ℂ) = 0 := (Classical.choose_spec (hV.1 β)).symm.trans h0
      show Classical.choose (hV.1 β) = 0; exact_mod_cast h1)
  let P : IntLaurentPolynomialRing n := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin)
  have hg : MemLp g 2 (dz n) := by
    have := ((memLp_ev (Del n ^ K) ⊤).fun_mul (r := 2) hu).const_mul (N.factorial : ℂ)
    simpa only [g, mul_assoc] using this
  refine ⟨N.factorial, K, P, N.factorial_pos, ?_⟩
  have := ae_eq_of_torusFourierCoeff_eq hg (memLp_ev P 2) fun β => by
    rw [fourierCoeff_eval_eq_coeff]; exact Classical.choose_spec (hV.1 β)
  exact this

end SchurFunctorLifts

end
end

import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.RationalHighestWeightModel
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Matrix
open MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.B3weyl
variable {n : ℕ}

abbrev BoundedExponents₂ (n D : ℕ) : Type := Fin n × Fin n → Fin (D + 1)

def toF {D : ℕ} (β : BoundedExponents₂ n D) : Fin n × Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => (β p : ℕ)

theorem boundedExponents_toF_apply {D : ℕ} (β : BoundedExponents₂ n D) (p : Fin n × Fin n) : toF β p = (β p : ℕ) := rfl

theorem boundedExponents_toF_injective {D : ℕ} : Function.Injective (toF (n := n) (D := D)) := fun β β' h => by
  funext p; exact Fin.ext (by simpa [boundedExponents_toF_apply] using DFunLike.congr_fun h p)

def sub {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) R :=
  ∑ k, X (p.1, k) * C (g k p.2)

def Tm {R : Type} [CommRing R] (D : ℕ) (g : Matrix (Fin n) (Fin n) R) : Matrix (BoundedExponents₂ n D) (BoundedExponents₂ n D) R :=
  fun γ β => coeff (toF γ) (∏ p, sub g p ^ (β p : ℕ))

theorem monomialMatrix_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (D : ℕ) (g : Matrix (Fin n) (Fin n) R) :
    Tm D (g.map f) = (Tm D g).map f := by
  ext γ β
  simp only [Tm, Matrix.map_apply]
  rw [← MvPolynomial.coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow]; congr 1; simp [sub, map_sum]

theorem monomialMatrix_mem_subring {R : Type} [CommRing R] (S : Subring R) (D : ℕ) (g : Matrix (Fin n) (Fin n) R)
    (hg : ∀ i j, g i j ∈ S) (γ β : BoundedExponents₂ n D) : Tm D g γ β ∈ S := by
  let g' : Matrix (Fin n) (Fin n) S := fun i j => ⟨g i j, hg i j⟩
  have : g = g'.map S.subtype := by ext i j; rfl
  rw [this, monomialMatrix_map]
  exact (Tm D g' γ β).2

theorem monomial_eq' {D : ℕ} {R : Type} [CommRing R] (β : BoundedExponents₂ n D) :
    (monomial (toF β) (1 : R)) = ∏ p, X p ^ (β p : ℕ) := by
  rw [← prod_X_pow_eq_monomial]
  refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp => ?_
  rw [Finsupp.notMem_support_iff.1 hp, pow_zero]

theorem expand {D : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n × Fin n) R)
    (hF : ∀ m ∈ F.support, ∀ p, m p ≤ D) :
    F = ∑ β : BoundedExponents₂ n D, C (coeff (toF β) F) * monomial (toF β) 1 := by
  ext m
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  have e : ∀ β : BoundedExponents₂ n D, (if toF β = m then coeff (toF β) F else 0) = if toF β = m then coeff m F else 0 :=
    fun β => by split_ifs with h <;> simp [h]
  simp only [e]
  by_cases hm : coeff m F = 0
  · simp [hm]
  · have hs : m ∈ F.support := CompatibilityTheory.MvPolynomial.mem_support_iff.2 hm
    let β0 : BoundedExponents₂ n D := fun p => ⟨m p, Nat.lt_succ_of_le (hF m hs p)⟩
    have h0 : toF β0 = m := by ext p; rfl
    rw [Finset.sum_eq_single β0]
    · rw [if_pos h0]
    · intro β _ hβ
      rw [if_neg]
      intro h
      exact hβ (boundedExponents_toF_injective (h.trans h0.symm))
    · simp

theorem eval_bind (x : Fin n × Fin n → ℂ) (f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℂ)
    (P : MvPolynomial (Fin n × Fin n) ℂ) : eval x (bind₁ f P) = eval (fun p => eval x (f p)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eval_sub (x g : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) :
    eval (fun q => x q.1 q.2) (sub g p) = (x * g) p.1 p.2 := by
  simp [sub, Matrix.mul_apply]

theorem coeff_bind {D : ℕ} (F : MvPolynomial (Fin n × Fin n) ℂ) (hF : ∀ m ∈ F.support, ∀ p, m p ≤ D)
    (g : Matrix (Fin n) (Fin n) ℂ) (γ : BoundedExponents₂ n D) :
    coeff (toF γ) (bind₁ (sub g) F) = (Tm D g *ᵥ fun β => coeff (toF β) F) γ := by
  conv_lhs => rw [expand F hF]
  simp only [map_sum, map_mul, bind₁_C_right, monomial_eq', map_prod, map_pow, bind₁_X_right, coeff_sum,
    coeff_C_mul, Matrix.mulVec, dotProduct, Tm]
  exact Finset.sum_congr rfl fun β _ => mul_comm _ _

theorem poly_zero {P : MvPolynomial (Fin n × Fin n) ℂ}
    (h : ∀ g : GL (Fin n) ℂ, eval (fun p => g.val p.1 p.2) P = 0) : P = 0 := by
  have hz : P * (UnitaryBaseChange.UClH.genericPolynomialMatrix₂ n).det = 0 := by
    refine MvPolynomial.funext fun x => ?_
    let m : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
    have hx : x = fun p => m p.1 p.2 := by ext p; rfl
    rw [map_zero, map_mul, hx, UnitaryBaseChange.UClH.ev_det]
    by_cases hd : m.det = 0
    · rw [hd, mul_zero]
    · have : eval (fun p => m p.1 p.2) P = 0 := h (Matrix.GeneralLinearGroup.mkOfDetNeZero m hd)
      rw [this, zero_mul]
  have hd : (UnitaryBaseChange.UClH.genericPolynomialMatrix₂ n).det ≠ 0 := fun e => by
    have h1 := UnitaryBaseChange.UClH.ev_det (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [e, map_zero] at h1
    simp at h1
  exact (mul_eq_zero.1 hz).resolve_right hd

def kap {D : ℕ} (β : BoundedExponents₂ n D) (j : Fin n) : ℕ := ∑ i, (β (i, j) : ℕ)

theorem monomialMatrix_diagonal {R : Type} [CommRing R] (D : ℕ) (t : Fin n → R) :
    Tm D (Matrix.diagonal t) = Matrix.diagonal fun β => ∏ j, t j ^ kap β j := by
  ext γ β
  have hs : ∀ p : Fin n × Fin n, sub (Matrix.diagonal t) p = X p * C (t p.2) := fun p => by
    simp only [sub, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hp : ∏ p, sub (Matrix.diagonal t) p ^ (β p : ℕ) = C (∏ j, t j ^ kap β j) * monomial (toF β) 1 := by
    simp only [hs, mul_pow, Finset.prod_mul_distrib, monomial_eq', ← map_pow, ← map_prod]
    rw [mul_comm]
    congr 2
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [kap, Finset.prod_pow_eq_pow_sum]
  simp only [Tm, hp, coeff_C_mul, coeff_monomial, Matrix.diagonal_apply]
  by_cases h : γ = β
  · subst h; simp
  · rw [if_neg (fun e => h (boundedExponents_toF_injective e).symm), if_neg h, mul_zero]

end ArtinGaloisProofs.B3weyl

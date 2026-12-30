import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.SymmetricKernel
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AddMonoidAlgebra
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

def chi (t : Fin N → ℂˣ) : Multiplicative (Fin N → ℤ) →* ℂ where
  toFun v := ((∏ i, t i ^ (Multiplicative.toAdd v i) : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' v w := by simp [zpow_add, Finset.prod_mul_distrib]
def evalL (t : Fin N → ℂˣ) : LL N →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (Fin N → ℤ) (chi t)

theorem evalL_laurentMonomial (t : Fin N → ℂˣ) (v : Fin N → ℤ) : evalL t (mo v) = ((∏ i, t i ^ v i : ℂˣ) : ℂ) := by
  simp [evalL, mo, AddMonoidAlgebra.lift_single, chi]

theorem evalL_powerSum (t : Fin N → ℂˣ) (k : ℤ) : evalL t (pk k) = ∑ i, ((t i ^ k : ℂˣ) : ℂ) := by
  simp only [pk, map_sum, evalL_laurentMonomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp

theorem eval_tracePolynomial_eq_evalL_of_tracePower_eq (t : Fin N → ℂˣ) (g : Matrix (Fin N) (Fin N) ℂ) (h : ∀ k, tracePower g k = ∑ i, ((t i ^ k : ℂˣ) : ℂ))
    (Q : TracePolynomial) : evM g Q = evalL t (evT N Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [evM, evT, MvPolynomial.aeval_C, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp]; simp [evM, evT, evalL_powerSum, h]

theorem evalL_cst (t : Fin N → ℂˣ) (ht : ∏ i, t i = 1) (f : LL N) (hf : ∀ w, f.coeff w ≠ 0 → ∃ j : ℤ, w = cst j) :
    evalL t f = evalL (fun _ => 1) f := by
  have e : ∀ u : Fin N → ℂˣ, evalL u f = ∑ w ∈ f.coeff.support, f.coeff w * ((∏ i, u i ^ w i : ℂˣ) : ℂ) := by
    intro u
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    simp [Finsupp.sum, map_sum, evalL, AddMonoidAlgebra.lift_single, chi, smul_eq_mul]
  rw [e, e]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨j, rfl⟩ := hf w (Finsupp.mem_support_iff.1 hw)
  simp only [cst, Finset.prod_zpow, ht, one_zpow, Finset.prod_const_one]

open Polynomial in
theorem charpoly_prod (g : Matrix (Fin N) (Fin N) ℂ) :
    g.charpoly = (g.charpoly.roots.map fun a => X - C a).prod := by
  have hm := Matrix.charpoly_monic g
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (by rw [← splits_iff_card_roots]; exact IsAlgClosed.splits _)).symm

theorem card_roots (g : Matrix (Fin N) (Fin N) ℂ) : Multiset.card g.charpoly.roots = N := by
  rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

theorem prod_neg_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map fun a => -f a).prod = (-1) ^ Multiset.card s * (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_succ]; ring

open Polynomial in
theorem det_sub_scalar (g : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    (g - Matrix.scalar (Fin N) c).det = (g.charpoly.roots.map fun a => a - c).prod := by
  have h1 : (g - Matrix.scalar (Fin N) c) = -(Matrix.scalar (Fin N) c - g) := by abel
  rw [h1, Matrix.det_neg, ← Matrix.eval_charpoly, Fintype.card_fin]
  conv_lhs => rw [charpoly_prod]
  rw [eval_multiset_prod, Multiset.map_map]
  have : (g.charpoly.roots.map fun a => a - c) = (g.charpoly.roots.map fun a => -(c - a)) := by
    apply Multiset.map_congr rfl; intro a _; ring
  rw [this, prod_neg_map, card_roots]
  congr 2; apply Multiset.map_congr rfl; intro a _; simp

open Polynomial in
theorem charpoly_pow (g : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : 0 < k) :
    (g ^ k).charpoly = (g.charpoly.roots.map fun a => X - C (a ^ k)).prod := by
  apply Polynomial.funext; intro z
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hk
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hfac := X_pow_sub_C_eq_prod hζ hk hw
  let φ : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval g).toMonoidHom
  have hφ : ∀ c : ℂ, φ (X - C c) = (g - Matrix.scalar (Fin N) c).det := fun c => by
    simp [φ, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]; rfl
  have hφk : φ (X ^ k - C z) = (g ^ k - Matrix.scalar (Fin N) z).det := by
    simp [φ, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]; rfl
  have hdet : (g ^ k - Matrix.scalar (Fin N) z).det = (g.charpoly.roots.map fun a => a ^ k - z).prod := by
    rw [← hφk, hfac, map_prod]
    simp only [hφ, det_sub_scalar]
    have hswap : ∀ (S : Finset ℕ) (s : Multiset ℂ) (f : ℕ → ℂ → ℂ),
        ∏ x ∈ S, (s.map (f x)).prod = (s.map fun a => ∏ x ∈ S, f x a).prod := by
      intro S s f
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b s ih => simp [Finset.prod_mul_distrib, ih]
    rw [hswap]; congr 1; apply Multiset.map_congr rfl; intro a _
    have := congrArg (eval a) hfac
    simp [eval_prod] at this; rw [← this]
  rw [Matrix.eval_charpoly, eval_multiset_prod, Multiset.map_map]
  have h1 : (Matrix.scalar (Fin N) z - g ^ k) = -(g ^ k - Matrix.scalar (Fin N) z) := by abel
  rw [h1, Matrix.det_neg, hdet, Fintype.card_fin]
  have : (g.charpoly.roots.map ((fun p => eval z p) ∘ fun a => X - C (a ^ k))) =
      g.charpoly.roots.map fun a => -(a ^ k - z) := by
    apply Multiset.map_congr rfl; intro a _; simp
  rw [this, prod_neg_map, card_roots]

open Polynomial in
theorem trace_pow' (g : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : (g ^ k).trace = (g.charpoly.roots.map (· ^ k)).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [card_roots]
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow g k hk]
  rw [show (g.charpoly.roots.map fun a => X - C (a ^ k)) = ((g.charpoly.roots.map (· ^ k)).map fun a => X - C a) by
    rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

theorem unit_root (g : Matrix (Fin N) (Fin N) ℂ) (hu' : star g * g = 1) (a : ℂ) (ha : a ∈ g.charpoly.roots) :
    star a * a = 1 := by
  have hr : g.charpoly.IsRoot a := (Polynomial.mem_roots (Matrix.charpoly_monic g).ne_zero).1 ha
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have hgv' : g.mulVec v = a • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hgv
    rw [← hgv]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have h1 : dotProduct (star (g.mulVec v)) (g.mulVec v) = dotProduct (star v) v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [show Matrix.conjTranspose g * g = star g * g from rfl, hu', Matrix.one_mulVec]
  rw [hgv', star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  have hS : dotProduct (star v) v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have : (star a * a - 1) * dotProduct (star v) v = 0 := by linear_combination h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hS)

theorem eig (g : Matrix (Fin N) (Fin N) ℂ) (hu : g * star g = 1) (hu' : star g * g = 1) (hdet : g.det = 1) :
    ∃ t : Fin N → ℂˣ, (∏ i, t i = 1) ∧ ∀ k : ℤ, tracePower g k = ∑ i, ((t i ^ k : ℂˣ) : ℂ) := by
  set s := g.charpoly.roots
  have hl : s.toList.length = N := by rw [Multiset.length_toList]; exact card_roots g
  let tc : Fin N → ℂ := fun i => s.toList.get (Fin.cast hl.symm i)
  have hmem : ∀ i, tc i ∈ s := fun i => Multiset.mem_toList.1 (List.get_mem _ _)
  have hsum : ∀ f : ℂ → ℂ, (s.map f).sum = ∑ i, f (tc i) := fun f => by
    conv_lhs => rw [← Multiset.coe_toList s]
    rw [Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hl) _ _ (fun i => by simp [tc])
  have hprod : s.prod = ∏ i, tc i := by
    conv_lhs => rw [← Multiset.coe_toList s]
    rw [Multiset.prod_coe, ← Fin.prod_univ_getElem]
    exact Fintype.prod_equiv (finCongr hl) _ _ (fun i => by simp [tc])
  have hinv : ∀ i, star (tc i) = (tc i)⁻¹ := fun i => eq_inv_of_mul_eq_one_left (unit_root g hu' _ (hmem i))
  have hne : ∀ i, tc i ≠ 0 := fun i h => by
    have := unit_root g hu' _ (hmem i); rw [h, mul_zero] at this; exact zero_ne_one this
  refine ⟨fun i => Units.mk0 (tc i) (hne i), ?_, fun k => ?_⟩
  · ext; simp only [Units.coe_prod, Units.val_mk0, Units.val_one]
    rw [← hprod, ← Matrix.det_eq_prod_roots_charpoly, hdet]
  · unfold tracePower hm; split_ifs with hk
    · rw [trace_pow', hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp [zpow_natCast]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      subst hm
      rw [show (- -(m : ℤ)).toNat = m by omega, ← star_pow, show star (g ^ m) = Matrix.conjTranspose (g ^ m) from rfl,
        Matrix.trace_conjTranspose, trace_pow', hsum, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [zpow_neg, zpow_natCast, star_pow, hinv i]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments

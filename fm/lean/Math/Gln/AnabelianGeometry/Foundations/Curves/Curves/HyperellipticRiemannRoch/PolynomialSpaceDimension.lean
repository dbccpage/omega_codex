import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Independence

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticFunctionSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def Pp {ι : Type u} (S : Finset ι) (a : ι → K) (n : ι → ℕ) : K[X] :=
  ∏ V ∈ S, (X - Polynomial.C (a V)) ^ (n V)

theorem linearFactorProd_ne_zero {ι : Type u} (S : Finset ι) (a : ι → K) (n : ι → ℕ) : Pp S a n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)

theorem linearFactorProduct_natDegree_le {ι : Type u} (S : Finset ι) (a : ι → K) (n : ι → ℕ) :
    (Pp S a n).natDegree ≤ ∑ V ∈ S, n V :=
  by
  unfold Pp
  refine le_trans (natDegree_prod_le S _) (Finset.sum_le_sum fun V _ => ?_)
  refine le_trans natDegree_pow_le ?_
  rw [natDegree_X_sub_C, mul_one]

theorem pow_dvd_linearFactorProd {ι : Type u} (S : Finset ι) (a : ι → K) (n : ι → ℕ) {V : ι} (hV : V ∈ S) :
    (X - Polynomial.C (a V)) ^ (n V) ∣ Pp S a n :=
  Finset.dvd_prod_of_mem _ hV

theorem natDeg_le {n : ℕ} {p : K[X]} (hp : p ∈ degreeLT K (n + 1)) : p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hp
  exact natDegree_le_iff_degree_le.2 hp

instance finiteDimensional_degreeLT (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv K n).symm

theorem finrank_degreeLT (n : ℕ) : Module.finrank K (degreeLT K n) = n :=
  (degreeLTEquiv K n).finrank_eq.trans (Module.finrank_fin_fun K)

variable {f : K[X]}

def phi (Cu : KCurve K F f) (Q : F) (n1 n2 : ℕ) : (degreeLT K n1 × degreeLT K n2) →ₗ[K] F where
  toFun p := (aeval Cu.x (p.1 : K[X]) + aeval Cu.x (p.2 : K[X]) * Cu.y) * Q
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    rw [map_smul, map_smul]
    simp only [Algebra.smul_def, RingHom.id_apply]
    ring

theorem phi_apply (Cu : KCurve K F f) (Q : F) (n1 n2 : ℕ) (p : degreeLT K n1 × degreeLT K n2) :
    phi Cu Q n1 n2 p = (aeval Cu.x (p.1 : K[X]) + aeval Cu.x (p.2 : K[X]) * Cu.y) * Q := rfl

theorem phi_inj [IsAlgClosed K] (Cu : KCurve K F f) (hsq : Squarefree f) (hdeg : 0 < f.natDegree)
    {Q : F} (hQ : Q ≠ 0) (n1 n2 : ℕ) : Function.Injective (phi Cu Q n1 n2) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [phi_apply] at hp
  have h1 := (mul_eq_zero.1 hp).resolve_right hQ
  obtain ⟨h2, h3⟩ := HyperellipticPolynomialBound.indep Cu hsq hdeg _ _ h1
  exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)

theorem phi_finrank [IsAlgClosed K] (Cu : KCurve K F f) (hsq : Squarefree f)
    (hdeg : 0 < f.natDegree) {Q : F} (hQ : Q ≠ 0) (n1 n2 : ℕ) :
    Module.finrank K (LinearMap.range (phi Cu Q n1 n2)) = n1 + n2 := by
  rw [LinearMap.finrank_range_of_inj (phi_inj Cu hsq hdeg hQ n1 n2), Module.finrank_prod,
    finrank_degreeLT, finrank_degreeLT]

end HyperellipticFunctionSpace
end K
end PadicSections

end

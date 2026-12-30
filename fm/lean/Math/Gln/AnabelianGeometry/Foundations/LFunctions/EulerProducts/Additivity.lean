import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.EulerProductOrbits
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.RankOfRoots
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

noncomputable section

namespace PadicSections
namespace G
namespace EulerProductAdditivity

open PowerSeries PadicSections.G.EulerProductSignedSet PadicSections.G.VirtualEigenvalueFunctions₂

variable {k : Type} [Field k]

theorem unitsToFinsupp_add (s t : MonoidAlgebra ℤ kˣ) : toF (s + t) = toF s + toF t := by
  unfold toF; rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]

theorem unitsToFinsupp_zero : toF (0 : MonoidAlgebra ℤ kˣ) = 0 := by
  unfold toF; simp

theorem unitsToFinsupp_single (a : kˣ) (r : ℤ) : toF (MonoidAlgebra.single a r) = Finsupp.single (a : k) r := by
  unfold toF; rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]

theorem euler_add (n n' : k →₀ ℤ) : euler (n + n') = euler n * euler n' := by
  classical
  unfold euler
  rw [Finsupp.prod_add_index (by simp) (by intro a _ m1 m2; rw [neg_add, zpow_add])]

theorem eulerP_add (g : ℕ) (n n' : k →₀ ℤ) : eulerP g (n + n') = eulerP g n * eulerP g n' := by
  classical
  unfold eulerP
  rw [Finsupp.prod_add_index (by simp) (by intro a _ m1 m2; rw [neg_add, zpow_add])]

theorem euler_zero : euler (0 : k →₀ ℤ) = 1 := by simp [euler]

theorem eulerP_zero (g : ℕ) : eulerP g (0 : k →₀ ℤ) = 1 := by simp [eulerP]

theorem euler_single (b : k) (r : ℤ) : euler (Finsupp.single b r) = oneSubU b ^ (-r) := by
  unfold euler; rw [Finsupp.prod_single_index (by simp)]

theorem eulerP_single (g : ℕ) (b : k) (r : ℤ) :
    eulerP g (Finsupp.single b r) = oneSubXPow b g ^ (-r) := by
  unfold eulerP; rw [Finsupp.prod_single_index (by simp)]

def eulerHom : (k →₀ ℤ) →+ Additive (PowerSeries k)ˣ where
  toFun n := Additive.ofMul (euler n)
  map_zero' := by rw [euler_zero]; rfl
  map_add' n n' := by rw [euler_add]; rfl

theorem euler_zsmul (r : ℤ) (n : k →₀ ℤ) : euler (r • n) = euler n ^ r := by
  have := map_zsmul (eulerHom (k := k)) r n
  exact congrArg Additive.toMul this

theorem unitsToFinsupp_zsmul (r : ℤ) (s : MonoidAlgebra ℤ kˣ) : toF (r • s) = r • toF s := by
  unfold toF; rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]

theorem euler_ofMultisetUnits (m : Multiset k) (hm : ∀ b ∈ m, b ≠ 0) :
    euler (toF (ofMultisetUnits m)) = ((m.map fun b => oneSubU b).prod)⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp [ofMultisetUnits_zero, unitsToFinsupp_zero, euler_zero]
  | cons b m ih =>
    rw [ofMultisetUnits_cons_dite, dif_neg (hm b (Multiset.mem_cons_self _ _)), unitsToFinsupp_add, euler_add,
      ih (fun c hc => hm c (Multiset.mem_cons_of_mem hc)), MonoidAlgebra.of_apply, unitsToFinsupp_single,
      euler_single, Multiset.map_cons, Multiset.prod_cons, mul_inv, Units.val_mk0, zpow_neg, zpow_one]

end EulerProductAdditivity
end G
end PadicSections

import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.ModelSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.NormaliserComponents
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open SteinbergForms (Base Cyclic F n ℓ Alg Mat reducedNorm₂ reducedCharpoly baseReducedCharpoly baseReducedNorm unitReducedNorm Ramified)
namespace Iso
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B)

def th : Alg B (Ad F) →ₗ[Ad F] Mat (Ad F) := A.θ
def sg : Mat (Ad F) →ₗ[Ad F] Alg B (Ad F) := A.σ
lemma th_mul (x y) : th A (x * y) = th A x * th A y := A.mul.1 x y
lemma ramifiedCoordinateMap_mul (x y) : sg A (x * y) = sg A x * sg A y := A.mul.2 x y
lemma th_one : th A 1 = cut S 1 • 1 := A.one.1
lemma section_one_eq_cut_smul : sg A 1 = cut S 1 • 1 := A.one.2
lemma coordinates_section_eq_cut_smul (x) : th A (sg A x) = cut S 1 • x := A.inv.1 x
lemma sg_th_eq_cut_smul (x) : sg A (th A x) = cut S 1 • x := A.inv.2 x
lemma cut_th (x) : cut S 1 • th A x = th A x := by rw [← map_smul, ← sg_th_eq_cut_smul A, coordinates_section_eq_cut_smul, ← smul_one_mul, ← th_one A, ← th_mul, one_mul]
lemma cut_smul_section (x) : cut S 1 • sg A x = sg A x := by rw [← one_mul (sg A x), ← smul_mul_assoc, ← section_one_eq_cut_smul, ← ramifiedCoordinateMap_mul, one_mul, one_mul]
lemma off_val (g : G F n) : (off S g).val = 1 + cut S 1 • (g.val - 1) := by
  ext a b : 1; rw [IwahoriNormaliser.off_val, IwahoriNormaliser.cut_eq]; rfl

def IsAwayPartOrdersMap (r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S) : Prop := ∀ x, (r x).1.1.val = 1 + th A (x.val - 1) ∧ (r x).2 = ordersOn₂ S (unitReducedNorm x)

def finiteComponentAlgHom (v : Pl F) : Ad F →ₐ[F] v.adicCompletion F := ⟨pv v, fun x => ((adelic_analysis_basis_statement F).alg x).2.1 v⟩
lemma ords_eq_iff_norm (z : (Ad F)ˣ) (v : S) (j : ℤ) : (ordersOn₂ S z).toAdd v = j ↔ ‖finiteComponentAlgHom v.1 z.val‖ = q v.1 ^ (-j) := by
  rw [← ((adelic_analysis_basis_statement F).nrm v.1 _).2.1]
  have h : Valued.v (finiteComponentAlgHom v.1 z.val) ≠ 0 := (Valuation.ne_zero_iff _).2 (z.isUnit.map _).ne_zero
  change -WithZero.log (Valued.v (finiteComponentAlgHom v.1 z.val)) = j ↔ _
  rw [neg_eq_iff_eq_neg]
  exact ⟨fun e => by rw [← e, WithZero.exp_log h], fun e => by rw [e, WithZero.log_exp]⟩

lemma ramified {v : Pl F} (m : (ℓ : 𝓞 F) ∈ v.asIdeal) (h : SteinbergForms.Hasse.ord v (Cyclic.param B) = -1 ∨ SteinbergForms.Hasse.ord v (Cyclic.param B) = 1) : Ramified B v :=
  .of (h.imp (SteinbergForms.Hasse.isFrobenius.norm_eq_iff m).1.2 (SteinbergForms.Hasse.isFrobenius.norm_eq_iff m).2.2)

end Iso
end GeneralLinearForms.JacquetLanglandsSteinberg

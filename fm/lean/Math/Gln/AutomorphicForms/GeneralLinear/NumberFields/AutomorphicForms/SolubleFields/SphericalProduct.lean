import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ShintaniFormula

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Spherical
open GeneralLinearForms.Main.Top GeneralLinearForms.Steinberg
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {S : Finset (Pl k)} (W : ∀ v : {v // v ∉ S}, AdicGeneralLinear v.1 n → ℂ)

def pr (g : G k n) : ℂ := ∏ᶠ v, W v (gv v.1 g)

variable {W} (f : ∀ v : {v // v ∉ S}, ∀ x ∈ KO v.1 n, ∀ g, W v (g * x) = W v g)
include f
lemma cont : Continuous (pr W) := by
  refine continuous_iff_continuousAt.2 fun g => (continuousAt_const (y := pr W g)).congr ?_
  have : Tendsto (fun h : G k n => g⁻¹ * h) (nhds g) (nhds 1) := (continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)
  filter_upwards [this.eventually ((adelicAnalysis_aux_three_holds k n).opn 1 1 one_pos)] with h hh
  exact finprod_congr fun v => by rw [← f v _ (hh.2.2 v).1, ← map_mul, mul_inv_cancel_left]

variable (o : ∀ v, W v 1 = 1)
include o
lemma fin (g : G k n) : Function.HasFiniteMulSupport fun v => W v (gv v.1 g) :=
  ((eventually_cofinite.1 ((adelicAnalysis_aux_three_holds k n).ae g)).preimage Subtype.val_injective.injOn).subset fun v hv h => hv (by simpa [o] using f v _ h 1)

lemma typ (w : ∀ v : {v // v ∉ S}, Steinberg.IsLocalWhittakerFunction v.1 (W v)) {y : G k n} (g) (hy : Uni y) (h1 : glInfiniteComponent y = 1) (h2 : ∀ v ∈ S, gv v y = 1) :
    pr W (y * g) = psi (sup 0 y) * pr W g := by
  have B := adelic_analysis_basis_statement k
  have M := reductionTheory_matrix_holds (Ad k) n
  have s : ∀ v, pv v (sup 0 y) = sup 0 (gv v y) := fun v => (((M.map _ (pv v)).2.2.2 y).2.1 0).symm
  have s' : pinf (sup 0 y) = sup 0 (glInfiniteComponent y) := (((M.map _ pinf).2.2.2 y).2.1 0).symm
  have u : ∀ v, Uni (gv v y) := fun v => ((reductionTheory_matrix_holds _ n).z0 _).1.2 (((M.map _ (pv v)).2.2.2 y).2.2.1 0 ((M.z0 _).1.1 hy))
  rw [GodementJacquet.WhittakerCharacterFactorisation.psi_prod B adelic_analysis_additive_character S _ fun v hv => by rw [s, h2 v hv, sup_one], s', h1, sup_one,
    Proofs₂.AdelicAdditiveCharacter₃.archAddChar_zero, one_mul, pr, pr, ← finprod_mul_distrib ?_ (fin f o g)]
  · exact finprod_congr fun v => by rw [map_mul, s, w v _ _ (u v)]
  · exact ((eventually_cofinite.1 (B.ae (sup 0 y))).preimage Subtype.val_injective.injOn).subset fun v hv h =>
      hv (GodementJacquet.WhittakerCharacterFactorisation.psi_ev B adelic_analysis_additive_character _ h)

lemma split (u : {v // v ∉ S}) (g : G k n) : ∃ c, ∀ x, pr W (g * finitePlaceEmbedding u.1 x) = W u (gv u.1 g * x) * c := by
  have C := adelicAnalysis_aux_three_holds k n
  refine ⟨∏ᶠ (v) (_ : v ≠ u), W v (gv v.1 g), fun x => ?_⟩
  rw [pr, ← mul_finprod_cond_ne u (fin f o _), map_mul, (C.jF u x).2.1]
  refine congrArg _ (finprod_congr fun v => finprod_congr fun h => ?_)
  rw [map_mul, (C.jF u x).2.2 _ fun e => h (Subtype.ext e), mul_one]

lemma sat (u : {v // v ∉ S}) {a : Multiset ℂ} (c : a.card = n)
    (e : ∀ ϖ, Unif u.1 ϖ → ∀ i ≤ n, ∀ g, hk u.1 (.id _) (blockScalarDiagonal i ϖ) (W u) g = √(q u.1) ^ (i * (n - i)) * a.esymm i * W u g) : Sat u.1 (pr W) a := by
  refine ⟨c, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩ <;> obtain ⟨c, h⟩ := split f o u g <;> have h1 := h 1 <;> rw [map_one, mul_one, mul_one] at h1
  · rw [h, h1, f u x hx]
  · rw [h1, ← mul_assoc, ← e ϖ hϖ i hi, hk, finsum_mem_mul, hecke]
    exact finsum_mem_congr rfl fun x _ => h _

omit f o in
lemma ex_glob (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) {b : Sys k} (hb : ∀ v ∉ S, (b v).card = n ∧ ∀ z ∈ b v, ‖z‖ = 1) :
    ∃ sh : G k n → ℂ, IsSphericalWhittakerOff 1 S b sh := by
  choose W w f o e using fun v : {v // v ∉ S} => ex_loc (v := v.1) ⟨hU.1, fun D hD u hu => hU.2 D hD u (by
    obtain rfl : u = v.1 := by simpa using hu
    exact v.2)⟩ (hb v v.2).1 (Multiset.prod_ne_zero fun h => by simpa using (hb v v.2).2 0 h)
  refine ⟨pr W, fun g h e => finprod_congr fun v => by rw [e v v.2], fun y g hy h1 h2 => ?_, fun u hu => ⟨sat f o ⟨u, hu⟩ (hb u hu).1 (e _), fun z hz => ?_⟩,
    finprod_eq_one_of_forall_eq_one fun v => by rw [map_one, o], cont f⟩
  · rw [Int.cast_one, map_one, one_mul, typ f o w g hy h1 h2]
  · have q1 := HeckeEigenfunctionLastRow.one_lt_q u
    rw [(hb u hu).2 z hz]
    exact ⟨inv_le_one_of_one_le₀ (one_le_pow₀ q1.le), one_le_pow₀ q1.le⟩
end Spherical

theorem s_spherical {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_spherical D := by
  exact Spherical.ex_glob D.unr D.circ

end GeneralLinearForms.OneLevel

import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.OperationsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.NilpotentTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SemisimpleOperations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerParameters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace OperationsLc
open Module ClassesLc BoundedParameterInverseRoots LocalConstantContinuity ParameterSlopeDecomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (hp : PlaceOf t v)
omit [NumberField K] [AdeleTopologyProperties K] in
theorem root (g : CompletionLanglandsSubgroup t) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = sym 1 g := by
  obtain ⟨z, h⟩ := exists_quadratic_eq_zero (a := 1) (b := -sym 1 g) (c := 1) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  have : z ≠ 0 := by rintro rfl; simp at h
  exact ⟨z, this, by field_simp; linear_combination h⟩
include hp
theorem formula (D : WeilDeligne n t) {ρ : Representation ℂ (Weil t) V} {N : End ℂ V} (e : V ≃ₗ[ℂ] Fin n → ℂ) (a : ∀ w x, toLin' (D.r w) (e x) = e (ρ w x)) (b : ∀ x, toLin' D.N (e x) = e (N x))
    (c : Hom ρ ρ chi N) {g : CompletionLanglandsSubgroup t} {z : ℂ} {F H T} (z0 : z ≠ 0) (hz : z + z⁻¹ = sym 1 g) (h : Tri N F H T (nu (1 / 2) g * z)) : D.weilDeligneCharacter g = LinearMap.trace ℂ V (ρ (toWeil g) * T) := by
  have o : N ^ n = 0 := LinearMap.ext fun x => by
    simpa [nil D hp] using (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := e.toLinearMap) (g := N) (g₂ := toLin' D.N) (LinearMap.ext b) n) x).symm
  have q (k : ℕ) : nu (1 / 2) g ^ k = nu (k / 2) g := by rw [nu, nu, ← exp_nat_mul]; congr 1; ring
  have s : (nu (1 / 2) g * z) ^ 2 * chi (toWeil g) = z ^ 2 := by
    rw [mul_pow, q, show ((2 : ℕ) : ℂ) / 2 = (1 : ℕ) by simp, ← chi_pow, pow_one, mul_right_comm, inv_mul_cancel₀ (ne_zero _), one_mul]
  rw [h.trace (mul_ne_zero (nu_ne_zero _ _) z0) (ne_zero _) (c _) o, s]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := ClassicalNewforms.Cheb.spin (one_pow 2) g.1.2 k
  rw [one_pow, one_mul, one_mul, ← sym, ← hz, add_comm, ClassicalNewforms.Cheb.pair (inv_mul_cancel₀ z0)] at this
  simp only [tau_eq, tau, trace_lay_eq_of_equiv (ρ' := rep D.r) c ne_zero e (hom_one.2 a) b, mul_pow, q, mul_assoc, sym, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j l => ?_
  rw [pow_sub₀ z z0 (Finset.mem_range_succ_iff.1 l)]; ring
theorem make {ρ : Representation ℂ (Weil t) V} {N : End ℂ V} (e : V ≃ₗ[ℂ] Fin n → ℂ) (r : Weil t →* Matrix (Fin n) (Fin n) ℂ) (M) (k : Continuous r) (a : ∀ w x, toLin' (r w) (e x) = e (ρ w x)) (b : ∀ x, toLin' M (e x) = e (N x))
    (c : Hom ρ ρ chi N) (s : IsSemisimpleSubspace ρ ⊤) {φ} (h : ∀ g z, z ≠ 0 → z + z⁻¹ = sym 1 g → ∃ F H T, Tri N F H T (nu (1 / 2) g * z) ∧ LinearMap.trace ℂ V (ρ (toWeil g) * T) = φ g) :
    ∃ E : WeilDeligne n t, (∀ w, E.r w = r w) ∧ E.N = M ∧ E.weilDeligneCharacter = φ := by
  let E : WeilDeligne n t := ⟨r, M, k, fun w => toLin'.injective (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [toLin'_mul, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, a, b, c w x, chi_eq]), (semisimple_top_iff (ρ := rep r)).1 (by simpa using s.map (ρ' := rep r) (f := e.toLinearMap) (hom_one.2 a) (by simp))⟩
  refine ⟨E, fun _ => rfl, rfl, funext fun g => ?_⟩
  obtain ⟨z, z0, hz⟩ := root g
  obtain ⟨F, H, T, u, w⟩ := h g z z0 hz
  exact (formula hp E e a b c z0 hz u).trans w
theorem read (D : WeilDeligne n t) {g : CompletionLanglandsSubgroup t} {z : ℂ} (z0 : z ≠ 0) (hz : z + z⁻¹ = sym 1 g) : ∃ F H T, Tri (toLin' D.N) F H T (nu (1 / 2) g * z) ∧ LinearMap.trace ℂ _ (rep D.r (toWeil g) * T) = D.weilDeligneCharacter g :=
  have ⟨F, H, T, h⟩ := exists_tri (nil D hp) _
  ⟨F, H, T, h, (formula hp D (.refl ..) (fun _ _ => rfl) (fun _ => rfl) (hom D) z0 hz h).symm⟩
theorem tw (D : WeilDeligne n t) : IsSumOfUnitaryTwists (rep D.r) ⊤ := by
  obtain ⟨-, θ, -, a, b⟩ := ((s_slopes hp).1 n _).1 ⟨D.r.comp down, D.cont.comp continuous_down, fun _ => rfl⟩
  refine .of (ss D) θ.support (fun x => (nuHom x).comp up) (fun x => θ x ∘ up) (fun x => (a x).imp fun _ h => h.comp up continuous_up) fun w => (trace_toLin'_eq _).trans ((congrFun b (up w)).trans ?_)
  simp [Finsupp.sum, nuHom]
end OperationsLc
open OperationsLc ClassesLc BoundedParameterInverseRoots

theorem c_operations (hp : PlaceOf t v) (P : St_parts t) (C : St_classes t) : Operations t := by
  refine ⟨fun n D => ?_, fun n m D D' => ?_, fun n m D D' => ?_⟩
  · let e := (Pi.basisFun ℂ (Fin n)).dualBasis.equivFun
    have a A x : toLin' Aᵀ (e x) = e ((toLin' A).dualMap x) := by
      ext i
      simp [e, mulVec, dotProduct, LinearMap.pi_apply_eq_sum_univ x (A.col i), show ∀ k : Fin n, (fun j => if k = j then (1 : ℂ) else 0) = Pi.single k 1 from fun k => funext fun j => by simp [Pi.single_apply, eq_comm]]
    refine make hp (ρ := (rep D.r).dual) (N := -(toLin' D.N).dualMap) e ⟨⟨fun w => (D.r w⁻¹)ᵀ, by simp⟩, by simp⟩ _ (D.cont.comp continuous_inv).matrix_transpose (fun w => a _) (by simp [← a])
      (fun w l => LinearMap.ext fun x => by simp [Module.Dual.transpose_apply, hom D w⁻¹ x, -toLin'_apply, ne_zero]) (semisimple_dual₄ (ss D)) fun g z z0 hz => ?_
    obtain ⟨F, H, T, h, u⟩ := read hp D (g := g⁻¹) (inv_ne_zero z0) (by simpa [sym, QuaternionForms.spinChar_inv, add_comm] using hz)
    rw [show nu (1 / 2) g⁻¹ = (nu (1 / 2) g)⁻¹ from map_inv (nuHom _) g, ← mul_inv] at h
    exact ⟨_, _, _, h.dual, (LinearMap.trace_transpose' (T * rep D.r (toWeil g⁻¹))).trans ((LinearMap.trace_mul_comm ..).trans u)⟩
  · let e := (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℂ ℂ).symm.trans (.funCongrLeft ℂ ℂ finSumFinEquiv.symm)
    have a A B x : toLin' (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) (e x) = e ((toLin' A).prodMap (toLin' B) x) := by
      ext i
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> cases x <;> simp [e, mulVec, dotProduct]
    refine make hp (ρ := (rep D.r).prod (rep D'.r)) e ⟨⟨fun w => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (D.r w) 0 0 (D'.r w)), by simp⟩, by simp [fromBlocks_multiply]⟩ _
      ((D.cont.matrix_fromBlocks continuous_const continuous_const D'.cont).matrix_submatrix _ _) (fun w => a _ _) (a _ _) (fun w x => Prod.ext (hom D w _) (hom D' w _)) (semisimple_prod₂ (ss D) (ss D')) fun g z z0 hz => ?_
    obtain ⟨F, H, T, h, u⟩ := read hp D z0 hz
    obtain ⟨F', H', T', h', u'⟩ := read hp D' z0 hz
    exact ⟨_, _, _, h.prod h', (LinearMap.trace_prodMap' ..).trans (congrArg₂ _ u u')⟩
  · obtain ⟨e, a⟩ := exists_kron n m
    refine make hp (ρ := (rep D.r).tprod (rep D'.r)) (N := TensorProduct.map (toLin' D.N) 1 + TensorProduct.map 1 (toLin' D'.N)) e (kronHom D.r D'.r) (kron D.N 1 + kron 1 D'.N)
      (continuous_matrix fun i j => (D.cont.matrix_elem _ _).mul (D'.cont.matrix_elem _ _)) (fun w => a _ _) (by simp [a, Module.End.one_eq_id, -toLin'_apply]) (fun w x => ?_)
      (TensorProduct.map₂_mk_top_top_eq_top ℂ (Fin n → ℂ) (Fin m → ℂ) ▸ ((tw hp D).tensor (tw hp D')).ss) fun g z z0 hz => ?_
    · induction x with
      | tmul y z => simp [hom D w y, hom D' w z, TensorProduct.smul_tmul', -toLin'_apply]
      | add y z p q => simp only [map_add _ y z, map_add, p, q, smul_add]
    obtain ⟨F, H, T, h, u⟩ := read hp D z0 hz
    obtain ⟨F', H', T', h', u'⟩ := read hp D' z0 hz
    exact ⟨_, _, _, h.tensor (mul_ne_zero (nu_ne_zero _ _) z0) h', (congrArg _ (TensorProduct.map_mul ..).symm).trans ((LinearMap.trace_tensorProduct' ..).trans (congrArg₂ _ u u'))⟩

end GeneralLinearForms.LocalBijection

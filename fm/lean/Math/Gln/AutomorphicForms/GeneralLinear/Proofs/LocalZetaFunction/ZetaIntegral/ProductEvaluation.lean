import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.LocalMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem productFunction_vec_eq_ite_prod (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    AdelicProductTestFunction P Ψ b (MatrixZetaIntegrals.vec y.val) = if ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y) then b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ P, Ψ u (mg u y) else 0 := by
  unfold AdelicProductTestFunction
  simp only [inv_iff, mv_vec, pinf_comp_vec_eq_vec_ginf]

theorem localTestFamily_of_notMem (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (hu : u ∉ T) :
    PsW (n := n) v T M N χ (IK v (pv v M.val)) u = IK u (pv u M.val) := by
  unfold PsW
  by_cases h : u = v
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h, if_neg hu]

theorem localTestFamily_of_mem (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (u : Pl k) (hu : u ∈ T) (h : u ≠ v) :
    PsW (n := n) v T M N χ Ψ u = DetCharacterTestFunction χ u (pv u N.val) := by
  unfold PsW
  rw [Function.update_of_ne h, if_pos hu]

theorem prod_PsW_eq_mul_prod (v : Pl k) (T P : Finset (Pl k)) (hv : v ∈ P) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ Ψ' : Mx n (v.adicCompletion k) → ℂ) (m : ∀ u : Pl k, Mx n (u.adicCompletion k)) (c : ℂ)
    (h : Ψ' (m v) = c * Ψ (m v)) : ∏ u ∈ P, PsW v T M N χ Ψ' u (m u) = c * ∏ u ∈ P, PsW v T M N χ Ψ u (m u) := by
  rw [← Finset.mul_prod_erase P _ hv, ← Finset.mul_prod_erase P (fun u => PsW v T M N χ Ψ u (m u)) hv]
  have e : ∀ u ∈ P.erase v, PsW v T M N χ Ψ' u (m u) = PsW v T M N χ Ψ u (m u) := by
    intro u hu
    unfold PsW
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu), Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [Finset.prod_congr rfl e]
  unfold PsW
  rw [Function.update_self, Function.update_self, h, mul_assoc]

theorem productFunction_congruenceIndicator_eq_ite (hb : AdeleComponentProperties k) (v : Pl k) (T P : Finset (Pl k)) (hv : v ∈ P) (M N : (Ad k)ˣ) (hM : ‖pv v M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    AdelicProductTestFunction P (PsW v T M N χ (IK v (pv v M.val))) b (MatrixZetaIntegrals.vec y.val) = if y ∈ CongruenceSetAt v n (pv v M.val) then AdelicProductTestFunction P (PsW v T M N χ fun _ => 1) b (MatrixZetaIntegrals.vec y.val) else 0 := by
  rw [productFunction_vec_eq_ite_prod, productFunction_vec_eq_ite_prod, prod_PsW_eq_mul_prod v T P hv M N χ (fun _ => 1) (IK v (pv v M.val)) (fun u => mg u y) (if gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) then 1 else 0)
    (by rw [congruenceIndicator_localMatrix_eq_ite hb v _ hM, mul_one])]
  by_cases h : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)
  · rw [if_pos h, one_mul, if_pos (show y ∈ CongruenceSetAt v n (pv v M.val) from h)]
  · rw [if_neg h, zero_mul, mul_zero, if_neg (show ¬ y ∈ CongruenceSetAt v n (pv v M.val) from h)]; simp

theorem prod_eval (hb : AdeleComponentProperties k) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ) (y : G k n) :
    ∏ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u (mg u y) =
      if (∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)) ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val) then ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ else 0 := by
  rw [Finset.prod_union hd]
  have e1 : ∏ u ∈ S, PsW v T M N χ (IK v (pv v M.val)) u (mg u y) = if ∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0 := by
    rw [Finset.prod_congr rfl fun u hu => by rw [localTestFamily_of_notMem v T M N χ u (Finset.disjoint_left.1 hd hu), congruenceIndicator_localMatrix_eq_ite hb u _ (hM u hu)], Finset.prod_ite_zero]
    simp
  have e2 : ∏ l ∈ T, PsW v T M N χ (IK v (pv v M.val)) l (mg l y) =
      if ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val) then ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ else 0 := by
    rw [Finset.prod_congr rfl fun l hl => by rw [localTestFamily_of_mem v T M N χ _ l hl (fun e => Finset.disjoint_left.1 hd hv (e ▸ hl)), Tch_mg_eq_ite], Finset.prod_ite_zero]
  rw [e1, e2]
  by_cases h1 : ∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)
  · by_cases h2 : ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul]
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions

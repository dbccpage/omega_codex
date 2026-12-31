import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localTestFunction_of_mem (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (u : Pl k) (hu : u ∈ V) :
    SeveralPlaceTestFunctions V T M N χ Ψ u = Ψ u := by
  unfold SeveralPlaceTestFunctions; rw [if_pos hu]

theorem restrictedTestFunction_apply_of_mem (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (u : Pl k) (hu : u ∉ V) (hT : u ∈ T) :
    SeveralPlaceTestFunctions V T M N χ Ψ u = DetCharacterTestFunction χ u (pv u N.val) := by
  unfold SeveralPlaceTestFunctions; rw [if_neg hu, if_pos hT]

theorem prod_localTestFunction_eq_ite (hb : AdeleComponentProperties k) (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ) (y : G k n) :
    ∏ u ∈ V, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y) = if ∀ u ∈ V, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0 := by
  rw [Finset.prod_congr rfl fun u hu => by rw [localTestFunction_of_mem V T M N χ _ u hu, congruenceIndicator_localMatrix_eq_ite hb u _ (hM u hu)], Finset.prod_ite_zero]
  simp

theorem prod_eval (hb : AdeleComponentProperties k) (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ) (y : G k n) :
    ∏ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y) =
      if (∀ u ∈ V, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)) ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val) then ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ else 0 := by
  rw [Finset.prod_union hd, prod_localTestFunction_eq_ite hb V T M N hM χ y]
  have e2 : ∏ l ∈ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) l (mg l y) =
      if ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val) then ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ else 0 := by
    rw [Finset.prod_congr rfl fun l hl => by rw [restrictedTestFunction_apply_of_mem V T M N χ _ l (Finset.disjoint_right.1 hd hl) hl, Tch_mg_eq_ite], Finset.prod_ite_zero]
  rw [e2]
  by_cases h1 : ∀ u ∈ V, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)
  · by_cases h2 : ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul]
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]

theorem schwartzBruhat_localTestFunction_eq_ite (hb : AdeleComponentProperties k) (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val))) b (MatrixZetaIntegrals.vec y.val) = if y ∈ AvV V n M then AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) else 0 := by
  rw [productFunction_vec_eq_ite_prod, productFunction_vec_eq_ite_prod, Finset.prod_union hd, Finset.prod_union hd, prod_localTestFunction_eq_ite hb V T M N hM χ y]
  have e1 : ∏ u ∈ V, SeveralPlaceTestFunctions V T M N χ (fun _ _ => 1) u (mg u y) = 1 := Finset.prod_eq_one fun u hu => by rw [localTestFunction_of_mem V T M N χ _ u hu]
  have e2 : ∏ l ∈ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) l (mg l y) = ∏ l ∈ T, SeveralPlaceTestFunctions V T M N χ (fun _ _ => 1) l (mg l y) :=
    Finset.prod_congr rfl fun l hl => by rw [restrictedTestFunction_apply_of_mem V T M N χ _ l (Finset.disjoint_right.1 hd hl) hl, restrictedTestFunction_apply_of_mem V T M N χ _ l (Finset.disjoint_right.1 hd hl) hl]
  rw [e1, e2]
  by_cases h : ∀ u ∈ V, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)
  · rw [if_pos h, if_pos (show y ∈ AvV V n M from h)]
  · rw [if_neg h, zero_mul, mul_zero, if_neg (show ¬ y ∈ AvV V n M from h)]; simp

theorem chi_one (hb : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (V T : Finset (Pl k)) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ)
    (htr : IsTrivialAtInfinityAndOn₂ ∅ χ) (hv : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) (hun : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u)) (y : G k n) (hK : ∀ u, gv u y ∈ KO u n) :
    χ (GeneralLinearGroup.det y) * ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ = 1 := by
  have e1 : χ (GeneralLinearGroup.det y * ∏ l ∈ T, (io l (GeneralLinearGroup.det (gv l y)))⁻¹) = χ (GeneralLinearGroup.det y) * ∏ l ∈ T, (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ := by
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_inv]; rfl
  rw [← e1]
  refine hP k χ ∅ (fun u => if u ∈ V then ζ u else e u) hχ htr _ fun u _ => ?_
  have hz : pv u (GeneralLinearGroup.det y * ∏ l ∈ T, (io l (GeneralLinearGroup.det (gv l y)))⁻¹ : (Ad k)ˣ).val =
      (gv u y).val.det * if u ∈ T then ((GeneralLinearGroup.det (gv u y))⁻¹).val else 1 := by
    rw [Units.val_mul, map_mul, component_det_eq_det_component₂, component_prod hc T (fun l => GeneralLinearGroup.det (gv l y))]
  rw [hz]
  by_cases hT : u ∈ T
  · rw [if_pos hT]
    have : (gv u y).val.det * ((GeneralLinearGroup.det (gv u y))⁻¹).val = 1 := (GeneralLinearGroup.det (gv u y)).mul_inv
    rw [this]
    exact ⟨norm_one, Or.inr rfl⟩
  · rw [if_neg hT, mul_one]
    refine ⟨GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb u _ (hK u), Or.inl ?_⟩
    by_cases huv : u ∈ V
    · simp only [if_pos huv]; exact hv u huv
    · simp only [if_neg huv]
      exact hun u fun h => (Finset.mem_union.1 h).elim huv hT

theorem avV_meas (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (V : Finset (Pl k)) (M : (Ad k)ˣ) : MeasurableSet (AvV V n M : Set (G k n)) := by
  have e : (AvV V n M : Set (G k n)) = ⋂ u, ⋂ (_ : u ∈ V), gv u ⁻¹' (PrincipalCongruenceSubgroup₉ u n (pv u M.val)) := by ext y; simp [AvV]
  rw [e]
  exact (isClosed_iInter fun u => isClosed_iInter fun _ => (kl_closed hb u _).preimage (hc.cont.2.2 u)).measurableSet

theorem step5 [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1)
    (hMd : ∀ u ∉ V ∪ T, ‖pv u M.val‖ = 1) (hlv : ∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1)
    (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ) (htr : IsTrivialAtInfinityAndOn₂ ∅ χ) (hav : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) (hun : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u))
    (b : (Fin (n * n) → EE k) → ℂ) (Pj : G k n → ℂ) (w : ℂ) :
    ∫ y in IntegralAwayFrom (V ∪ T), (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) * (Pj y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
      ∫ y in {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)}, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y) ∂Measure.haar := by
  have hsub : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} ⊆ IntegralAwayFrom (V ∪ T) := fun y hy u _ => (hy.1 u).1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (integrationDomain_measurableSet hb (hc k n) _) hsub (fun y hy => by
    rw [prod_eval hb V T hd M N hM χ y, if_neg (fun h => hy.2 ((mem_d1 hb V T M N hMd hlv y hy.1).1 h))]; simp)]
  refine setIntegral_congr_fun (d1_meas hb (hc k n) T M N) fun y hy => ?_
  show (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) * (Pj y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) = _
  rw [prod_eval hb V T hd M N hM χ y, if_pos ((mem_d1 hb V T M N hMd hlv y (hsub hy)).2 hy)]
  have h1 := chi_one hb hc hP V T χ e ζ hχ htr hav hun y (fun u => (hy.1 u).1)
  linear_combination (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y)) * h1

end GeneralLinearForms.Proofs₂.GodementJacquetRightSide

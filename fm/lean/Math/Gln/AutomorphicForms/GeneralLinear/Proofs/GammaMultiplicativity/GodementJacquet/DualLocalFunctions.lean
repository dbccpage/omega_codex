import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def DualLocalTestFunction (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ :=
  fun u => if u ∈ V then fun x => r u * IK u (pv u M.val) x else LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ (fun _ _ => 0) u)

theorem dualLocalTestFunction_V (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) (u : Pl k) (hu : u ∈ V) :
    DualLocalTestFunction (n := n) V T M N χ μ r u = fun x => r u * IK u (pv u M.val) x := by simp only [DualLocalTestFunction, if_pos hu]

theorem dualLocalTestFunction_T (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) (l : Pl k) (hV : l ∉ V) (hl : l ∈ T) :
    DualLocalTestFunction (n := n) V T M N χ μ r l = PsT N χ μ l := by simp only [DualLocalTestFunction, SeveralPlaceTestFunctions, PsT, if_neg hV, if_pos hl]

theorem char_det_mul_prod_localCharacter_inv_eq_one (hb : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (V T : Finset (Pl k)) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ)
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
    rw [Units.val_mul, map_mul, component_det₂, component_prod hc T (fun l => GeneralLinearGroup.det (gv l y))]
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

theorem H0_eqV (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∈ V, al u = 1) (b' : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y = b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * ((∏ u ∈ V, r u * if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0) *
      ∏ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i)) := by
  unfold GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0
  rw [Finset.prod_union hd]
  congr 2
  · refine Finset.prod_congr rfl fun u hu => ?_
    have harg : (fun i j => (al u).val * (gv u y).val j i : Mx n (u.adicCompletion k)) = fun i j => (gv u y).val j i := by
      funext i j; simp [hal u hu]
    rw [dualLocalTestFunction_V V T M N χ μ r u hu, harg]
    show r u * IK u _ (fun i j => (gv u y).val j i) = _
    rw [congruenceIndicator_transpose Bs C u _ (hM u hu)]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [dualLocalTestFunction_T V T M N χ μ r l (Finset.disjoint_right.1 hd hl) hl]

theorem keyV (Bs : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ)
    (htr : IsTrivialAtInfinityAndOn₂ ∅ χ) (hv : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) (hun : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j)
    (y : G k n) (hK : y ∈ IntegralAwayFrom (V ∪ T)) (hA : y ∈ AvV V n M) :
    (∏ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i)) * conj (χ (GeneralLinearGroup.det y)) = fT T al (PsT N χ μ) χ y := by
  by_cases h : ∀ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i) ≠ 0
  · have hKO : ∀ u, gv u y ∈ KO u n := fun u => by
      by_cases huv : u ∈ V
      · exact (hA u huv).1
      by_cases huT : u ∈ T
      · obtain ⟨κ, hκ, h'⟩ := hs u huT _ (h u huT)
        have : gv u y = tG κ := by
          apply Units.ext
          apply Matrix.ext
          intro i j
          exact mul_left_cancel₀ (al u).ne_zero (h' j i)
        rw [this]; exact (kl_tr (hc k n) hκ).1
      · exact hK u (fun h' => (Finset.mem_union.1 h').elim huv huT)
    have h1 := char_det_mul_prod_localCharacter_inv_eq_one Bs hc hP V T χ e ζ hχ htr hv hun y hKO
    rw [Finset.prod_inv_distrib] at h1
    have h2 : χ (GeneralLinearGroup.det y) = ∏ l ∈ T, cu χ l (GeneralLinearGroup.det (gv l y)) := by
      have hne : (∏ l ∈ T, cu χ l (GeneralLinearGroup.det (gv l y))) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
      exact (mul_inv_eq_one₀ hne).1 h1
    simp only [fT, fl]
    rw [Finset.prod_mul_distrib, h2, map_prod]
  · push Not at h
    obtain ⟨l, hl, h0⟩ := h
    rw [Finset.prod_eq_zero hl h0, zero_mul, fT, Finset.prod_eq_zero hl (by simp [fl, h0])]

end GeneralLinearForms.Proofs₂.GodementJacquetLeftSide

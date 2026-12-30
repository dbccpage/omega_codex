import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.IntegrationDomain

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def DualLocalFunction (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : ℂ) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ :=
  Function.update (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (fun _ => 0) u)) v fun x => r * IK v (pv v M.val) x

def PsT (N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ :=
  fun l => LocalMatrixFourierTransform₂ l (μ l) (DetCharacterTestFunction χ l (pv l N.val))

def H0 (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ) (y : G k n) : ℂ :=
  b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * ∏ u ∈ P, Ψ u (fun i j => (al u).val * (gv u y).val j i)

theorem dualLocalFunction_self (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : ℂ) :
    DualLocalFunction (n := n) v T M N χ μ r v = fun x => r * IK v (pv v M.val) x := by simp [DualLocalFunction]

theorem dualLocalFunction_of_mem (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : ℂ) (l : Pl k) (hl : l ∈ T) (h : l ≠ v) :
    DualLocalFunction (n := n) v T M N χ μ r l = PsT N χ μ l := by
  simp only [DualLocalFunction, Function.update_of_ne h, PsT, localTestFamily_of_mem v T M N χ _ l hl h]

theorem dualLocalFunction_of_notMem (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : ℂ) (u : Pl k) (hu : u ∉ T) (h : u ≠ v) :
    DualLocalFunction (n := n) v T M N χ μ r u = LocalMatrixFourierTransform₂ u (μ u) (IK u (pv u M.val)) := by
  simp only [DualLocalFunction, Function.update_of_ne h, PsW, if_neg hu]

theorem congruenceIndicator_transpose (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) (t : u.adicCompletion k) (ht : ‖t‖ < 1) (x : GL (Fin n) (u.adicCompletion k)) :
    IK u t (fun i j => x.val j i) = if x ∈ PrincipalCongruenceSubgroup₉ u n t then 1 else 0 := by
  unfold IK
  refine if_congr ((ball_kl Bs u t ht (tG x)).trans ⟨fun h => ?_, kl_tr C⟩) rfl rfl
  have := kl_tr C h; rwa [transposeGL_transposeGL₂] at this

theorem H0_eq (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M N : (Ad k)ˣ) (hM : ‖pv v M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : ℂ) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∈ S, al u = 1) (b' : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    H0 (S ∪ T) (DualLocalFunction v T M N χ μ r) al b' y = b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * ((r * if gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) then 1 else 0) *
      (∏ u ∈ S.erase v, LocalMatrixFourierTransform₂ u (μ u) (IK u (pv u M.val)) (gv u y).valᵀ) * ∏ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i)) := by
  have harg : ∀ u ∈ S, (fun i j => (al u).val * (gv u y).val j i : Mx n (u.adicCompletion k)) = fun i j => (gv u y).val j i := fun u hu => by
    funext i j; simp [hal u hu]
  have hvt : DualLocalFunction v T M N χ μ r v (fun i j => (al v).val * (gv v y).val j i) = r * if gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) then 1 else 0 := by
    rw [dualLocalFunction_self, harg v hv]
    show r * IK v _ (fun i j => (gv v y).val j i) = _
    rw [congruenceIndicator_transpose Bs C v _ hM]
  unfold H0
  rw [Finset.prod_union hd, ← Finset.mul_prod_erase S _ hv, hvt]
  congr 2
  · congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have huS := Finset.mem_of_mem_erase hu
    rw [dualLocalFunction_of_notMem v T M N χ μ r u (Finset.disjoint_left.1 hd huS) (Finset.ne_of_mem_erase hu), harg u huS]
    rfl
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [dualLocalFunction_of_mem v T M N χ μ r l hl (fun h => Finset.disjoint_left.1 hd hv (h ▸ hl))]

theorem key (Bs : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (v : Pl k) (S T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) (hχ : IsChar χ)
    (htr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ) (hv : IsUnramifiedWithValueAt χ v ζ) (hun : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j)
    (y : G k n) (hK : y ∈ IntegralAwayFrom (S ∪ T)) (hA : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)) :
    (∏ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i)) * conj (χ (GeneralLinearGroup.det y)) = fT T al (PsT N χ μ) χ y := by
  by_cases h : ∀ l ∈ T, PsT N χ μ l (fun i j => (al l).val * (gv l y).val j i) ≠ 0
  · have hKO : ∀ u ∉ S.erase v, gv u y ∈ KO u n := fun u hu => by
      by_cases huv : u = v
      · subst huv; exact hA.1
      by_cases huT : u ∈ T
      · obtain ⟨κ, hκ, h'⟩ := hs u huT _ (h u huT)
        have : gv u y = tG κ := by
          apply Units.ext
          apply Matrix.ext
          intro i j
          exact mul_left_cancel₀ (al u).ne_zero (h' j i)
        rw [this]; exact (kl_tr (hc k n) hκ).1
      · exact hK u (fun h' => (Finset.mem_union.1 h').elim (fun hS => hu (Finset.mem_erase.2 ⟨huv, hS⟩)) huT)
    have h1 := chi_one Bs hc hP v S T χ e ζ hχ htr hv hun y hKO
    rw [Finset.prod_inv_distrib] at h1
    have h2 : χ (GeneralLinearGroup.det y) = ∏ l ∈ T, cu χ l (GeneralLinearGroup.det (gv l y)) := by
      have hne : (∏ l ∈ T, cu χ l (GeneralLinearGroup.det (gv l y))) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
      exact (mul_inv_eq_one₀ hne).1 h1
    simp only [fT, fl]
    rw [Finset.prod_mul_distrib, h2, map_prod]
  · push Not at h
    obtain ⟨l, hl, h0⟩ := h
    rw [Finset.prod_eq_zero hl h0, zero_mul, fT, Finset.prod_eq_zero hl (by simp [fl, h0])]

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral

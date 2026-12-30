import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DualEulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.LocalMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localTestFunction_of_mem (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) {u : Pl k} (hu : u ∈ V) :
    SeveralPlaceTestFunctions V T M N χ Ψ u = Ψ u := by simp only [SeveralPlaceTestFunctions, if_pos hu]

theorem localTestFunction_of_not_mem (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) {u : Pl k} (hu : u ∉ V) :
    SeveralPlaceTestFunctions V T M N χ Ψ u = if u ∈ T then DetCharacterTestFunction χ u (pv u N.val) else IK u (pv u M.val) := by simp only [SeveralPlaceTestFunctions, if_neg hu]

theorem schwartzBruhat_localTestFunction_eq_prod_mul (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (P : Finset (Pl k)) (hV : V ⊆ P)
    (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → Ad k) : AdelicProductTestFunction P (SeveralPlaceTestFunctions V T M N χ Ψ) b x = (∏ u ∈ V, Ψ u (mv u x)) * AdelicProductTestFunction P (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) b x := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · have e : ∏ u ∈ P, SeveralPlaceTestFunctions V T M N χ Ψ u (mv u x) = ∏ u ∈ P, (if u ∈ V then Ψ u (mv u x) else 1) * SeveralPlaceTestFunctions V T M N χ (fun _ _ => 1) u (mv u x) :=
      Finset.prod_congr rfl fun u _ => by
        by_cases hu : u ∈ V
        · rw [localTestFunction_of_mem _ _ _ _ _ _ hu, localTestFunction_of_mem _ _ _ _ _ _ hu, if_pos hu, mul_one]
        · rw [localTestFunction_of_not_mem _ _ _ _ _ _ hu, localTestFunction_of_not_mem _ _ _ _ _ _ hu, if_neg hu, one_mul]
    rw [e, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hV]; ring
  · rw [mul_zero]

theorem schwartzBruhat_vanishing_condition (v : Pl k) (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (P : Finset (Pl k)) (hv : v ∈ V) (hvP : v ∈ P)
    (b : (Fin (n * n) → EE k) → ℂ) : Nov v (AdelicProductTestFunction P (SeveralPlaceTestFunctions (n := n) V T M N χ fun _ _ => 1) b) := by
  intro x x' h1 h2
  unfold AdelicProductTestFunction
  have hc : (∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1) ↔ (∀ u ∉ P, ∀ i, ‖pv u (x' i)‖ ≤ 1) := by
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun i => ?_
    rw [h2 u (fun h => hu (h ▸ hvP)) i]
  have hp : ∏ u ∈ P, SeveralPlaceTestFunctions (n := n) V T M N χ (fun _ _ => 1) u (mv u x) = ∏ u ∈ P, SeveralPlaceTestFunctions (n := n) V T M N χ (fun _ _ => 1) u (mv u x') := by
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases h : u = v
    · subst h; simp only [localTestFunction_of_mem _ _ _ _ _ _ hv]
    · have : mv (n := n) u x = mv u x' := by funext a b; exact h2 u h _
      rw [this]
  rw [hp, h1]; simp only [hc]

theorem schwartzBruhat_eq_zero_of_det_eq_zero (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (P : Finset (Pl k))
    (b : (Fin (n * n) → EE k) → ℂ) (l : Pl k) (hl : l ∈ T) (hlP : l ∈ P) (hlv : l ∉ V) (x : Matrix (Fin n) (Fin n) (Ad k)) (hx : pv l x.det = 0) :
    AdelicProductTestFunction P (SeveralPlaceTestFunctions V T M N χ Ψ) b (MatrixZetaIntegrals.vec x) = 0 := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hlP ?_)
    rw [localTestFunction_of_not_mem _ _ _ _ _ _ hlv, if_pos hl]
    unfold DetCharacterTestFunction
    rw [dif_neg]
    intro hu
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [det_localMatrix_vec, hx] at this
    exact not_isUnit_zero this
  · rfl

theorem localFourier_localTestFunction (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k))
    (r : Pl k → ℂ) (hF : ∀ u ∈ V, LocalMatrixFourierTransform₂ u (μ u) (Ψ u) = fun x => r u * IK u (pv u M.val) x) :
    (fun u => if u ∈ V then fun x => r u * IK u (pv u M.val) x else LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ (fun _ _ => 0) u)) = fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ u) := by
  funext u
  by_cases h : u ∈ V
  · rw [if_pos h, localTestFunction_of_mem _ _ _ _ _ _ h, hF u h]
  · rw [if_neg h, localTestFunction_of_not_mem _ _ _ _ _ _ h, localTestFunction_of_not_mem _ _ _ _ _ _ h]

theorem PsV_mem_TsF (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ)
    (hΨ : ∀ u ∈ V, Ψ u ∈ TsF (u.adicCompletion k) n) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) :
    ∀ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ Ψ u ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  by_cases h : u ∈ V
  · rw [localTestFunction_of_mem _ _ _ _ _ _ h]; exact hΨ u h
  · have h2 := (Finset.mem_union.1 hu).resolve_left h
    rw [localTestFunction_of_not_mem _ _ _ _ _ _ h, if_pos h2]; exact hT u h2

theorem isLocallyConstant_localTestFunction (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ)
    (hΨ : ∀ u ∈ V, IsLocallyConstant (Ψ u)) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) :
    ∀ u ∈ V ∪ T, IsLocallyConstant (SeveralPlaceTestFunctions V T M N χ Ψ u) := by
  intro u hu
  by_cases h : u ∈ V
  · rw [localTestFunction_of_mem _ _ _ _ _ _ h]; exact hΨ u h
  · have h2 := (Finset.mem_union.1 hu).resolve_left h
    rw [localTestFunction_of_not_mem _ _ _ _ _ _ h, if_pos h2]; exact (hT u h2).1

theorem ind_l (hb : AdeleComponentProperties k) (l : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ l, ‖pv u M.val‖ < 1) (y : G k n) :
    (AvV l n M).indicator (fun _ => (1 : ℂ)) y = ∏ u ∈ l, IK u (pv u M.val) (gv u y).val := by
  have e : ∏ u ∈ l, IK u (pv u M.val) (gv u y).val = ∏ u ∈ l, if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then (1 : ℂ) else 0 :=
    Finset.prod_congr rfl fun u hu => GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions.congruenceIndicator_localMatrix_eq_ite hb u _ (hM u hu) y
  rw [e, Finset.prod_ite_zero, Finset.prod_const_one, Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

theorem schwartzBruhat_list_aux (hb : AdeleComponentProperties k) (V T l : Finset (Pl k)) (hl : l ⊆ V) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (P : Finset (Pl k)) (hV : V ⊆ P) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    (∏ u ∈ V \ l, Ψ u (gv u y).val) * (AvV l n M).indicator (fun _ => (1 : ℂ)) y * AdelicProductTestFunction P (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val)
      = AdelicProductTestFunction P (SeveralPlaceTestFunctions V T M N χ fun u => if u ∈ l then IK u (pv u M.val) else Ψ u) b (MatrixZetaIntegrals.vec y.val) := by
  have e2 : ∏ u ∈ V, (if u ∈ l then IK u (pv u M.val) else Ψ u) (mv u (MatrixZetaIntegrals.vec y.val)) = (∏ u ∈ V \ l, Ψ u (gv u y).val) * ∏ u ∈ l, IK u (pv u M.val) (gv u y).val := by
    rw [← Finset.prod_sdiff hl]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.mem_sdiff.1 hu).2, localMatrix_vec_eq]
    · exact Finset.prod_congr rfl fun u hu => by rw [if_pos hu, localMatrix_vec_eq]
  rw [schwartzBruhat_localTestFunction_eq_prod_mul V T M N χ (fun u => if u ∈ l then IK u (pv u M.val) else Ψ u) P hV, e2, ind_l hb l M (fun u hu => hM u (hl hu))]

theorem evV {ι : Type} (V : Finset ι) (p : ι → ℂ → Prop) (h : ∀ u ∈ V, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → p u s) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ u ∈ V, p u s := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ u hu => absurd hu (Finset.notMem_empty u)⟩
  | insert a V' ha ih =>
    obtain ⟨σ1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨σ2, h2⟩ := ih fun u hu => h u (Finset.mem_insert_of_mem hu)
    refine ⟨max σ1 σ2, fun s hs u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact h1 s (lt_of_le_of_lt (le_max_left _ _) hs)
    · exact h2 s (lt_of_le_of_lt (le_max_right _ _) hs) u hu

theorem pnz (v : Pl k) (hq : 1 < q v) (P : ℂ[X]) (hP : P ≠ 0) (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → P.eval (ζ * qs v s) ≠ 0 := by
  obtain ⟨δ, hδ, hs⟩ := LocalIntegralShift.small P hP
  have hL : 0 < Real.log (q v) := Real.log_pos hq
  have hq0 : 0 < q v := by linarith
  refine ⟨-Real.log δ / Real.log (q v), fun s h2 => hs _ ?_ ?_⟩
  · refine mul_ne_zero (fun h => by simp [h] at hζ) ?_
    rw [LocalIntegralShift.qsE v hq0]; exact Complex.exp_ne_zero _
  · rw [norm_mul, hζ, one_mul, norm_qs_eq_exp v hq0, ← Real.lt_log_iff_exp_lt hδ]
    rw [div_lt_iff₀ hL] at h2
    linarith

theorem nzV (V : Finset (Pl k)) (hq : ∀ u ∈ V, 1 < q u) (A : ℂ → ℂ) (hA : Differentiable ℂ A) (hA0 : A ≠ 0) (P : Pl k → ℂ[X]) (hP : ∀ u ∈ V, P u ≠ 0) (ζ : Pl k → ℂ)
    (hζ : ∀ u ∈ V, ‖ζ u‖ = 1) (σ : ℝ) : ∃ s : ℂ, σ < s.re ∧ (∀ u ∈ V, (P u).eval (ζ u * qs u s) ≠ 0) ∧ A s ≠ 0 := by
  obtain ⟨σ', h'⟩ := evV V (fun u s => (P u).eval (ζ u * qs u s) ≠ 0) fun u hu => pnz u (hq u hu) (P u) (hP u hu) (ζ u) (hζ u hu)
  by_contra hn
  push Not at hn
  exact hA0 (entire_eq_zero_of_eq_zero_on_halfPlane A hA (max σ σ') fun s hs => hn s (lt_of_le_of_lt (le_max_left _ _) hs) (h' s (lt_of_le_of_lt (le_max_right _ _) hs)))

import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.FiniteTranslateSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionOnPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.DeepCharacters GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem psi_cont (C : AdelicGLComponentProperties k n) (u : Pl k) {Ψ : Mx n (u.adicCompletion k) → ℂ} (h : Ψ ∈ TsF (u.adicCompletion k) n) : Continuous fun y : G k n => Ψ (gv u y).val := by
  have h1 : Continuous fun y : G k n => ((gv u y).val : Matrix (Fin n) (Fin n) (u.adicCompletion k)) := Units.continuous_val.comp (C.cont.2.2 u)
  exact h.1.continuous.comp h1

theorem localComponent_mul_localEmbedding_of_ne (C : AdelicGLComponentProperties k n) {u x : Pl k} (h : x ≠ u) (y : G k n) (z : GL (Fin n) (u.adicCompletion k)) : gv x (y * finitePlaceEmbedding u z) = gv x y := by
  rw [map_mul, (C.jF u z).2.2 x h, mul_one]

theorem localDomain_insert (u : Pl k) (V : Finset (Pl k)) (M : (Ad k)ˣ) : AvV (insert u V) n M = AvV V n M ∩ CongruenceSetAt u n (pv u M.val) := by
  ext y
  simp only [AvV, CongruenceSetAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
  exact and_comm

theorem localDomain_empty (M : (Ad k)ˣ) : AvV (∅ : Finset (Pl k)) n M = Set.univ := by
  ext y; simp [AvV]

theorem ind_insert (u : Pl k) (V : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k n) : (AvV (insert u V) n M).indicator (fun _ => (1 : ℂ)) y =
    (AvV V n M).indicator (fun _ => (1 : ℂ)) y * (CongruenceSetAt u n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y := by
  rw [localDomain_insert]
  by_cases h1 : y ∈ AvV V n M <;> by_cases h2 : y ∈ CongruenceSetAt u n (pv u M.val) <;> simp [Set.indicator, h1, h2]

theorem ind_inv (C : AdelicGLComponentProperties k n) {u x : Pl k} (h : u ≠ x) (t : u.adicCompletion k) (y : G k n) (z : GL (Fin n) (x.adicCompletion k)) :
    (CongruenceSetAt u n t).indicator (fun _ => (1 : ℂ)) (y * finitePlaceEmbedding x z) = (CongruenceSetAt u n t).indicator (fun _ => (1 : ℂ)) y := by
  have e : (y * finitePlaceEmbedding x z ∈ CongruenceSetAt u n t) ↔ y ∈ CongruenceSetAt u n t := by
    show gv u (y * finitePlaceEmbedding x z) ∈ PrincipalCongruenceSubgroup₉ u n t ↔ gv u y ∈ PrincipalCongruenceSubgroup₉ u n t
    rw [localComponent_mul_localEmbedding_of_ne C h]
  by_cases h1 : y ∈ CongruenceSetAt u n t
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (e.2 h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 => h1 (e.1 h2))]

theorem ind [TrivialFieldCondition k] [AdeleTopologyProperties k] (hc : AdelicAnalysis.St_cmp) (hs : LocalZetaFunction.St_side) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (f : Form k) (φ : G k f.n → ℂ) (M : (Ad k)ˣ) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hcl : InCuspidalClass f φ)
    (V : Finset (Pl k)) : (∀ u ∈ V, ‖pv u M.val‖ < 1) → (∀ u ∈ V, IsSimpleVector u M φ) →
  ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (ζ : Pl k → ℂ) (Γ : G k f.n → ℂ) (w : ℂ), IsChar χ → (∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) → Measurable Γ → (∀ u ∈ V, ∀ y x, Γ (y * finitePlaceEmbedding u x) = Γ y) → (f.n : ℝ) ≤ w.re →
  ∀ Ψ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, (∀ u ∈ V, Ψ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ u)) →
  (∀ l ⊆ V, Integrable (fun y : G k f.n => (∏ u ∈ V \ l, Ψ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * Γ y * exp (w.re * lnd y)) Measure.haar) →
  ∫ y, (∏ u ∈ V, Ψ u (gv u y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
    c * (∏ u ∈ V, ∑' e : ℤ, ζ u ^ e * qe u f.n (w - (f.n - 1) / 2) e * tc u (μ u) (Ψ u) φ e) * ∫ y in AvV V f.n M, Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar := by
  induction V using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨1, one_ne_zero, ?_⟩
    intro χ ζ Γ w _ _ _ _ _ Ψ _ _
    simp only [localDomain_empty, Finset.prod_empty, one_mul, Measure.restrict_univ]
  | insert u V hu ih =>
    intro h1 h2
    obtain ⟨c', hc', H'⟩ := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx)) (fun x hx => h2 x (Finset.mem_insert_of_mem hx))
    have := hμ u
    have mu := Finset.mem_insert_self u V
    obtain ⟨c0, hc0, H0⟩ := hs k u (μ u) f φ M hcl (h1 u mu) (h2 u mu)
    refine ⟨c0 * c', mul_ne_zero hc0 hc', ?_⟩
    intro χ ζ Γ w hχ hζ hΓ hinv hw Ψ hΨ hint
    have C := hc k f.n
    have hne : ∀ x ∈ V, x ≠ u := fun x hx e => hu (e ▸ hx)
    have mA : MeasurableSet (CongruenceSetAt u f.n (pv u M.val) : Set (G k f.n)) := GeneralLinearForms.Proofs₂.LocalIntegralOneSide.congruenceAtPlace_measurableSet C _
    have A := H0 χ (ζ u) (fun y => (∏ x ∈ V, Ψ x (gv x y).val) * Γ y) w hχ (hζ u mu)
      ((continuous_finsetProd _ fun x hx => psi_cont C x (hΨ x (Finset.mem_insert_of_mem hx)).1).measurable.mul hΓ)
      (fun y x => by
        rw [hinv u mu]
        congr 1
        exact Finset.prod_congr rfl fun a ha => by rw [localComponent_mul_localEmbedding_of_ne C (hne a ha)])
      hw (Ψ u) (hΨ u mu).1 (hΨ u mu).2
      ((hint ∅ (Finset.empty_subset _)).congr (Eventually.of_forall fun y => by
        simp only [localDomain_empty, Finset.sdiff_empty, Finset.prod_insert hu, Set.indicator_univ]
        ring))
    have B := H' χ ζ (fun y => (CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y) w hχ (fun x hx => hζ x (Finset.mem_insert_of_mem hx))
      ((measurable_const.indicator mA).mul hΓ)
      (fun x hx y z => by
        rw [hinv x (Finset.mem_insert_of_mem hx)]
        congr 1
        exact ind_inv C (hne x hx).symm _ y z)
      hw Ψ (fun x hx => hΨ x (Finset.mem_insert_of_mem hx))
      (fun l hl => (hint (insert u l) (Finset.insert_subset_insert u hl)).congr (Eventually.of_forall fun y => by
        simp only [ind_insert, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hu]
        ring))
    have e1 : ∀ y : G k f.n, (∏ x ∈ insert u V, Ψ x (gv x y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) =
        Ψ u (gv u y).val * ((∏ x ∈ V, Ψ x (gv x y).val) * Γ y) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := fun y => by
      rw [Finset.prod_insert hu]; ring
    simp only [e1]
    rw [A, ← integral_indicator mA]
    have e2 : (CongruenceSetAt u f.n (pv u M.val)).indicator (fun y : G k f.n => (∏ x ∈ V, Ψ x (gv x y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) =
        fun y => (∏ x ∈ V, Ψ x (gv x y).val) * ((CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := by
      funext y
      by_cases h : y ∈ CongruenceSetAt u f.n (pv u M.val) <;> simp [Set.indicator, h]
    rw [e2, B, Finset.prod_insert hu, localDomain_insert, ← setIntegral_indicator mA]
    have e3 : (CongruenceSetAt u f.n (pv u M.val)).indicator (fun y : G k f.n => Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) =
        fun y => (CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := by
      funext y
      by_cases h : y ∈ CongruenceSetAt u f.n (pv u M.val) <;> simp [Set.indicator, h]
    rw [e3]
    ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_side → ZetaIntegralSeveralPlaces := by
  intro _ hc _ hs k _ _ _ _ V μ f φ M hμ hcl h1 h2
  exact ind hc hs μ f φ M hμ hcl V h1 h2

end GeneralLinearForms.Proofs₂.LocalZetaInductionOnPlaces

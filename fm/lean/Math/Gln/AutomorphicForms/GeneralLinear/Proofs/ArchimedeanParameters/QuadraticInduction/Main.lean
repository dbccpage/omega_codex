import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.SingleParameter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem e1 (a b : ℝ) : ([((0 : ℤ), I * (a : ℂ))] : List CharacterEntry).map (fun y => y + ((0 : ℤ), I * (b : ℂ))) = [(0, I * ((a + b : ℝ) : ℂ))] := by
  simp [mul_add]

theorem main : GodementJacquet.ExistsUnramifiedHeckeCharacters → RankOneArchimedeanLists → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → ArchimedeanParameters.St_sum → CMQuadraticCharacterExists → ArchimedeanParameters.TwistedFormSatakeParameters → ArchimedeanListsOfTwist → WhittakerExponentBound.St_cS → TotallyRealArchimedeanIdentification → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → WeakLiftUnitary → St_pi := by
  intro hhk hil1 hmod hcs hsum heta htw hilW hcS harR hchf hlun h0 hA hL F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' hμ hμ' h2
  obtain ⟨A₀, hA₀⟩ := harR F
  obtain ⟨Tη, η, e, hO, hQ, hηL⟩ := heta h0 hA hL F K A₀ A' μ μ' hμ hμ' h2 (fun n τ e => (hA₀ n τ).2 e)
  obtain ⟨σ, hσ⟩ := exists_equiv_place_embedding_eq A A₀
  have hη : IsArchimedeanParameterList μ A η fun _ => [(1, 0)] := local_parameter_comp_perm μ A A₀ σ hσ η _ hηL
  obtain ⟨ρ, hρ⟩ := exists_equiv_component_symm A
  obtain ⟨t, ht, hN⟩ := hhk F
  let t' : (F →+* ℂ) → ℝ := fun i => t (ρ.symm i)
  have ht' : Function.Injective t' := ht.comp ρ.symm.injective
  obtain ⟨χ1, κ1, hc1, ha1, hk1⟩ := hN 1
  obtain ⟨θ1, θ1', z1, hn1, hn1', hS1, hS1', hl1, hl1', hz1⟩ :=
    single hil1 hmod hcs hsum htw hilW hcS hchf hlun hL F K A A' μ μ' hμ hμ' h2 Tη η e hO.1 hQ hη ρ hρ _ χ1 κ1 hc1 ha1 hk1
  obtain ⟨χ0, κ0, hc0, ha0, hk0⟩ := hN 0
  obtain ⟨θ0, θ0', z0, hn0, hn0', hS0, hS0', hl0, hl0', hz0⟩ :=
    single hil1 hmod hcs hsum htw hilW hcS hchf hlun hL F K A A' μ μ' hμ hμ' h2 Tη η e hO.1 hQ hη ρ hρ _ χ0 κ0 hc0 ha0 hk0
  obtain ⟨π, hπ⟩ := bij t' ht' z1 (by simpa [t'] using hz1)
  have hl1a : IsArchimedeanParameterList μ A θ1 fun i => [(0, I * (t' i : ℂ))] := by simpa [t'] using hl1
  have hl1b : IsArchimedeanParameterList μ' A' θ1' fun w => [(0, I * (t' (π.symm w) : ℂ))] := by
    have : (fun w => [((0 : ℤ), z1 w)]) = fun w => [((0 : ℤ), I * (t' (π.symm w) : ℂ))] := funext fun w => by rw [hπ w]
    rwa [this] at hl1'
  have hz : ∀ w, z0 w = 0 := by
    intro w
    have : z0 w ∈ ∑ w, ({z0 w} : Multiset ℂ) := Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩
    rw [← hz0, Multiset.mem_sum] at this
    obtain ⟨τ, -, hτ⟩ := this
    simpa using hτ
  refine ⟨π, t', ht', fun N => ?_⟩
  induction N with
  | zero =>
    refine ⟨θ0, θ0', κ0, hn0, hn0', hS0, hS0', by simpa using hl0, ?_⟩
    have : (fun w => [((0 : ℤ), z0 w)]) = fun w => [((0 : ℤ), I * ((((0 : ℕ) : ℝ) * t' (π.symm w) : ℝ) : ℂ))] := funext fun w => by rw [hz w]; simp
    rwa [this] at hl0'
  | succ N ih =>
    obtain ⟨θ, θ', κ, hn, hn', hS, hS', hl, hl'⟩ := ih
    obtain ⟨g, hgn, hg⟩ := htw F θ θ1 hn1
    obtain ⟨g', hgn', hg'⟩ := htw K θ' θ1' hn1'
    have hc : ∀ x : ℝ, ((N : ℝ) * x + x : ℝ) = (((N + 1 : ℕ) : ℝ) * x : ℝ) := fun x => by push_cast; ring
    refine ⟨g, g', fun v => κ v * κ1 v, hgn.trans hn, hgn'.trans hn', fun v => by simpa using hg v _ _ (hS v) (hS1 v), ?_, ?_, ?_⟩
    · filter_upwards [hS', hS1'] with w a b
      simpa [characterBaseChange, mul_pow] using hg' w _ _ a b
    · have := hilW F ℝ (F →+* ℂ) A μ θ g θ1 _ (fun i => (0, I * (t' i : ℂ))) hμ hl hl1a
        (Eventually.of_forall fun v => ⟨_, _, hS v, hS1 v, hg v _ _ (hS v) (hS1 v)⟩)
      simp_rw [e1, hc] at this
      exact this
    · have := hilW K ℂ (InfinitePlace K) A' μ' θ' g' θ1' _ (fun w => (0, I * (t' (π.symm w) : ℂ))) hμ' hl' hl1b
        (by filter_upwards [hS', hS1'] with w a b; exact ⟨_, _, a, b, hg' w _ _ a b⟩)
      simp_rw [e1, hc] at this
      exact this

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem

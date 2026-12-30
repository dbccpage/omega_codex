import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.RankOneForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem single (hil1 : RankOneArchimedeanLists) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : St_cs) (hsum : ArchimedeanParameters.St_sum) (htw : ArchimedeanParameters.TwistedFormSatakeParameters) (hilW : ArchimedeanListsOfTwist) (hcS : WhittakerExponentBound.St_cS)
    (hchf : ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm) (hlun : WeakLiftUnitary) (hL : PrimeBaseChange)
    (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K]
    (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) (hμ : IsSelfDualMeasure μ) (hμ' : IsSelfDualMeasure μ') (h2 : Module.finrank F K = 2)
    (Tη : Finset (Pl F)) (η : Form F) (e : Pl F → ℂ) (hP : Par η Tη (SatakeSystemBackground.ch e)) (hQ : QuadLaw K e Tη) (hη : IsArchimedeanParameterList μ A η fun _ => [(1, 0)])
    (ρ : (F →+* ℂ) ≃ (F →+* ℂ)) (hρ : ∀ τ y, cT τ (A.E.symm y) = y (ρ τ)) (s : (F →+* ℂ) → ℝ)
    (χ : (Ad F)ˣ →* ℂ) (κ : Pl F → ℂ) (hχ : IsChar χ) (hA : AtT s χ) (hκ : ∀ v, IsUnramifiedWithValueAt χ v (κ v)) :
    ∃ (θ : Form F) (θ' : Form K) (z : InfinitePlace K → ℂ), θ.n = 1 ∧ θ'.n = 1 ∧ (∀ v, Sat v θ.φ {κ v}) ∧ (∀ᶠ w in cofinite, Sat w θ'.φ {characterBaseChange K κ w}) ∧
      IsArchimedeanParameterList μ A θ (fun i => [(0, I * (s (ρ.symm i) : ℂ))]) ∧ IsArchimedeanParameterList μ' A' θ' (fun w => [(0, z w)]) ∧
      ∑ i, ({I * (s (ρ.symm i) : ℂ)} : Multiset ℂ) = ∑ w, {z w} := by
  let θ : Form F := ⟨1, one_pos, fun g => χ (GeneralLinearGroup.det g), (hchf F χ hχ).1⟩
  have hS : ∀ v, Sat v θ.φ {κ v} := fun v => (hchf F χ hχ).2 v _ (hκ v)
  have hθL : IsArchimedeanParameterList μ A θ (fun i => [(0, I * (s (ρ.symm i) : ℂ))]) := by
    refine hil1 F ℝ (F →+* ℂ) A μ θ (fun i => (0, I * (s (ρ.symm i) : ℂ))) hμ rfl fun i t g => ?_
    show χ (GeneralLinearGroup.det (g * jA A i t)) = _ * χ (GeneralLinearGroup.det g)
    have := tr_law A ρ hρ s χ hA (ρ.symm i) t
    rw [ρ.apply_symm_apply] at this
    rw [map_mul, map_mul, this, mul_comm]
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, hBk, -, hOv, hN, hd, hd', hSm, hSm'⟩ := hcS F K 2 Tη ∅ Nat.prime_two
  obtain ⟨Y, hY⟩ := hL F K N (V ∪ T) (V' ∪ T') (fun _ hre _ => hre F (Or.inl inferInstance)) (h2 ▸ Nat.prime_two) hN hd hd' hSm hSm' θ (SatakeSystemBackground.ch κ) (fun v _ => hS v)
  have hU : Y.Unitary := hlun F K θ Y (ev_of ∅ fun v _ => ⟨_, hS v⟩) (ev_of (V' ∪ T') fun w hw => ⟨_, hS _, hY w hw⟩)
  obtain ⟨θ', hn', hS'⟩ := one_mem Y (V' ∪ T') (characterBaseChange K κ) hU (fun w hw => by simpa [SatakeSystemBackground.ch, characterBaseChange] using hY w hw)
  obtain ⟨M', 𝒰, -, hCS, hne, -⟩ := hcs K θ' (V' ∪ T') (fun w => {characterBaseChange K κ w}) hS'
  obtain ⟨L', hL', -⟩ := hmod K ℂ μ' (InfinitePlace K) A' 1 θ' M' 𝒰 hμ' (Or.inl rfl) hCS hne
  have hx : ∀ w, ∃ a, L' w = [a] := fun w => List.length_eq_one_iff.1 (by rw [hL'.1 w, hn'])
  choose x hx using hx
  obtain rfl : L' = fun w => [x w] := funext hx
  obtain ⟨g, hgn, hg⟩ := htw F η θ rfl
  have hgL := hilW F ℝ (F →+* ℂ) A μ η g θ _ (fun i => (0, I * (s (ρ.symm i) : ℂ))) hμ hη hθL
    (ev_of Tη fun v hv => ⟨_, κ v, hP v hv, hS v, hg v _ _ (hP v hv) (hS v)⟩)
  have hsub : ∀ v, v ∉ V ∪ T → v ∉ Tη := fun v hv h => hv (hBk h)
  have hN2 : 2 ≤ N := by
    have h6 : (6 : ℤ) ∣ (N : ℤ) := (dvd_mul_right 6 _).trans hd
    have := Int.le_of_dvd (by omega) h6
    omega
  have hN2' : DeepCharacters.IsPlacesOverModulus N (V ∪ T) := ⟨hN2, hSm⟩
  have key := hsum F K A A' μ μ' hμ hμ' h2 N (V ∪ T) (V' ∪ T') η e θ' (fun w => {characterBaseChange K κ w}) ⟨2, ![θ, g], fun _ => 0⟩ (fun w => [x w])
    ![fun i => [(0, I * (s (ρ.symm i) : ℂ))], fun i => ([(1, 0)] : List CharacterEntry).map fun y => y + (0, I * (s (ρ.symm i) : ℂ))]
    hN2' ⟨hN2, hSm'⟩ hOv (fun v hv => hP v (hsub v hv)) (fun v hv => hQ v (hsub v hv)) hη hS'
    (fun v hv => ⟨![{κ v}, {e v * κ v}], fun j => by
        fin_cases j
        · exact hS v
        · simpa [SatakeSystemBackground.ch] using hg v _ _ (hP v (hsub v hv)) (hS v), by
        rw [ind_q κ e Tη hQ v (hsub v hv)]; simp [Fin.sum_univ_two]⟩)
    hL' (fun j => by
      fin_cases j
      · exact hθL
      · exact hgL)
  have key2 : ∑ τ, (({I * (s (ρ.symm τ) : ℂ)} : Multiset ℂ) + {I * (s (ρ.symm τ) : ℂ)}) = ∑ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)}) := by
    simpa [Fin.sum_univ_two] using key
  obtain ⟨h0, hz⟩ := ms (fun τ => s (ρ.symm τ)) x key2
  refine ⟨θ, θ', fun w => (x w).2, rfl, hn', hS, ev_of _ hS', hθL, ?_, hz⟩
  have : (fun w => [x w]) = fun w => [((0 : ℤ), (x w).2)] := funext fun w => by rw [← h0 w]
  rwa [this] at hL'

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem

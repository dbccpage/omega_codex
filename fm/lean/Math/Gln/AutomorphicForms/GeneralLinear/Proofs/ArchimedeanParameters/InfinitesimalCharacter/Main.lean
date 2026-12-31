import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InfinitesimalCharacter.ShiftedRoots

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterInfinitesimalCharacter₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq ind_congr ev_of)
open GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum (multiset_map_finset_sum₂₇)

theorem stepN (hsum : ArchimedeanParameters.St_sum) (htw : TwistedFormSatakeParameters) (hilW : ArchimedeanListsOfTwist) (hcS : WhittakerExponentBound.St_cS) (hchar : AdelicAnalysis.St_char)
    {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K]
    (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) (hSD : IsSelfDualMeasure μ) (hSD' : IsSelfDualMeasure μ') (hfin : Module.finrank F K = 2)
    (η : Form F) (κ : Pl F → ℂ) (T₀ : Finset (Pl F)) (e : Form K) (Y : RealIsobaricSum F) (L' : InfinitePlace K → List CharacterEntry) (L : Fin Y.r → (F →+* ℂ) → List CharacterEntry)
    (hPη : Par η T₀ (SatakeSystemBackground.ch κ)) (hQL : QuadLaw K κ T₀) (hLη : IsArchimedeanParameterList μ A η (fun _ => [(1, 0)]))
    (hcl : ∀ᶠ v in cofinite, ∃ b : Sys K, (∀ w, w.under (𝓞 F) = v → Sat w e.φ (b w)) ∧ Y.HasIsobaricSatakeParameters v (ind K b v)) (hLe : IsArchimedeanParameterList μ' A' e L') (hLY : ∀ j, IsArchimedeanParameterList μ A (Y.f j) (L j))
    (θ : Form F) (θ' : Form K) (κN : Pl F → ℂ) (hθ1 : θ.n = 1) (hθ1' : θ'.n = 1) (hS : ∀ v, Sat v θ.φ {κN v}) (hS' : ∀ᶠ w in cofinite, Sat w θ'.φ {characterBaseChange K κN w})
    (c : (F →+* ℂ) → ℂ) (c' : InfinitePlace K → ℂ) (hLθ : IsArchimedeanParameterList μ A θ fun τ => [(0, c τ)]) (hLθ' : IsArchimedeanParameterList μ' A' θ' fun w => [(0, c' w)]) :
    ∑ τ, (∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (Y.x j : ℂ))).map (· + c τ) =
      ∑ w, ((L' w : Multiset CharacterEntry).map (rA ℂ) + (L' w : Multiset CharacterEntry).map (rB ℂ)).map (· + c' w) := by
  obtain ⟨B1, hB1⟩ := ev_fin hcl
  obtain ⟨B2, hB2⟩ := ev_fin hS'
  obtain ⟨M0, N, V, T, V', T', fd, fd', -, -, -, -, -, hBk, hBK, hOv, hN0, hd, -, hT, hT'⟩ := hcS F K 2 (T₀ ∪ B1) B2 Nat.prime_two
  have h2N : 2 ≤ N := by
    obtain ⟨d, hd⟩ := hd
    have : (N : ℤ) = 6 * (discr F * d) := by rw [hd]; ring
    generalize discr F * d = x at this
    omega
  have hκ0 : ∀ v, κN v ≠ 0 := fun v h0 => by
    obtain ⟨_, -, -, h⟩ := (hchar F).1 θ
    have := (h v _ (hS v)).2
    rw [Multiset.prod_singleton, h0, norm_zero] at this
    exact zero_ne_one this
  have sT0 : ∀ v ∉ V ∪ T, v ∉ T₀ := fun v hv h => hv (hBk (Finset.mem_union_left _ h))
  have sB1 : ∀ v ∉ V ∪ T, v ∉ B1 := fun v hv h => hv (hBk (Finset.mem_union_right _ h))
  have sB2 : ∀ w ∉ V' ∪ T', w ∉ B2 := fun w hw h => hw (hBK h)
  let b : Sys K := fun w => if h : w.under (𝓞 F) ∉ B1 then (hB1 _ h).choose w else 0
  have hb1 : ∀ w : Pl K, w.under (𝓞 F) ∉ B1 → Sat w e.φ (b w) := fun w h => by
    simp only [b, h, not_false_eq_true, dif_pos]; exact (hB1 _ h).choose_spec.1 w rfl
  have hb2 : ∀ v ∉ B1, Y.HasIsobaricSatakeParameters v (ind K b v) := fun v hv => by
    rw [ind_congr b (hB1 v hv).choose v fun w hw => by subst hw; simp only [b, hv, not_false_eq_true, dif_pos]]
    exact (hB1 v hv).choose_spec.2
  obtain ⟨eN, -, heN⟩ := htw K e θ' hθ1'
  choose g _ hg using fun j => htw F (Y.f j) θ hθ1
  have hw1 : ∀ w ∉ V' ∪ T', Sat w e.φ (b w) ∧ Sat w θ'.φ {characterBaseChange K κN w} ∧ Sat w eN.φ ((b w).map (· * characterBaseChange K κN w)) := fun w hw => by
    have h1 := hb1 w (sB1 _ fun h => hw ((hOv w).2 h))
    exact ⟨h1, hB2 w (sB2 w hw), heN w _ _ h1 (hB2 w (sB2 w hw))⟩
  have hLeN : IsArchimedeanParameterList μ' A' eN fun w => (L' w).map fun y => y + (0, c' w) :=
    hilW K ℂ (InfinitePlace K) A' μ' e eN θ' L' (fun w => (0, c' w)) hSD' hLe hLθ' (ev_of (V' ∪ T') fun w hw => ⟨_, _, hw1 w hw⟩)
  have hLg : ∀ j, IsArchimedeanParameterList μ A (g j) fun τ => (L j τ).map fun y => y + (0, c τ) := fun j =>
    hilW F ℝ (F →+* ℂ) A μ (Y.f j) (g j) θ (L j) (fun τ => (0, c τ)) hSD (hLY j) hLθ (ev_of B1 fun v hv => by
      obtain ⟨bb, h1, -⟩ := hb2 v hv
      exact ⟨_, _, h1 j, hS v, hg j v _ _ (h1 j) (hS v)⟩)
  have := hsum F K A A' μ μ' hSD hSD' hfin N (V ∪ T) (V' ∪ T') η κ eN (fun w => (b w).map (· * characterBaseChange K κN w)) ⟨Y.r, g, Y.x⟩
    (fun w => (L' w).map fun y => y + (0, c' w)) (fun j τ => (L j τ).map fun y => y + (0, c τ)) ⟨h2N, hT⟩ ⟨h2N, hT'⟩ hOv
    (fun v hv => hPη v (sT0 v hv)) (fun v hv => hQL v (sT0 v hv)) hLη (fun w hw => (hw1 w hw).2.2)
    (fun v hv => by
      obtain ⟨bb, h1, h2⟩ := hb2 v (sB1 v hv)
      refine ⟨fun i => (bb i).map (· * κN v), fun i => hg i v _ _ (h1 i) (hS v), ?_⟩
      rw [← ind_mul κN b v (hκ0 v), h2, multiset_map_finset_sum₂₇]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Multiset.map_map, Function.comp, mul_right_comm]) hLeN hLg
  simp only [lsL, lsR] at this
  simp only [multiset_map_finset_sum₂₇]
  exact this

theorem main : ArchimedeanParameters.St_sum → TwistedFormSatakeParameters → ArchimedeanListsOfTwist → GodementJacquet.ImaginaryShiftsSeparateMultisets → WhittakerExponentBound.St_cS → NumberFieldPlaces.St_up → NumberFieldPlaces.St_q1 → AdelicAnalysis.St_char → SatakeUniqueness.SatakeParametersUnique₂ → InductionPlaceByPlaceComparison := by
  intro hsum htw hilW hsep hcS _ _ hchar _ F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' π t hSD hSD' hfin hPi η κ T₀ e Y L' L hPη hQL hLη hcl hLe hLY τ
  have := hsep (F →+* ℂ) t (fun τ => ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (Y.x j : ℂ)))
    (fun τ => (L' (π τ) : Multiset CharacterEntry).map (rA ℂ) + (L' (π τ) : Multiset CharacterEntry).map (rB ℂ)) hPi.inj fun N => by
      obtain ⟨θ, θ', κN, h1, h1', hS, hS', hL1, hL2⟩ := hPi.ex N
      rw [stepN hsum htw hilW hcS hchar A A' μ μ' hSD hSD' hfin η κ T₀ e Y L' L hPη hQL hLη hcl hLe hLY θ θ' κN h1 h1' hS hS' _ _ hL1 hL2,
        ← Equiv.sum_comp π]
      simp only [Equiv.symm_apply_apply]
  exact congrFun this τ

end GeneralLinearForms.Proofs₂.ParameterInfinitesimalCharacter₂

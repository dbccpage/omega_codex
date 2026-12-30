import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PlaceChoice.AwayFromPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.EntireIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleCountConverseStep
open GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanRankinSelberg

theorem card_lsm_eq_card_evm {k : Type} [Field k] [NumberField k] {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (p0 : ArchimedeanParameterAssignment P) {S : Finset (Pl k)} (mm : Multiset (ℝ × Form k × Sys k))
    (h : MembersHaveParameters mm S) (τ : k →+* ℂ) (v : Pl k) (hv : v ∉ S) : (lsm mm P τ).card = (shiftedSatakeUnion mm v).card := by
  simp only [lsm, shiftedSatakeUnion, Multiset.card_bind]
  congr 1
  refine Multiset.map_congr rfl fun x hx => ?_
  simp only [Function.comp, shR, Multiset.card_map]
  rw [(p0.re _ τ (eig (h x hx))).1, (h x hx v hv).1]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.FiniteOrderInStripsRules → AdelicAnalysis.St_char → ArchimedeanWhittaker.St_wf → ArchimedeanParameters.ModelWhittakerSquareIntegrability → ArchimedeanParameters.St_nz → EigenvectorFromZeros.St_two → EigenvectorFromZeros.St_pi2 → GodementJacquet.ExistsMapOfFamily → ArchimedeanConverse.UnitaryHaarProbabilityExists → ArchimedeanConverse.FinitePartFunctionalEquation → ArchimedeanConverse.St_ent → ArchimedeanConverse.AdditiveCharacterUnramifiedOffFinite → ArchimedeanConverse.AuxiliaryAutomorphicStatement → ArchimedeanConverse.ConverseDataPreparation → ArchimedeanConverse.ConverseDataAutomorphy → ArchimedeanConverse.AutomorphicFamilyModerateGrowth → ArchimedeanConverse.WhittakerSpaceInclusion → ArchimedeanConverse.WhittakerFunctionalComparison → ArchimedeanConverse.St_outS → ArchimedeanConverse.GodementJacquetDenominatorsExist → ArchimedeanConverse.EntireClassFunctionOrderBound → GammaPoleCount.RankinSelbergFinitePartsExist → GammaPoleCount.ConverseForIsobaricSum := by
  intro hb hfo hchar hwf hun hnz h2 hpi hph hnuK hLa0 hent hunB hE hprep haut hfwG hspc hyp496 hout hL2 hcls hzsp F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ env hF S mm RR n hPm hn hev hRR hO τ s
  obtain ⟨⟨f0, -⟩, -, -, hA, -, hPP, -, -, hOdd, hQ, hIsL⟩ := env
  obtain ⟨j, hjd⟩ : ∃ j, j = (RR τ).count (0, -s) := ⟨_, rfl⟩
  rw [← hjd]
  by_cases hj : j = 0
  · rw [hj]; exact Nat.zero_le _
  have sdR := SelfDualMeasureReal.sdR
  have hgA : ∀ n τ, (gA A τ : G F n →* GL (Fin n) ℝ) = gr τ := fun n τ => (hA n τ).1
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have h0 : 0 < m := by omega
  have hcard : ∀ v ∉ S, (ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm) v).card = m + 1 := fun v hv => by
    show (shiftedSatakeUnion mm v + (shiftedSatakeUnion mm v).map _).card = _
    rw [Multiset.card_add, Multiset.card_map, (hev v hv).1]; omega
  obtain ⟨v₀, hv₀⟩ := off h2 hF S
  have hmm : mm ≠ 0 := by
    rintro rfl
    have := hcard v₀ hv₀
    simp [ArchimedeanConverse.dbl, shiftedSatakeUnion] at this
  obtain ⟨β, S₁, hβ, hAG⟩ := hE F A P T η κ S mm (m + 1) hgA hPP.isl hOdd hPm hmm hcard
  obtain ⟨B, hB⟩ := hunB F
  obtain ⟨B', hB'⟩ := hunB K
  obtain ⟨N, Ss, Ss', u₀, hSN, hu₀, hsub, hB's⟩ := exists_place_sets_of_degree_gt_one h2 K hF (S ∪ T ∪ S₁ ∪ B ∪ {v₀}) B'
  have sS : S ⊆ Ss.erase u₀ := fun v hv => hsub (by simp [hv])
  have sT : T ⊆ Ss.erase u₀ := fun v hv => hsub (by simp [hv])
  have sS₁ : S₁ ⊆ Ss.erase u₀ := fun v hv => hsub (by simp [hv])
  have sB : B ⊆ Ss.erase u₀ := fun v hv => hsub (by simp [hv])
  have hne : (Ss.erase u₀).Nonempty := ⟨v₀, hsub (by simp)⟩
  have sE : Ss.erase u₀ ⊆ Ss := Finset.erase_subset _ _
  have hUn : GeneralLinearForms.WhittakerRays.IsUnramifiedCharacterOff (1 : F) (Ss.erase u₀ : Finset (Pl F)) := unramified_mono (Finset.coe_subset.2 sB) hB
  obtain ⟨Φ₀, hΦ₀⟩ := hAG (Ss.erase u₀) sS₁ hUn
  have hbd : ∀ u ∉ Ss.erase u₀, ∀ z ∈ ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm) u, (q u ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u ^ 2 := fun u hu z hz => by
    have hS : u ∉ S := fun h => hu (sS h)
    rcases Multiset.mem_add.1 hz with h | h
    · exact (hev u hS).2 z h
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 h
      rw [norm_mul, quad_norm hQ u fun h => hu (sT h), mul_one]; exact (hev u hS).2 w hw
  obtain ⟨sh, a₁, b₁, 𝒢, δ, ϖ₀, hPk⟩ := hprep F A m Ss u₀ (ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm)) β Φ₀ hm2 hgA hu₀ hne hUn (fun τ => (hβ τ).1) hbd hΦ₀
  obtain ⟨u, u', ϖ, ϖ', p, f, f', Pp, dd, hTwo⟩ := two h2 hpi hF m hSN.1 hSN.2.2.2.1
  obtain ⟨R, L₀, hR, hRτ⟩ := lists RR τ (0, -s)
  replace hRτ : R τ = L₀ ++ List.replicate j ((0 : ℤ), -s) := by rw [hjd]; convert hRτ
  have hRlen : ∀ τ', 2 * (R τ').length = m + 1 := fun τ' => by
    have e := congrArg Multiset.card (hRR τ').2
    simp only [pR, Multiset.card_map] at e
    rw [← Multiset.coe_card, hR τ', e, card_lsm_eq_card_evm hPP.p0 mm hPm τ' v₀ hv₀, (hev v₀ hv₀).1]; exact hm
  have hBth : ∀ τ', Bth (β τ') (pR (R τ')) := fun τ' => by
    rw [hR τ', (hRR τ').2]; exact (hβ τ').2
  have hNic := nice hfo hchar hwf hun hnuK hzsp hLa0 hent F A P Ss _ m h0 β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ R hgA hPP.p0 hPP.isl hPk (fun τ' => ⟨by rw [hR τ']; exact (hRR τ').1, hRlen τ', hBth τ'⟩)
    fun φ b hφ ht hp => by
      simp only [hR]
      exact hO Ss (sS.trans sE) ⟨sT.trans sE, N, Ss', hSN, unramified_mono (Finset.coe_subset.2 hB's) hB'⟩ φ b (by omega) ht hp
  obtain ⟨shT, af, hShf, hWt, haf, hAut⟩ := haut F A m h0 Ss _ β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ u u' ϖ ϖ' p f f' Pp dd R hm2 (prodAt f0 hSN.1 hSN.2.2.2.1) hPk hTwo hRlen hNic
  have hUnT : GeneralLinearForms.WhittakerRays.IsUnramifiedCharacterOff (1 : F) (insert u (insert u' Ss) : Finset (Pl F)) :=
    unramified_mono (Finset.coe_subset.2 ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) hPk.un
  have hFw := hfwG F m _ _ shT af R hUnT hShf hRlen hWt haf hAut
  obtain ⟨Θ, hΘ⟩ := hph F _ m af _ hFw
  obtain ⟨Lf, hLd, hLs, hLe, hLo⟩ := hL2 F A P T η κ τ hA hPP.p0 (fun f L => hPP.isl f L τ) hOdd hIsL
  have hex : ∀ τ', ∃ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := m + 1) (bL (R τ')), Wf volume (1 : ℝ) (bL (R τ')) f 1 ≠ 0 := fun τ' =>
    hnz ℝ volume sdR (m + 1) 1 (bL (R τ')) one_ne_zero (by rw [length_bL, hRlen])
  choose f₀ hf₀ hf₀1 using hex
  have hlen : 2 * (L₀.length + j) = m + 1 := by
    have := hRlen τ
    rwa [hRτ, List.length_append, List.length_replicate] at this
  obtain ⟨L', hL'⟩ : ∃ L' : List CharacterEntry, L' = bL L₀ ++ List.replicate j ((1 : ℤ), -s) ++ List.replicate j ((0 : ℤ), -s) := ⟨_, rfl⟩
  have hL'len : L'.length = m + 1 := by
    rw [hL', List.length_append, List.length_append, List.length_replicate, List.length_replicate, length_bL]; omega
  obtain ⟨cc, hBd, hcc⟩ := exists_bounded_sequence_of_list L' (fun x hx => by
    rw [hL', List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact fst_nonneg_of_mem_bL _ x hx
    · rw [(List.mem_replicate.1 hx).2]; exact zero_le_one
    · rw [(List.mem_replicate.1 hx).2])
  have hsub' : ArchimedeanWhittaker.Sub volume (m + 1) (1 : ℝ) L' (bL (R τ)) := by
    have : ∀ n, n = 2 * (L₀.length + j) → ArchimedeanWhittaker.Sub volume n (1 : ℝ) L' (bL (L₀ ++ List.replicate j ((0 : ℤ), -s))) := by
      rintro _ rfl; rw [hL']; exact hspc L₀ (-s) j
    rw [hRτ]; exact this _ hlen.symm
  have hlast : ∀ i, m + 1 - j ≤ i → i < m + 1 → cc i = (0, -s) := fun i h1 h2 => by
    have e : L'.getD i 0 = (0, -s) := by
      have hl : (bL L₀ ++ List.replicate j ((1 : ℤ), -s)).length = m + 1 - j := by
        rw [List.length_append, List.length_replicate, length_bL]; omega
      rw [hL', List.getD_append_right _ _ _ _ (by rw [hl]; exact h1), List.getD_eq_getElem _ _ (by rw [hl, List.length_replicate]; omega), List.getElem_replicate]
    have := hcc i
    rw [e] at this
    exact Prod.ext (by have h3 : ((cc i).1 : ℤ) = 0 := this.1; exact_mod_cast h3) this.2
  have hOut := hout F (m + 1) _ (insert u (insert u' Ss)) (FaT R shT) Θ τ s Lf cc j (ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm))
    (FunctionAwayFromPlace (fun τ' => Wf volume 1 (bL (R τ')) (f₀ τ')) τ shT) hBd (Nat.pos_of_ne_zero hj) (by omega) hlast hΘ hLd hLs hLe
    (wp_one _ τ shT hShf hf₀1) (fun v hv => wp_sat hb _ τ shT v _ (hShf.sat v hv).1) (fun g y h1 h2 => wp_inv _ τ shT hShf g y h1 h2)
    (fun l hl1 hl2 f hf => by
      obtain ⟨hV, e, he⟩ := hyp496 (m + 1) L' cc l hL'len (fun i _ => hcc i) hl1 hl2
      rw [hV] at hf
      exact clause R τ shT L' hsub' f₀ hf₀ l e he f hf)
  exact hcls F P τ T η κ Lf S mm _ s j hOdd hLd hLs hLo hPm (Filter.Eventually.of_forall fun _ => rfl) hOut

end GeneralLinearForms.Proofs₂.PoleCountConverseStep

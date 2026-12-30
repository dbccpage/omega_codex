import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.WeakLift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterHeights
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem main : St_pi → St_ab → RealInfinitesimalCharacterUnique → ArchimedeanExponentsOfDual → ArchimedeanExponentsOfCentralCharacter → ArchimedeanWhittaker.UnlinkedRearrangementUnique → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerExponentBound.St_cS → UnlinkedRearrangementSymmetries → ArchimedeanParameters.St_nz → St_P := by
  intro hpi hab hinfU hilD hilT hunl hmod hcs hcS _ hnz h0 hA hL hS F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' Φ hr hμ hμ' hj hΦ
  obtain ⟨π, t, hpt⟩ := hpi h0 hA hL F K A A' μ μ' hμ hμ' hr
  have H := hab h0 hA hL hS F K A A' μ μ' π t Φ hμ hμ' hr hj hpt hΦ
  have hex : ∀ f : Form F, Eigen f → ∃ D : RealIsobaricSum K, Lift f D := fun f h => lift_ex hL hcS hr f h
  have hisl : ∀ f : Form F, Eigen f → ∃ L, IsArchimedeanParameterList μ A f L := fun f h => exists_local_parameter_of_eigen A μ hcs hmod hμ f h
  let X : RealIsobaricSum K → (F →+* ℂ) → Multiset CharacterEntry := fun D τ => ∑ i, Φ (D.f i) (π τ)
  let P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ) := fun f τ => if h : Eigen f then X (hex f h).choose τ else 0
  have hX : ∀ D τ, HeightsBelowHalf (X D τ) := by
    intro D τ x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    exact hΦ.ht _ _ x hi
  have hPX : ∀ f (h : Eigen f) τ, P f τ = X (hex f h).choose τ := fun f h τ => dif_pos h
  have hPh : ∀ f τ, HeightsBelowHalf (P f τ) := by
    intro f τ
    by_cases h : Eigen f
    · rw [hPX f h]; exact hX _ _
    · have : P f τ = 0 := dif_neg h
      rw [this]; intro x hx; simp at hx
  have K3 : ∀ f L τ, Eigen f → IsArchimedeanParameterList μ A f L → (P f τ).map (rA ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd ∧
      (P f τ).map (rB ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd := by
    intro f L τ h hl
    rw [hPX f h]
    exact (H f _ L h hl (hex f h).choose_spec).2 τ
  have K2 : ∀ f L τ (Y : Multiset CharacterEntry), Eigen f → IsArchimedeanParameterList μ A f L → IsPairwiseUnrelated Y → Y.map (rA ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd →
      Y.map (rB ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd → P f τ = Y := by
    intro f L τ Y h hl hY hYA hYB
    obtain ⟨h1, h2⟩ := K3 f L τ h hl
    exact unq hunl _ _ (h1.trans hYA.symm) (h2.trans hYB.symm) (hPh _ _).nl hY
  have K1 : ∀ f D τ, Eigen f → Lift f D → P f τ = X D τ := by
    intro f D τ h hD
    obtain ⟨L, hl⟩ := hisl f h
    obtain ⟨h1, h2⟩ := (H f D L h hl hD).2 τ
    exact K2 f L τ _ h hl (hX _ _).nl h1 h2
  refine ⟨π, P, ⟨⟨?_, ?_, fun f S a hP => vec A μ hcs hmod hnz hμ hj f S a hP, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro f g h
    funext τ
    have ef : Eigen f := h.mono fun v ⟨a, h1, _⟩ => ⟨a, h1⟩
    have eg : Eigen g := h.mono fun v ⟨a, _, h1⟩ => ⟨a, h1⟩
    obtain ⟨D, hD⟩ := hex f ef
    rw [K1 f D τ ef hD, K1 g D τ eg (lift_same f g D h hD)]
  · intro f τ h
    obtain ⟨L, hl⟩ := hisl f h
    obtain ⟨a1, a2⟩ := K3 f L τ h hl
    refine ⟨?_, hPh f τ, ?_, ?_, ?_⟩
    · have := congrArg Multiset.card a1
      simpa [hl.1 τ] using this
    · have hτ : ComplexEmbedding.conjugate τ = τ := ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)
      rw [hτ]
      exact (K2 f L τ _ h hl (Ht_map_neg_fst (hPh f τ)).nl ((map_neg_fst_map_rA _).trans a2) ((map_neg_fst_map_rB _).trans a1)).symm
    · rw [hPX f h]
      show (∑ i, Φ _ (π τ)).map _ = ∑ i, Φ _ (π τ)
      rw [multiset_map_finset_sum₁₇]
      exact Finset.sum_congr rfl fun i _ => hΦ.mir _ _
    · intro l hl'
      rw [pR_eq_map_rA, a1]
      exact hinfU F A μ f L τ l hμ hj h hl hl'
  · intro f g τ h
    have ef : Eigen f := h.mono fun v ⟨a, h1, _⟩ => ⟨a, h1⟩
    have eg : Eigen g := h.mono fun v ⟨a, _, h1⟩ => ⟨_, h1⟩
    obtain ⟨L, hl⟩ := hisl f ef
    obtain ⟨L', hl'⟩ := hisl g eg
    obtain ⟨d1, -⟩ := hilD F ℝ _ A μ f g L L' hμ hl hl' h τ
    rw [rA_real_eq_snd₂] at d1
    obtain ⟨a1, a2⟩ := K3 f L τ ef hl
    exact K2 g L' τ _ eg hl' (neg_ht (hPh f τ)).nl (by rw [neg_A, a1, d1]) (by rw [neg_B, a2, d1])
  · intro f g τ h
    have ef : Eigen f := h.mono fun v ⟨a, h1, _⟩ => ⟨a, h1⟩
    have eg : Eigen g := h.mono fun v ⟨a, _, h1⟩ => ⟨_, h1⟩
    obtain ⟨L, hl⟩ := hisl f ef
    obtain ⟨L', hl'⟩ := hisl g eg
    obtain ⟨d1, -⟩ := hilT F ℝ _ A μ f g L L' hμ hl hl' h τ
    rw [rA_real_eq_snd₂] at d1
    obtain ⟨a1, a2⟩ := K3 f L τ ef hl
    exact K2 g L' τ _ eg hl' (isPairwiseUnrelated_singleton _) (by rw [Multiset.map_singleton, rA_multiset_sum, a1, d1]) (by rw [Multiset.map_singleton, rB_multiset_sum, a2, d1])
  · intro f L τ h hl
    rw [pR_eq_map_rA]
    exact (K3 f L τ h hl).1
  · intro f D h hD
    obtain ⟨L, hl⟩ := hisl f h
    exact ⟨(H f D L h hl hD).1, fun τ => K1 f D τ h hD⟩

end GeneralLinearForms.Proofs₂.ParameterHeights

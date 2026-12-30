import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.IsobaricSums.EmbeddingSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hlI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_char → NumberFieldPlaces.St_up → DeepCharacters.HighlyRamifiedCharacterFamily → CayleyRelation.GodementJacquetTestFunction → CayleyRelation.EulerProductFunctionsFarRight → CayleyRelation.St_rel → CayleyRelation.St_key → CayleyRelation.St_sets → WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → GlobalArchimedeanVectors.ArchimedeanVectorProperty → RankinSelbergIntegrals.St_herm → GodementJacquet.WeakInductionHasNoShift → InducedParameters.St_prj → ProductsFromTransfers.MultisetSeparationByShifts → ExactTransfers.IsobaricParameterRules → ExactTransfers.CharacterTwistParameters → ExactTransfers.UnramifiedCharactersWithExponents → ExactTransfers.InductionInfinitesimalCharacters := by
  intro adl chr hup hdch hgjb hHH hrel hkey sets cL cIv vw herm ui prj sep hl twI hkA k K _ _ _ _ inst hi γ L h
  obtain ⟨-, c2, c3, -, c5, c6⟩ := hl k
  obtain ⟨σ, hσ, hκ⟩ := hkA k K
  have one : ∀ (f : Form K) (b : Sys K) (l : (K →+* ℂ) → Multiset ℂ), (∀ᶠ w in cofinite, Sat w f.φ (b w)) → (∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) →
      HasIsobaricInfinitesimalCharacter₂ (WhittakerExponentBound.ind K b : Sys k) fun τ => ∑ τ' with τ'.comp (algebraMap k K) = τ, l τ' := fun f b l h1 h2 => by
    have fin := eventually_cofinite.1 h1
    obtain ⟨Y, hY⟩ := hi f fin.toFinset b fun u hu => not_not.1 fun h => hu (fin.mem_toFinset.2 h)
    obtain ⟨L₀, hL, -⟩ := c3 Y (WhittakerExponentBound.ind K b) hY
    refine sep _ σ L₀ (fun τ => ∑ τ' with τ'.comp (algebraMap k K) = τ, l τ') hσ (fun N => ?_) ▸ hL
    obtain ⟨κ, k1, k2⟩ := hκ N
    have k3 := k2 (algebraMap k K)
    rw [show (algebraMap k K).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at k3
    obtain ⟨θ, t1, t2, t3⟩ := k3
    obtain ⟨g, -, g1, g2⟩ := twI K f θ t1
    rw [sums adl hup hdch hgjb hHH hrel hkey sets cL cIv vw herm ui g (SatakeSystemBackground.tw b (characterBaseChange K κ)) _ (h1.mono fun w h => g1 w _ _ h (t2 w)) (fun τ => g2 τ _ _ (h2 τ) (t3 τ)) _
      (c2 _ _ _ (c6 _ _ _ _ hL k1) (.of_forall fun v => ?_)), ← fib_sum (k := k)]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [multiset_map_sum_distrib]
      exact Finset.sum_congr rfl fun τ' h => by rw [(Finset.mem_filter.1 h).2]
    · have := (prj k K v b).1 (fun v => {κ v}) (by simpa using (heckeCharacter_value_ne_zero chr k1 v).symm)
      simp only [res, Multiset.map_singleton, tensor_singleton] at this
      exact this.symm
  obtain ⟨r, f, b, l, x, a1, a2, a3, rfl⟩ := dec h
  have := c2 _ (WhittakerExponentBound.ind K γ) _ (c5 _ _ _ x fun i => one (f i) (b i) (l i) (a1 i) (a2 i)) ((ev_fib a3).mono fun v hv => by
    have e := (prj k K v γ).2.1 (Finset.univ.val.map fun i => (-x i, b i))
    rw [bind_map_univ_eq_sum] at e
    refine e.symm.trans ((prj k K v γ).2.2.2.1 _ fun w hw => ?_).symm
    unfold IsobaricUniqueness.ev
    rw [bind_map_univ_eq_sum]
    exact hv w hw)
  convert this using 2 with τ
  rw [Finset.sum_comm]
  simp only [multiset_map_sum_distrib]

end GeneralLinearForms.Proofs₂.ExactTransfers_hlI

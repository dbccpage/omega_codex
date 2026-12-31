import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Automorphy.FromInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (modulus_mul₄ modulus_one₃ modulus_pow₄ cong_mono unramified_insert_insert uw_eq_tsum)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → St_spl → TwoPlaceHeckeOperatorFormula → WhittakerCentreAndRightTranslates → WhittakerProductGauge → WhittakerRestrictionGauge₂ → FourierWhittakerDifferenceProperties → HeckePolynomialAnnihilatesDifference → VanishingTranslateCombination → GluingHypothesesOfTranslates → TranslatedWeightAdmissible → St_twT → ConverseGluingTheorem → MirabolicTranslates → CutoffWeightExists → TwistedWeightSeriesSummable → ConverseDataAutomorphy := by
  intro hb _ hspl hoHR hwfZ hgwF hggF hDc hDz heqT hgluT hwq htwT hglue hbk hcutT hsmT k _ _ _ _ A m h0 S a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d R h2 hPA hPk hTwo hR hNic
  obtain ⟨o1, o2, o3⟩ := hTwo.off
  have hun := hPk.un
  obtain ⟨shT, ω, hSpl⟩ := hspl k m S u u' a sh hun o1 o2 o3 hPk.hs
  obtain ⟨m₀, hm₀, hoH, h₀, hh₀, hne⟩ := hoHR k m S u u' ϖ ϖ' p f f' P d a sh shT ω h0 hun hTwo hSpl
  have hu₀ : u₀ ∈ S := hPk.ty.1
  have hd₀ : IsTrivialOffPlaces (insert u (insert u' S)) (finitePlaceEmbedding u₀ (blockScalarDiagonal 1 ϖ₀) : G k m) :=
    on_mono (Finset.singleton_subset_iff.2 (subS S u u' hu₀)) (on_j hb.cmp u₀ _)
  have hh₀T : IsTrivialOffPlaces (insert u (insert u' S)) h₀ := on_mono (sub2 S u u') hh₀
  have hx₀ := on_mul hd₀ hh₀T
  have hgv : gv u₀ ((finitePlaceEmbedding u₀ (blockScalarDiagonal 1 ϖ₀) : G k m) * h₀) = blockScalarDiagonal 1 ϖ₀ := by
    rw [map_mul, ((hb.cmp k m).jF u₀ _).2.1, hh₀.2 u₀ (by
      intro h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact o1 (h ▸ hu₀)
      · exact o2 (h ▸ hu₀)), mul_one]
  have heq := eqAll hb hwfZ hgwF hggF hDc hDz heqT A h0 S a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d R h2 hPA hPk hTwo hNic shT ω hSpl m₀ hm₀ hoH _ hx₀
  obtain ⟨M, hM, hI⟩ := exists_modulus_invariant hb hwfZ hgwF hgluT hwq htwT hglue S a sh a₁ b₁ u₀ δ ϖ₀ u u' R h2 hun hPk.wa.1 hPk.wb hPk.ty hTwo.off shT ω hSpl m₀ hm₀ _ hx₀ hgv heq
  have hne' : (insert u (insert u' S)).Nonempty := ⟨u, Finset.mem_insert_self _ _⟩
  obtain ⟨_, M1, hM1, hI1⟩ := hbk k m (insert u (insert u' S)) M _ (WW R shT) (finitePlaceEmbedding u₀ (blockScalarDiagonal 1 ϖ₀) : G k m)⁻¹ 0 hne'
    (by rintro W ⟨w, hw, rfl⟩; exact (hgwF k (m + 1) (insert u (insert u' S)) a shT w (unramified_insert_insert u u' hun) hSpl.hT (whittakerClass_of_mem_realPlaceFamily hwfZ hw)).2.1)
    (hwq k m S u u' a sh shT ω a₁ m₀ _ hun o1 o2 o3 hSpl hPk.wa.1 hm₀ hx₀) (on_inv hd₀) (fun i => ⟨by simp, fun v _ => by simp⟩) hI
  rw [awt_aT_mul_inv_zero hb.psi] at hI1
  obtain ⟨N, c, n, b, af, hWt, haf1, hnb, haf⟩ := hcutT k m S u u' a sh shT ω a₁ m₀ h₀ h0 hun o1 o2 o3 hSpl hPk.wa.1 hPk.wa.2 hm₀ hh₀ hne
  have hj := fun j => (hbk k m (insert u (insert u' S)) M1 _ (WW R shT) (n j) (b j) hne'
    (by rintro W ⟨w, hw, rfl⟩; exact (hgwF k (m + 1) (insert u (insert u' S)) a shT w (unramified_insert_insert u u' hun) hSpl.hT (whittakerClass_of_mem_realPlaceFamily hwfZ hw)).2.1)
    (hwq k m S u u' a sh shT ω a₁ m₀ h₀ hun o1 o2 o3 hSpl hPk.wa.1 hm₀ hh₀T) (on_mono (sub2 S u u') (hnb j).1)
    (fun i => ⟨((hnb j).2 i).1, fun v hv => ((hnb j).2 i).2 v (fun h => hv (h ▸ Finset.mem_insert_self _ _))
      (fun h => hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩) hI1).2
  choose Mj hMj hIj using hj
  obtain ⟨hMd, hInv⟩ := inv_lin c (fun j => mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (n j) (b j)) af haf (WW R shT)
    (by
      rintro W ⟨w, hw, rfl⟩ g j
      exact hsmT k m S u u' a sh shT ω a₁ m₀ h₀ (n j) (b j) w hun o1 o2 o3 hSpl hPk.wa.1 (whittakerClass_of_mem_realPlaceFamily hwfZ hw) hm₀ hh₀T (on_mono (sub2 S u u') (hnb j).1) g)
    Mj hMj hIj
  exact ⟨shT, af, hSpl.hT, hWt, haf1, aut_of hMd hInv⟩

end GeneralLinearForms.Proofs₂.ConverseAutomorphy₂

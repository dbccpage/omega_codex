import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
set_option autoImplicit false
noncomputable section

theorem ThetaMeasures.lineOf_holds : ThetaMeasures.LineOf := by
  unfold ThetaMeasures.LineOf
  intro hEig hSpan hCon
  unfold ThetaMeasures.Line
  intro E _ N P r V _ _ π v x hfin hsimple hna hmono
  have H : ThetaMeasures.LineHyp π r v x := ⟨hfin, hsimple, hna, hmono⟩
  show Module.finrank ℂ ↥(ThetaMeasures.OrdinaryGeneralisedEigenspace π r x) ≤ 1
  by_cases hb : ThetaMeasures.OrdinaryGeneralisedEigenspace π r x = ⊥
  · rw [hb, finrank_bot]
    exact Nat.zero_le 1
  obtain ⟨y, -, hy⟩ := hEig E N P r V π v x H hb
  obtain ⟨e, he, hle⟩ := hCon E N P r V π v x H y hy (hSpan E N P r V π v x H y hy)
  have h : ThetaMeasures.OrdinaryGeneralisedEigenspace π r x ≤ ℂ ∙ y :=
    le_trans (inf_le_inf_left _ (iInf₂_le e he)) hle
  calc Module.finrank ℂ ↥(ThetaMeasures.OrdinaryGeneralisedEigenspace π r x) ≤ Module.finrank ℂ ↥(ℂ ∙ y) := Submodule.finrank_mono h
    _ = 1 := finrank_span_singleton hy.ne

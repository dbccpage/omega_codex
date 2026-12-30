import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.Main

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val Ac OnK)
open scoped Classical
theorem sk_chart {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (M : GaussModel b F)
    (hτ : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ M.t = M.t) (hG : AbsoluteGenusZero.N.IsGoodChart τ a M) : ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ S' : Set M.SpecialFibrePlace, S'.Finite → Disjoint T S' → ∃ t h,
      (∀ σ, IsIsometryFixingField k σ → (τ σ).σ t = t) ∧ AbsoluteGenusZero.N.IsGoodChart τ a {M with t := t, ff := h} ∧ (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 t ∉ w.2.1) ∧
      (∀ (w : M.SpecialFibrePlace) Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ ∀ w ∈ S', M.red w.1 t ∉ w.2.1 := by
  have hchar : CharP κ l := ((hM0 l Ω F).2 κ b).1
  have hint : ∀ s : κ, IsIntegral ℤ s := ((hM0 l Ω F).2 κ b).2.1
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨h1, -⟩ := LtL_D_chart hM6 M Polynomial.X Polynomial.monic_X (by simp)
  let fv : M.SpecialFibrePlace → κ := fun w => if hw : ∃ s, Val w.2 (M.red w.1 M.t⁻¹) s then hw.choose else 0
  have hfv : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t⁻¹ ∈ w.2.1 → Val w.2 (M.red w.1 M.t⁻¹) (fv w) := by
    intro w hw
    have hex := exists_value_at_place (M.rd w.1).1 w.2 hw
    simp only [fv, dif_pos hex]; exact hex.choose_spec
  let Vb : Set κ := {s | ∃ w : M.SpecialFibrePlace, ¬ M.Gd w ∧ Val w.2 (M.red w.1 M.t⁻¹) s}
  have hVb : Vb.Finite := by
    refine ((hM3 l Ω κ F b M).1.image fv).subset ?_
    rintro s ⟨w, hw, hs⟩
    refine ⟨w, hw, ?_⟩
    have hex : ∃ s, Val w.2 (M.red w.1 M.t⁻¹) s := ⟨s, hs⟩
    simp only [fv, dif_pos hex]
    exact value_at_place_unique₃ w.2 hex.choose_spec hs
  let Cb : Set κ := {x | ∃ s ∈ Vb, IsConjugateOverPrimeField l x s}
  have hCb : Cb.Finite := LtL_B_fin l hint hVb
  let T : Set M.SpecialFibrePlace := {w | M.red w.1 M.t⁻¹ ∉ w.2.1} ∪ {w | ∃ s ∈ Cb, Val w.2 (M.red w.1 M.t⁻¹) s}
  have hT : T.Finite := by
    refine Set.Finite.union ?_ ?_
    · exact LtL_A_sig M (fun i W => M.red i M.t⁻¹ ∉ W.1) fun i => LtL_A_pol {M with t := M.t⁻¹, ff := h1} i
    · refine (hCb.biUnion fun s _ => LtL_A_sig M (fun i W => Val W (M.red i M.t⁻¹) s)
        fun i => LtL_A_fib {M with t := M.t⁻¹, ff := h1} i s).subset ?_
      rintro w ⟨s, hs, hw⟩
      exact Set.mem_biUnion hs hw
  refine ⟨T, hT, fun S' hS hd => ?_⟩
  let S : Finset κ := (hS.image fv).toFinset
  obtain ⟨Q, hQm, hQd, hQ0, hQS, hQr⟩ := LtL_B_main l hint S
  obtain ⟨-, t2, h, he, hOv, hGd⟩ := LtL_D_chart hM6 M Q hQm hQd
  have hred := LtL_D_red M h1 h Q hQm hQd hQ0 he
  have hTT : ∀ w ∈ S', M.red w.1 M.t⁻¹ ∈ w.2.1 ∧ w ∉ T := by
    intro w hw
    have hn : w ∉ T := fun hT0 => Set.disjoint_left.1 hd hT0 hw
    exact ⟨by by_contra hp; exact hn (Or.inl hp), hn⟩
  have hval : ∀ w ∈ S', M.red w.1 t2 ∉ w.2.1 := by
    intro w hw
    obtain ⟨hp, -⟩ := hTT w hw
    refine (hred w).2.1 (fv w) (hfv w hp) (hQS _ ?_)
    rw [Set.Finite.mem_toFinset]; exact ⟨w, hw, rfl⟩
  obtain ⟨hgood, k₀, hk⟩ := hG
  have hPm : GaussModel.SameComponentClasses {M with t := t2, ff := h} = M.SameComponentClasses := by
    unfold GaussModel.SameComponentClasses; congr 1; ext x; simp only [Set.mem_ofPred_eq, hGd, hOv]
  have hit := mem_It_of_chart_change hM1 M h Q hQ0 he
  refine ⟨t2, h, fun σ hσ => LtL_D_fix Q he (τ σ).σ (hτ σ hσ), ⟨?_, k₀, fun k' hk' => ⟨?_, ?_⟩⟩, fun w hw => (hred w).1 hw, hOv, hval⟩
  · intro w hw
    refine (hGd w).2 ?_
    obtain ⟨s, hs, hz⟩ := (hred w).2.2 hw
    rcases hQr s hz with h0 | ⟨s', hs', hc⟩
    · subst h0
      apply hgood w
      refine LtL_C_g w.2.1 (LtL_D_pt M h1 w.1) ?_
      have h2 : w.2.1.valuation (M.red w.1 M.t⁻¹ - algebraMap κ _ 0) < 1 := hs
      simpa using h2
    · by_contra hb
      rw [Set.Finite.mem_toFinset] at hs'
      obtain ⟨w', hw', rfl⟩ := hs'
      obtain ⟨hp', hn'⟩ := hTT w' hw'
      exact hn' (Or.inr ⟨fv w', ⟨s, ⟨w, hb, hs⟩, isConjugateOverPrimeField_symm l hc⟩, hfv w' hp'⟩)
  · show ∀ σ, IsIsometryFixingField k' σ → ∀ P, df (HPlace.push (τ σ) P) P ∈ GaussModel.SameComponentClasses {M with t := t2, ff := h}
    rw [hPm]; exact (hk k' hk').1
  · obtain ⟨n, u, u', N, hB⟩ := (hk k' hk').2
    refine ⟨n, u, u', N, fun i => ⟨(hB i).1, fun s => ?_⟩⟩
    obtain ⟨x, hx0, hx1, hrest⟩ := (hB i).2 s
    exact ⟨x, hit _ hx0, hit _ hx1, hrest⟩
end ProPGrothendieck.ProPGrothendieckLemmas

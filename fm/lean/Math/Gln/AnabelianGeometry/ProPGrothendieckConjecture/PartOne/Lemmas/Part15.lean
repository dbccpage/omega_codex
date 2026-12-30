import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
open Classical Filter
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_XTo_A PadicSections.G.LtL_XTo_B PadicSections.G.LtL_XTo_C ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)
theorem to_holds : FirstReductionStatement₃ := by
  intro l _ Ω κ F _ _ _ _ b M Q Q'
  obtain ⟨k, τ, hAc⟩ := hA0 l Ω κ F b M.ff.1
  have hΩ : IsAlgClosed Ω := hAc.ff.1
  have hF : IsFunField Ω F := hAc.ff.2.1
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g0, iota_sec1_eq_coord, -⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨k1, hk1⟩ := fix_pt hF τ hAc.smooth₅ Q
  obtain ⟨k2, hk2⟩ := fix_pt hF τ hAc.smooth₅ Q'
  set k' := sup (sup k k1) k2
  have e1 : k.1 ≤ k'.1 := (le_sup_l k k1).trans (le_sup_l _ k2)
  have e2 : k1.1 ≤ k'.1 := (le_sup_r k k1).trans (le_sup_l _ k2)
  have e3 : k2.1 ≤ k'.1 := le_sup_r _ k2
  have hAc' := ac_mono b hAc k' e1
  have hfix : ∀ σ, IsIsometryFixingField k' σ → HPlace.push (τ σ) Q = Q ∧ HPlace.push (τ σ) Q' = Q' :=
    fun σ hσ => ⟨hk1 σ (fixingGroup_antitone e2 hσ), hk2 σ (fixingGroup_antitone e3 hσ)⟩
  choose A hA0 hMeanInnerSubDegree hApr hAfix using fun n : ℕ => eff Q Q' hF g0 iota_sec1_eq_coord (n : ℤ)
  choose P hP using fun n => decomp hd g0 (A n) (hA0 n) (hMeanInnerSubDegree n)
  have horb : ∀ i n, {X | ∃ σ, IsIsometryFixingField k' σ ∧ X = HPlace.push (τ σ) (P n i)}.encard ≤ g0 := by
    intro i n
    have hsub : {X | ∃ σ, IsIsometryFixingField k' σ ∧ X = HPlace.push (τ σ) (P n i)} ⊆ Set.range (P n) := by
      rintro X ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hfix σ hσ
      have h3 := hAfix n (τ σ) h1 h2
      rw [hP n] at h3
      exact orb g0 (P n) (τ σ) h3 i
    refine (Set.encard_le_encard hsub).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp [Set.encard_univ]
  have hL : ∀ i : Fin g0, ∃ Lp : HPlace Ω F, ∀ x c, Val Lp x c →
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ c', Val (P n i) x c' ∧ ‖b.j (c' - c)‖ < 1 :=
    fun i => cyclotomicLemma_UL l Ω κ F b k' τ g0 (fun n => P n i) (hyperfilter ℕ) hAc' (fun n => horb i n)
  choose L hLi using hL
  have hS : ∀ i : Fin g0, ∃ (M' : GaussModel b F) (w : M'.SpecialFibrePlace), M.ValuationRangeLe M' ∧ M'.Gd w ∧ M'.PlaceReducesTo₂ (L i) w := by
    intro i
    obtain ⟨M', w, h1, -, h3, h4⟩ := hSq l Ω κ F b M k' τ (L i) hAc'
    exact ⟨M', w, h1, h3, h4⟩
  choose M' w hLe hGd hOv using hS
  have hev : ∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (M' i).PlaceReducesTo₂ (P n i) (w i) := by
    intro i
    obtain ⟨-, T, hT⟩ := cyclotomicLemma_allLayersGenusZero l Ω κ F b (M' i) (w i)
    have hx := (hT (L i)).1 (hOv i)
    have h5 : ∀ x ∈ T, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ c : b.O, Val (P n i) x c.1 ∧ b.r c = 0 := by
      intro x hxT
      obtain ⟨c, hc, hrc⟩ := hx x hxT
      filter_upwards [hLi i x c.1 hc] with n hn
      obtain ⟨c', hc', hcc⟩ := hn
      obtain ⟨h6, h7⟩ := near c hrc c' hcc
      exact ⟨⟨c', h6⟩, hc', h7⟩
    filter_upwards [(Filter.eventually_all_finset T).2 h5] with n hn
    exact (hT _).2 hn
  have hall : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, (M' i).PlaceReducesTo₂ (P n i) (w i) :=
    Filter.eventually_all.2 hev
  obtain ⟨n₁, hn₁, n₂, hn₂, h12⟩ := two_in hall
  refine ⟨n₂ - n₁, by omega, ?_⟩
  rw [pic_key Q Q' g0 A P hP hApr L n₁ n₂ h12]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.mem_iSup_of_mem (M' i) (AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨_, _, w i, hGd i, hn₂ i, hOv i, rfl⟩) (AddSubgroup.subset_closure ⟨_, _, w i, hGd i, hn₁ i, hOv i, rfl⟩))
end ProPGrothendieck.PlaceModelReduction.L

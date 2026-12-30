import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem tower_conclusion_of_steps : RationalFieldConclusion → ToE → OfE → St_uni → ExactTransfers.St_addG → ExactTransfers.WeakTransfersAreExact → RecurrencesAndSeparation.St_cs →
    DirichletMeanRulesImplication → St_deg → St_chr → CuspidalSumRulesImplication → InducedMeansImplication → DistinctTwistsImplication → St_avg → St_fg → St_fam → St_sep → SystemUniquenessImplication → St_chi → St_match → St_gal → St_dec → St_ad → St_abel → St_split → RationalParametersImplication → St_ring → St_eig → St_gauss → St_tow → TowerFieldConclusionImplication → EndTower := by
  intro eQ toE ofE uni addG c16 cs hmn hdeg hchr hwa hindM hwaP havg hfg hfam hsep huq hchi hmatch hgal hdec had habel hsplit hrepQ hring heig hgauss htow hendK F
  have mn := hmn hchr
  have dg := hdeg mn
  have wa := hwa mn hchr
  have im := hindM mn dg
  have wp := hwaP mn hchr wa
  have uq := huq mn dg hchr wa im wp (hsep dg hchr (hfam hfg))
  have gp := hgal mn dg wa uq (hmatch mn hchr wa wp (havg mn) uq (hchi dg hchr wa))
  have rg := hring dg hchr im (hsplit uni mn dg hdec.2 (had hdec.1 hdec.2) (habel mn dg)) (hrepQ toE ofE wa)
  have ev := (eQ F.toFrame).2.1
  obtain ⟨fl, wQ, aQ, fin⟩ := hendK ev
  have gal : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → EndsOver K := fun K _ _ _ i b =>
    have w := gp K _ (rg F K fl) fl (fun _ S _ => ev.2.2.2.1.1 S) i b
    fin K i b w (addG ℚ K wQ aQ i w)
  have cyc : ∀ (T : Set ℕ) (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension T ℚ K], IsGalois ℚ K ∧ Group.IsSolvable Gal(K/ℚ) := fun T K _ _ _ =>
    ((cs ℚ).2 0 T K).resolve_right Module.finrank_pos.not_ge
  refine ⟨?_, gal, fun ac => ?_⟩
  · have := (@cyc {4} GaussianRationalField _ _ (by convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _)).1
    obtain ⟨i, b⟩ := hgauss toE heig dg wa rg F fl
    exact gal GaussianRationalField i b
  have cy : ProductsFromTransfers.CyP ℚ := fun T K _ _ a h => by
    obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    obtain ⟨g, s⟩ := cyc T K
    obtain ⟨i, b⟩ := (htow ac ℚ fun _ h _ => h).2.2 K s
    exact fun _ S _ => (gal K i b).1.2.2.2.1.1 S
  intro k _ _ hk
  have ad : Tower k ∧ InfinitesimalCharactersAdd k := hk (fun k _ _ => Tower k ∧ InfinitesimalCharactersAdd k) ⟨fun _ h _ => h, aQ⟩ fun k L _ _ _ _ _ _ s ⟨t, a⟩ =>
    have t' : Tower L := fun C h0 h1 => h1 k L s (t C h0 h1)
    ⟨t', addG k L ((htow ac k t).2.1 cy) a ((htow ac k t).2.2 L s).1 ((htow ac L t').2.1 cy)⟩
  obtain ⟨⟨i, b⟩, w, up⟩ := htow ac k hk
  exact ⟨fin k i b (w cy) ad.2, fun K _ _ _ _ s => ⟨(c16 k K (up K s).1).1, (c16 k K (up K s).1).2 (w cy) ad.2 (up K s).2⟩⟩

end GeneralLinearForms.LanglandsGroupStatements

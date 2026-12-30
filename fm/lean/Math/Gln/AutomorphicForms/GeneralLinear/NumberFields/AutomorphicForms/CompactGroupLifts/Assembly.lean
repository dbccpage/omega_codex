import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Lifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Main.Top

theorem exactUnramifiedLifts_of_lemmas (l4 : St_lr) (l5 : InverseRootsTwistInduction) (l6 : St_refl) (l7 : St_cmp) (l8 : St_tr) (l9 : St_place) (l10 : St_const) (l11 : St_lifts) : ExactUnramifiedLifts :=
  fun F K _ _ ev wi mt au =>
    have aQ := l4 ℚ fun g => ((rationalFieldConclusion_holds F.toFrame).2.1.1 g).2.2.2.1
    have aK := l4 K fun g => (ev.1 g).2.2.2.1
    let ⟨X, hX⟩ := F.slices K
    l11 l8 (l10 l8) K _ (F.level K) (l9 l5 l8 (l7 l6 aQ) K _ _ X hX aK (((l5 K).2 aK).2 aQ wi)
      fun e he => mt ∅ _ ⟨he, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr K).norm e he v⟩) aK ev mt au

theorem nonempty_frameX (sub : Sub) (hR : R.Real) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms}
    (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hQ : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange GaussianRationalField) (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
    (hG : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, FormsAsCovers.Statement.IsCover f) : Nonempty FrameX := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  obtain ⟨Fr, hFr, hc⟩ := hι
  exact ⟨{
    Z := Z.carrier
    pos := Z.pos
    IsFrobenius := LanglandsGroupTheory.IsFrobenius N
    group := (Λ ℚ).group
    index := (Λ ℚ).index
    IsFrob := (Λ ℚ).IsFrob
    prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
      let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
    cover := fun n hn f => (hC n hn (toRelease f) L Θ Z N hE hA).2 (Λ ℚ)
    Rep := LanglandsGroupTheory.Represents Θ
    rep := fun _ h => ⟨Z, N, Λ ℚ, h⟩
    rep_tensor := fun _ _ a b => a.tensor b
    Cusp := {π : Q.Form // LanglandsGroupTheory.Represents Θ fun p : Pl ℚ => Q.α π (Weights.Statement.ResidueFieldSize p)}
    α := fun π => Q.α π.1
    forms := fun _ h => by
      obtain ⟨l, hl, e⟩ := FormsAsCovers.Close.exists_rational hE hK h
      refine ⟨l.attach.map fun π => ⟨π.1, hl π.1 π.2⟩, e.mono fun p e => e.trans ?_⟩
      rw [Multiset.bind_map]
      exact (Multiset.attach_bind_coe l fun π => Q.α π (Weights.Statement.ResidueFieldSize p)).symm
    realised := fun π => let ⟨n, hn, f, h⟩ := hR hI Q F hK hQ hE (Λ GaussianRationalField) π.1 π.2; ⟨n, hn, ofRelease f, h⟩
    ι := ι
    Fr := Fr
    frob := hFr
    pos_ι := hc.pos
    completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
    RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
    rep_rat := fun _ => Iff.rfl
    level := fun E _ _ => level hA (Λ E)
    congrK := fun _ _ _ _ _ a e => a.congr e
    addK := fun _ _ _ _ _ a b => a.add b
    tensorK := fun _ _ _ _ _ a b => a.tensor b
    dualK := fun _ _ _ _ a => a.dual
    induce := fun _ _ _ _ _ a h => a.induce (h.mono fun p h w hw =>
      let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
    restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun p h w hw v hv =>
      h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
    character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
    gauss := fun n hn f =>
      let ⟨ρ, h, _⟩ := (hG n hn (toReleaseK f) L Θ Z N hE hA).2 (Λ GaussianRationalField); ⟨Z, N, Λ GaussianRationalField, n, ρ, h.mono fun _ h => h.2⟩
    base := baseChange hB
    repK := fun E _ _ _ d ρ h => ⟨Z, N, Λ E, d, ρ, h⟩
    slices := fun E _ _ => sub L Z Θ N hE hA E (Λ E) }⟩


theorem exactLifts (e : ExactUnramifiedLifts) (F : FrameX) (K : Type) [Field K] [NumberField K] (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) (ev : Main.Everywhere K) : ExactLifts K :=
  have r := ((endAll F.toFrame3 K).1 i b).1
  have mt : ∀ S c, IsUnimodularCuspidalOff S c → F.RepK K c := fun _ c h => (r c).2 h.wa
  have au := FunctorialLifts₂.autK F.toFrame3 K mt fun α => (r α).1
  fun s f hf => ⟨(FunctorialLifts₂.lifts (dirichletMeanRulesImplication_holds s_chr K) (s_chr K) ev au s f hf).1, e F K ev i mt au s f hf⟩

theorem joinExact_of (sub : Sub) (e : ExactUnramifiedLifts) (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinExact := by
  intro hI Q F hK hC hB
  have : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  obtain ⟨X⟩ := nonempty_frameX sub R.real hI hK hC hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F GaussianRationalField) (hK.2 _).1)
  have gal : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → ExactLifts K := fun K _ _ _ i b =>
    exactLifts e X K i b ((endTower X.toFrame2).2.1 K i b).1
  refine ⟨gal ℚ (weakInduction_of_hasInduction (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ))) (weakBaseChange_of_hasLift (s_SolubleTowerLemmas_weakLiftsDegreeOne ℚ ℚ (Module.finrank_self ℚ))), ?_, gal,
    fun ac K _ _ _ s => ?_, fun t K _ _ => exactLifts e X K (t ℚ K).1 (t ℚ K).2 ((endAll X.toFrame3 K).2 t).1.1⟩
  · have mn := dirichletMeanRulesImplication_holds s_chr
    have dg := s_deg mn
    have wa := cuspidalSumRulesImplication_holds mn s_chr
    obtain ⟨i, b⟩ := s_gauss eigenformOfFormStatement_holds s_eig dg wa (s_ring dg s_chr (inducedMeansImplication_holds mn dg) (s_split s_uni mn dg s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel mn dg))
      (rationalParametersImplication_holds eigenformOfFormStatement_holds (formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds) wa)) X.toFrame2 (towerFieldConclusionImplication_holds (rationalFieldConclusion_holds X.toFrame).2.1).1
    exact exactLifts e X GaussianRationalField i b (endTower X.toFrame2).1.1
  · obtain ⟨i, b⟩ := (s_tow ac ℚ fun _ h _ => h).2.2 K s
    exact gal K i b

end GeneralLinearForms.Local

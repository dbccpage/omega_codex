import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter qj pj)
open TotallyRealFunctoriality.InductionCentralCharacter (pE parametersMinusHalfWeight)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem real_data (hn : 0 < n) (π : Cusp K (Fin n)) (hu : π.Unitary) (w : RP K) :
    ∃ (e : Fin n → ℕ) (u : Fin n → ℂ) (L : Fin n → ℤ) (Z : Fin n → ℂ),
      (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)), IsGK P ∧ Maps (jR w) P π.1) ∧
      (∀ i, |(Z i).re| < 1 / 2) ∧ pE L Z = Finset.univ.val.map u ∧ parametersMinusHalfWeight L Z = Finset.univ.val.map u := by
  obtain ⟨β, a, ε, a0, -, he, m⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  have hs : ∀ i, ∃ e : ℕ, realInducingCharacter β a ε i = chR e ((fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) (ArchimedeanBaseChange.WW β a (fun _ => true) i)) := fun i => by
    rcases hh : a (β.blk i) with ⟨c | c, x⟩
    · exact ⟨c.1.toNat, by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh]⟩
    · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i
      · exact ⟨(c.1 : ℕ) + 1 + ε (β.blk i), by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh, hb]⟩
      · refine ⟨ε (β.blk i), ?_⟩
        simp only [realInducingCharacter, ArchimedeanBaseChange.WW, hh, if_neg hb]
        simp [hb, sub_eq_add_neg, neg_div]
  choose e h using hs
  set W := ArchimedeanBaseChange.WW β a (fun _ => true) with hW
  set W' := ArchimedeanBaseChange.WW β a (fun _ => false) with hW'
  have t : (fun i => chR (e i) ((fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) (W i))) = realInducingCharacter β a ε := funext fun i => (h i).symm
  have hneg : ∀ i, W' i = (-(W i).1, (W i).2) := fun i => by
    simp only [hW, hW', ArchimedeanBaseChange.WW]
    rcases a (β.blk i) with ⟨c | c, x⟩
    · simp
    · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i <;> simp [hb]
  have hre : ∀ i, (W i).2.re = (a (β.blk i)).2 := fun i => by
    simp only [hW, ArchimedeanBaseChange.WW]
    rcases a (β.blk i) with ⟨c | c, x⟩ <;> simp
  have hsw : Finset.univ.val.map W' = Finset.univ.val.map W :=
    (ArchimedeanBaseChange.map_WW_eq_resRC _ a0).trans (ArchimedeanBaseChange.map_WW_eq_resRC _ a0).symm
  refine ⟨e, fun i => (W i).2 + ((W i).1 : ℂ) / 2, fun i => (W i).1, fun i => (W i).2, ⟨realStandardModule β a ε, ?_, Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard, m⟩, fun i => ?_, rfl, ?_⟩
  · refine le_trans (Submodule.span_mono fun f hf => hf.1) ?_
    exact (congrArg (fun c => Submodule.span ℂ (principalSeriesKFinite c)) t).ge
  · rw [hre]
    exact (RankinSelbergTheory.Main.ms K n π hn hu).1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) _ (by rw [he]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  · have := congrArg (Multiset.map fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) hsw
    simp only [Multiset.map_map, Function.comp_def] at this
    rw [← this, parametersMinusHalfWeight]
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [hneg]
    simp [sub_eq_add_neg, neg_div]
theorem cplx_data (hn : 0 < n) (π : Cusp K (Fin n)) (hu : π.Unitary) (w : CP K) :
    ∃ (l : Fin n → ℤ) (z : Fin n → ℂ),
      (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l i) (z i)), IsGK P ∧ Maps (jC w) P π.1) ∧ ∀ i, |(z i).re| < 1 / 2 := by
  obtain ⟨a, -, he, m⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
  refine ⟨fun i => (a i).1, fun i => (a i).2, ⟨_, le_rfl, Loc.isGK_span_prin, m⟩, fun i => ?_⟩
  exact (RankinSelbergTheory.Main.ms K n π hn hu).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) (a i) (by rw [he]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
end
theorem pE_zero_eq_map {J : Type} [Fintype J] (u : J → ℂ) : pE (fun _ => 0) u = Finset.univ.val.map u := by simp [TotallyRealFunctoriality.InductionCentralCharacter.pE]
theorem qE_zero_eq_map {J : Type} [Fintype J] (u : J → ℂ) : parametersMinusHalfWeight (fun _ => 0) u = Finset.univ.val.map u := by simp [TotallyRealFunctoriality.InductionCentralCharacter.parametersMinusHalfWeight]
theorem ex_alpha {I : Type} [Finite I] (f : I → ℝ) (h : ∀ i, |f i| < 1 / 2) : ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ ∀ i, |f i| ≤ α := by
  rcases isEmpty_or_nonempty I with e | e
  · exact ⟨0, le_rfl, by norm_num, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => |f i|
    exact ⟨|f i₀|, abs_nonneg _, h i₀, hi⟩
theorem dat : Dat := by
  intro k k' _ _ h π hu
  have two : 0 < 2 := two_pos
  choose e u Lr Zr hI hZ hP hQ using real_data two π hu
  choose l z hC hz using cplx_data two π hu
  let d : InducedArchimedeanData k 2 := ⟨e, u, l, z⟩
  let L : CP k' → Fin 2 → ℤ := fun w =>
    if c : (InfinitePlace.mk (φb h w)).IsComplex then fun i => upL h (qj d i) w
    else Lr ⟨_, InfinitePlace.not_isComplex_iff_isReal.1 c⟩
  let Z : CP k' → Fin 2 → ℂ := fun w =>
    if c : (InfinitePlace.mk (φb h w)).IsComplex then fun i => baseChangeComplexParameter h (pj d i) w
    else Zr ⟨_, InfinitePlace.not_isComplex_iff_isReal.1 c⟩
  have hZs : ∀ w i, |(Z w i).re| < 1 / 2 := fun w i => by
    by_cases c : (InfinitePlace.mk (φb h w)).IsComplex
    · simp only [Z, dif_pos c, baseChangeComplexParameter]
      exact hz _ i
    · simp only [Z, dif_neg c]
      exact hZ _ i
  obtain ⟨α, a0, a1, ha⟩ := ex_alpha (fun p : CP k' × Fin 2 => (Z p.1 p.2).re) fun p => hZs p.1 p.2
  refine ⟨d, L, Z, α, ⟨hI, hC⟩, a0, a1, fun w i => ha (w, i), fun w => ?_⟩
  by_cases c : (InfinitePlace.mk (φb h w)).IsComplex
  · simp only [L, Z, dif_pos c, and_self]
  · have e1 : (fun i => upL h (qj d i) w) = fun _ => 0 := funext fun i => by simp only [upL, dif_neg c]
    have e2 : (fun i => baseChangeComplexParameter h (pj d i) w) = u ⟨_, InfinitePlace.not_isComplex_iff_isReal.1 c⟩ := funext fun i => by
      simp only [baseChangeComplexParameter, dif_neg c]
      rfl
    simp only [L, Z, dif_neg c]
    rw [e1, e2, pE_zero_eq_map, qE_zero_eq_map]
    exact ⟨hP _, hQ _⟩
end GT.H

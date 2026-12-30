import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibleQuotient
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible A2I HasDeterminantExponent ExtendsToCompletion FinitePlaceQuotientCondition InfinitePlaceQuotientCondition)
open RamanujanSelberg (GK Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open WeilDeligneDictionary (ptOf)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem good_loc {n : ℕ} (π : Cusp K (Fin n)) (v : Pl K) : (π.loc v).Good := (LocalHarmonicAnalysis.locAll.1 K n π v).1.1
theorem good_localComponent (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (v : Pl K) (i) : (locR π h v i).Good :=
  AutomorphicRepresentationsGL.Lc.good_reidx _ (good_loc (π i) v)
theorem sph_ev (π : ∀ i, Cusp K (Fin (m i))) : ∀ᶠ v : Pl K in cofinite, ∀ i, ((π i).loc v).Sph := by
  refine (eventually_all (ι := Fin r)).2 fun i => ?_
  filter_upwards [(LocalHarmonicAnalysis.flathAll K _ (π i)).unr] with v hv
  exact hv _ (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1
theorem le_inducedModule (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) {V : Submodule ℂ (Fa K (∑ i, m i))}
    (hV : ∀ f ∈ V, InIndI π f) : V ≤ globalInducedModule π := fun f hf => ((hI K r m h π).1 f).2 (hV f hf)
theorem inducedModule_ne_bot (hI : InducedModuleBasicProperties) (hA : A2I) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) : globalInducedModule π ≠ ⊥ := by
  obtain ⟨V₀, V₁, hi, hV, -⟩ := (hA K r m π h).2
  intro e
  have hle := le_inducedModule hI h π hV
  rw [e, le_bot_iff] at hle
  exact not_lt_bot (hle ▸ hi.2.2.1)
theorem quo_of_irr {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} {ρ : Rp H}
    (hn : Nontrivial ρ.Y) (hP : IrrFn P) (hq : IsSubquotientRep P ρ) : Quo P ρ := by
  obtain ⟨A, hA, hr, hQ⟩ := hq
  rcases hP.2 A hA hr with rfl | rfl
  · obtain ⟨T, hT, -⟩ := hQ
    rw [Submodule.map_bot] at hT
    exact absurd hT bot_ne_top
  · exact hQ
theorem exQ (hI : InducedModuleBasicProperties) (hFS : FinitePlaceSpanning) (hLQ : FinitePlaceLocalStatements) (hA : A2I) (hM : InducedHasIrreducibleQuotient) (hF : FgFin) (hIA : InducedArchimedeanParameters) (S : SupercuspidalCorrespondenceExists)
    (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ) (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x) :
    ∃ V₀, IsIrreducibleAdelicSubquotient V₀ (globalInducedModule π) := by
  refine hM K r m h π (inducedModule_ne_bot hI hA h π) (fun v => ⟨hFS K r m h π v, (hF K v _ (blks h) (locR π h v) (good_localComponent h π v)).1⟩) ?_
    (hIA K r m h π).1
  filter_upwards [sph_ev π] with v hv
  exact (hF K v _ _ _ (good_localComponent h π v)).2 fun τ hτ hq => (((hLQ S K r m h π v).2 x hx ha).1 τ hτ hq).1 hv
theorem finite_component_quotient (hFS : FinitePlaceSpanning) (hLF : LocFin) (hLQ : FinitePlaceLocalStatements) (S : SupercuspidalCorrespondenceExists)
    (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ) (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x)
    {V₀ : Submodule ℂ (Fa K (∑ i, m i))} (hi : IsIrreducibleAdelicSubquotient V₀ (globalInducedModule π)) : FinitePlaceQuotientCondition π V₀ (globalInducedModule π) := by
  intro k _ σ π' v c hc he
  obtain ⟨ρ, hg, hl, -, hq⟩ := hLF K r m h π v V₀ _ (hFS K r m h π v) hi le_rfl
  exact ⟨ρ, hg, hl, (((hLQ S K r m h π v).2 x hx ha).1 ρ hg (hq rfl)).2 k σ π' c hc he⟩
theorem l2I (hI : InducedModuleBasicProperties) (hFS : FinitePlaceSpanning) (hLF : LocFin) (hLQ : FinitePlaceLocalStatements) : AutomorphicRepComparison.L2I := by
  intro S K _ _ r m π x V₀ V₁ h hi hin k _ σ π' v c hc he
  have hm : ∀ i, 0 < m i := fun i => (h i).1
  obtain ⟨ρ, hg, hl, hs, -⟩ := hLF K r m hm π v V₀ V₁ (hFS K r m hm π v) hi (le_inducedModule hI hm π hin)
  have hL := (hLQ S K r m hm π v).2 (fun _ => x) (fun i => (h i).2) fun _ _ _ => le_rfl
  exact ⟨ρ, hg, hl, (hL.1 ρ hg (quo_of_irr hg.2.1 (hL.2 fun _ _ => rfl) hs)).2 k σ π' c hc he⟩
theorem lSup (hI : InducedModuleBasicProperties) (hFS : FinitePlaceSpanning) (hLF : LocFin) (hLQ : FinitePlaceLocalStatements) : ConstituentCuspidalSupport := by
  intro S K _ _ r m π V₀ V₁ h hi hin v
  obtain ⟨ρ, hg, hl, hs, -⟩ := hLF K r m h π v V₀ V₁ (hFS K r m h π v) hi (le_inducedModule hI h π hin)
  exact ⟨ρ, hg, hl, fun k _ σ π' c hc he => (hLQ S K r m h π v).1 ρ hg hs k σ π' c hc he⟩
end InducedModule.InducedIrreducibleQuotient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedIrreducibleQuotient
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule HasDeterminantExponent FinitePlaceQuotientCondition InfinitePlaceQuotientCondition InfinityQuotientOfConstantRealPart atK)
open RamanujanSelberg (GK Pl)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem stable_real_place {n : ℕ} {V : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) (w : RP K) : ∀ φ ∈ V,
    (∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), rt (jR w k) φ ∈ V) ∧ ∀ X, lieDerivativeAlong (jR w) X φ ∈ V := fun φ hφ => by
  refine ⟨fun k hk => ?_, (hV φ hφ).1.1 w⟩
  have e : (jR w k : GK K n) = (((Pi.mulSingle w k, 1), 1) : GK K n) := rfl
  rw [e]
  refine (hV φ hφ).2.1 _ ⟨fun u _ => ?_, fun u _ => (UnitaryMaximalCompact ℂ (Fin n)).one_mem⟩
  by_cases c : u = w
  · subst c; simpa using hk
  · simp [Pi.mulSingle_eq_of_ne c]
theorem stable_complex_place {n : ℕ} {V : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) (w : CP K) : ∀ φ ∈ V,
    (∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), rt (jC w k) φ ∈ V) ∧ ∀ X, lieDerivativeAlong (jC w) X φ ∈ V := fun φ hφ => by
  refine ⟨fun k hk => ?_, ((hV φ hφ).1.2 w).1⟩
  have e : (jC w k : GK K n) = (((1, Pi.mulSingle w k), 1) : GK K n) := rfl
  rw [e]
  refine (hV φ hφ).2.1 _ ⟨fun u _ => (UnitaryMaximalCompact ℝ (Fin n)).one_mem, fun u _ => ?_⟩
  by_cases c : u = w
  · subst c; simpa using hk
  · simp [Pi.mulSingle_eq_of_ne c]
theorem re_of_res {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {y : ℝ} (h : ∀ p ∈ restrictRealParameterToComplex φ, p.2.re = y) {a} (ha : a ∈ φ) : a.2 = y := by
  obtain ⟨b, c⟩ := a
  have key : ∃ p ∈ restrictRealParameterToComplex φ, p.2.re = c := by
    cases b with
    | inl d => exact ⟨(0, c + d.2 * Complex.I), Multiset.mem_bind.2 ⟨_, ha, by simp⟩, by simp⟩
    | inr d => exact ⟨(((d.1 : ℕ) : ℤ), c + d.2 * Complex.I), Multiset.mem_bind.2 ⟨_, ha, by simp⟩, by simp⟩
  obtain ⟨p, hp, e⟩ := key
  exact e.symm.trans (h p hp)
theorem expR {re : RP K → Multiset (SymmetricPowerDeduction.RI × ℝ)} {co : CP K → Multiset (ℤ × ℂ)} {τ : K →+* ℂ} {y : ℝ}
    (hy : ∀ p ∈ atK re co τ, p.2.re = y) (hw : (InfinitePlace.mk τ).IsReal) {a} (ha : a ∈ re ⟨_, hw⟩) : a.2 = y := by
  unfold atK at hy
  rw [dif_pos hw] at hy
  exact re_of_res hy ha
theorem expC {re : RP K → Multiset (SymmetricPowerDeduction.RI × ℝ)} {co : CP K → Multiset (ℤ × ℂ)} {τ : K →+* ℂ} {y : ℝ}
    (hy : ∀ p ∈ atK re co τ, p.2.re = y) (hw : (InfinitePlace.mk τ).IsComplex) {a} (ha : a ∈ co ⟨_, hw⟩) : a.2.re = y := by
  unfold atK at hy
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)] at hy
  split_ifs at hy with c
  · exact hy _ ha
  · exact hy (-a.1, a.2) (Multiset.mem_map.2 ⟨a, ha, rfl⟩)
theorem infinityQuotientOfConstantRealPart_indM (hIA : InducedArchimedeanParameters) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ)
    (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x) {V₀ : Submodule ℂ (Fa K (∑ i, m i))} (hl : V₀ < globalInducedModule π) :
    InfinityQuotientOfConstantRealPart π V₀ (globalInducedModule π) := by
  intro τ y hy
  obtain ⟨hR, hC⟩ := (hIA K r m h π).2 x hx ha V₀ hl
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨β, a, ε, hc, he, -, -, hr⟩ := hR ⟨_, hw⟩
    have e : ∀ t, (a t).2 = y := fun t => expR hy hw (he ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ t))
    exact ⟨β, a, ε, hc, fun i j _ => ((e j).trans (e i).symm).le, he.symm, hr⟩
  · obtain ⟨a, he, -, hr⟩ := hC ⟨_, hw⟩
    have e : ∀ t, (a t).2.re = y := fun t => expC hy hw (he ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ t))
    refine ⟨a, fun i j _ => ((e j).trans (e i).symm).le, he.symm, ?_⟩
    rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite]
    exact hr
theorem infinite_component_quotient (hIA : InducedArchimedeanParameters) (hRc : QuotientMapComposition) (hTC : T5C) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ)
    (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x) {V₀ : Submodule ℂ (Fa K (∑ i, m i))} (hi : IsIrreducibleAdelicSubquotient V₀ (globalInducedModule π))
    (hTR : ∀ (β : SymplecticTransfer.Blocks (∑ i, m i)) a ε, Card β a → (∀ s t, s < t → (a t).2 < (a s).2 + 1) →
      (∀ t, ∃ i, |(a t).2 - x i| < 1 / 2) → ∀ N < realStandardModule β a ε, IsGK N →
      HasOrderedRealStandardModule (HasNonzeroMapToQuotient N (realStandardModule β a ε)) (Finset.univ.val.map a)) (w) : InfinitePlaceQuotientCondition π V₀ (globalInducedModule π) w := by
  obtain ⟨hR, hC⟩ := (hIA K r m h π).2 x hx ha V₀ hi.2.2.1
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨β, a, ε, hc, he, hv, hn, hr⟩ := hR ⟨w, hw⟩
    have gk : IsGK (realStandardModule β a ε) := AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β a ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
    obtain ⟨N, hN, gN, hM⟩ := hRc ℝ _ (GK K _) (jR ⟨w, hw⟩) V₀ (globalInducedModule π) (realStandardModule β a ε) gk (stable_real_place hi.1 _) hr
    obtain ⟨β', a', ε', hc', ha', he', hq⟩ := hTR β a ε hc hv hn N hN gN
    exact ⟨β', a', ε', hc', ha', he.symm.trans he', hM _ hq⟩
  · obtain ⟨a, he, hv, hr⟩ := hC ⟨w, hw⟩
    have gk : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ AutomorphicRepresentationsGL.Loc.isGK_span_prin
    obtain ⟨N, hN, gN, hM⟩ := hRc ℂ _ (GK K _) (jC ⟨w, hw⟩) V₀ (globalInducedModule π) _ gk (stable_complex_place hi.1 _) hr
    obtain ⟨a', ha', he', hq⟩ := hTC _ a hv N hN gN
    exact ⟨a', ha', he.symm.trans he', hM _ hq⟩
end InducedModule.InducedIrreducibleQuotient
end
end

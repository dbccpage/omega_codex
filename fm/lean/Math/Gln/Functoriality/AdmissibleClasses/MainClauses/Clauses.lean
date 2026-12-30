import Gln.Functoriality.AdmissibleClasses.MainClauses.Statement
import Gln.Functoriality.AdmissibleClasses.Statements.FieldClass
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.EssentiallySquareIntegrable
import Gln.Functoriality.Statements.LocalFields.Transport.HarrisTaylor
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorCharacterisation
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
variable {Ad : ∀ (K : Type) [Field K], Prop} {𝒞 : CharactersWithLocalConditions.Fld → Prop}
namespace AutomorphicRepComparison.ClausesOverClass
section
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP)
def TemperednessHypothesesOverClass (𝒞 : Fld → Prop) : Prop := AutomorphicHypotheses → AdmissibleClasses.P.MainClauseHypotheses 𝒞 → CuspidalModelLifting → AllL fun rec k _ K _ _ σ => 𝒞 k → ∀ n (ρ : Rep K n) π' (φ : Fam K n), IsRepresentationOfModelCuspForm rec σ ρ π' → π'.Unitary →
  FamPar σ φ (famC π') → ρ.RepTemperedAlmostEverywhere ∨ n ≤ 6 ∨ (n = 7 ∧ ρ.EssSelfDual) ∨ (∃ v, (φ.fin v).IsTemperedParameter) ∨ (∃ τ, HasExponentRealPart (φ.inf τ) 0) ∨ (∃ v C, ∀ w i j, ‖(φ.fin v).ρ w i j‖ ≤ C) ∨
    (∃ v t, (φ.fin v).IsEssentiallyDiscreteParameter t) ∨ (∃ τ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (φ.inf τ) b l s ∧ ∀ i j, ∃ d : ℤ, (s i + l i / 2 - (s j + l j / 2)).re = d) →
  IsTemperedFamily (famC π')
end
open RamanujanSelberg (Pl)
open SymmetricPowerDeduction.Loc (sup)
theorem temperednessHypothesesOverClass_holds : TemperednessHypothesesOverClass 𝒞 := by
  intro kit kd lift a ε rec hL k _ K _ _ σ hAd n ρ π' φ hk hU hF hyp
  have hn : 0 < n := hk.cusp.1
  have c3 := kd.c3 k hAd
  have c67 := kd.c67 k hAd
  change TotallyRealAndCMFunctoriality.Tempered (ParameterExponents.uc π' hn hU)
  rcases hyp with h | h | ⟨h7, h⟩ | ⟨v, h⟩ | ⟨τ, h⟩ | ⟨v, C, h⟩ | ⟨v, t, h⟩ | ⟨τ, b, l, s, w, h⟩
  · exact ParameterExponents.ae_case kit.parU c3 hk hn hU h
  · exact c67 _ (.inl h)
  · exact ParameterExponents.self_case c67 ((lift a ε rec hL k K σ 1).1) hk hn hU h7 h
  · exact kd.oneF k hAd (ParameterExponents.uc π' hn hU) ⟨_, (((kit.df.lc k K σ v).2.2.2 n _ _ (hF.1 v)).1.1 h)⟩
  · have e := (((kit.di.ex k K τ (τ.comp σ.toRingHom) n (famC π') (ParameterExponents.real_comp σ τ)).2 (φ.inf τ) (hF.2 τ)).2.1 0).1 h
    rw [ParameterExponents.atEmbedding_cuspFamily] at e
    exact kd.oneI k hAd (ParameterExponents.uc π' hn hU) ⟨τ.comp σ.toRingHom, ParameterExponents.int_inf (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) _ e⟩
  · exact c3 _ (.inl ⟨_, ParameterExponents.cong_sup _ (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU))
      (((kit.df.lc k K σ v).2.2.2 n _ _ (hF.1 v)).2.2.1 ⟨C, h⟩)⟩)
  · obtain ⟨x, hx⟩ := kit.gm.2.1 k K σ v n _ _ t (hF.1 v) h
    exact c3 _ (.inl ⟨_, ParameterExponents.cong_ess _ (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) x t hx⟩)
  · have e := ((kit.di.ex k K τ (τ.comp σ.toRingHom) n (famC π') (ParameterExponents.real_comp σ τ)).2 (φ.inf τ) (hF.2 τ)).2.2 b l s w
    rw [ParameterExponents.atEmbedding_cuspFamily] at e
    exact c3 _ (.inr ⟨τ.comp σ.toRingHom, ParameterExponents.cong_inf (TotallyRealFunctoriality.ofUnitaryCusp (ParameterExponents.uc π' hn hU)) _ l s e h⟩)
end AutomorphicRepComparison.ClausesOverClass
namespace AutomorphicRepComparison.FormalSumUnramified.TensorClausesOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
theorem ramanujan (kit : AutomorphicHypotheses) (kd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (lc : CuspidalModelLifting) (rl : RamanujanAlmostSquareIntegrableOfBounded) (ri : AutomorphicRepComparison.ClausesOverClass.TemperednessHypothesesOverClass 𝒞) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : 𝒞 k) : Ramanujan F rec := by
  intro n π φ hc hu hr hyp
  obtain ⟨π₁, L⟩ := (lc a ε rec h k F σ n).1 π hc
  have U := L.uni.1 hu
  have P := (L.rc φ).1 hr
  have T := ri kit kd lc a ε rec h k F σ hk n π π₁ φ L U P (Or.inr hyp)
  have R := rl kit a ε rec h k F σ n π π₁ L U T
  exact ⟨R.1, R.2 φ P, fun v b hb => sat_one kit.sch L T v b hb⟩

theorem exponent_eq_of_rank_le_six₂ (kit : AutomorphicHypotheses) (kd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (lc : CuspidalModelLifting) (ri : AutomorphicRepComparison.ClausesOverClass.TemperednessHypothesesOverClass 𝒞) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : 𝒞 k) {n : ℕ}
    (π₁ : Cusp k (Fin n)) (x : ℝ) (hn : 0 < n) (E : HasDeterminantExponent π₁ x) (c : n ≤ 6) : ∀ v, ∀ p ∈ (famC π₁).fin v, p.2 = x := by
  obtain ⟨ρ, L⟩ := (lc a ε rec h k F σ n).2 hn (π₁.twAbs (-x : ℝ))
  obtain ⟨φ, hφ⟩ := L.ex
  exact exponent_eq_of_tempered_twist kit.sch kit.df.dim π₁ x (ri kit kd lc a ε rec h k F σ hk n ρ _ φ L E hφ (Or.inr (Or.inl c)))

theorem tensor (gn : MonodromyZeroOnModel) (kit : AutomorphicHypotheses) (kd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (ri : AutomorphicRepComparison.ClausesOverClass.TemperednessHypothesesOverClass 𝒞) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : 𝒞 k) :
    Tensor F rec (Formal rec) := by
  intro n n' π π' x x' hc hc' he he'
  obtain ⟨π₁, L⟩ := (lc a ε rec h k F σ n).1 π hc
  obtain ⟨π₂, L'⟩ := (lc a ε rec h k F σ n').1 π' hc'
  have E := (L.expo x).1 he
  have E' := (L'.expo x').1 he'
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨φ', hφ'⟩ := L'.ex
  obtain ⟨ψ₀, hs, hsup, hten, hc2⟩ := (tw kit.sch kit.df.dim k).2.1 (kd.c2 k hk) n n' π₁ π₂ x x' hc.1 hc'.1 E E'
  have S := ls a ε rec h k F σ
  obtain ⟨⟨ψ, hψ⟩, hf⟩ := S.1 ψ₀ _ _ hs
  have D := fun v => ((kit.df.lc k F σ v).2.1 _ _ _ _ _ _ _ _ _ (hφ.1 v) (hφ'.1 v) (hψ.1 v))
  refine ⟨φ, φ', ψ, (L.rc φ).2 hφ, (L'.rc φ').2 hφ', hf ψ hψ, fun v => (D v).2.1 (hsup _), fun v n0 n0' => ?_, fun c => ?_⟩
  · exact (D v).1.1 (hten _ (gn k F σ v _ _ _ (hφ.1 v) n0) (gn k F σ v _ _ _ (hφ'.1 v) n0'))
  · have c' : (∀ᶠ v in cofinite, ∀ a ∈ (famC π₁).fin v, a.2 = x) ∨ (∀ᶠ v in cofinite, ∀ a ∈ (famC π₂).fin v, a.2 = x') := by
      rcases c with c | c | c | c
      · exact Or.inl (Eventually.of_forall (exponent_eq_of_rank_le_six₂ kit kd lc ri h σ hk π₁ x hc.1 E c))
      · exact Or.inr (Eventually.of_forall (exponent_eq_of_rank_le_six₂ kit kd lc ri h σ hk π₂ x' hc'.1 E' c))
      · exact Or.inl (eventually_exponent_eq_of_pureAE kit.sch L x c)
      · exact Or.inr (eventually_exponent_eq_of_pureAE kit.sch L' x' c)
    obtain ⟨h0, hi⟩ := hc2 c'
    refine ⟨⟨fun v => ?_, fun τ => ?_⟩, (S.1 ψ₀ _ _ h0).2 ψ hψ⟩
    · exact (D v).1.1 (hi.1 _)
    · exact (kit.di.lc k F σ τ).2.1 _ _ _ _ _ _ _ _ _ (hφ.2 τ) (hφ'.2 τ) (hψ.2 τ) hi

theorem symPower (kit : AutomorphicHypotheses) (kd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : 𝒞 k) :
    SymPower F rec (Formal rec) := by
  intro π x j hc he
  obtain ⟨π₁, L⟩ := (lc a ε rec h k F σ 2).1 π hc
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨ψ₀, N, hs, hy⟩ := (tw kit.sch kit.df.dim k).1 (kd.c4 k hk) π₁ x j ((L.expo x).1 he)
  have S := ls a ε rec h k F σ
  obtain ⟨v⟩ := place k
  have hN : N = j + 1 := by
    rw [← S.2.1 ψ₀ N _ hs v]
    exact (kit.df.dim.2.1 _ j _ _ (hy.1 v)).1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, hf⟩ := S.1 ψ₀ _ _ hs
  refine ⟨φ, ψ, (L.rc φ).2 hφ, ⟨fun v => ?_, fun τ => ?_⟩, hf ψ hψ⟩
  · exact (kit.df.lc k F σ v).2.2.1 j _ _ _ _ (hφ.1 v) (hψ.1 v) (hy.1 _)
  · exact (kit.di.lc k F σ τ).2.2 j _ _ _ _ (hφ.2 τ) (hψ.2 τ) hy
end AutomorphicRepComparison.FormalSumUnramified.TensorClausesOverClass
namespace AutomorphicRepComparison.ArtinRepresentationModel.ArtinClauseOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
theorem artin (hk : AutomorphicHypotheses) (hd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (hm : Models) (md : AdmissibleClasses.P.Mod Ad 𝒞) (hl : CuspidalModelLifting) :
    AllR fun rec => ∀ (F : Type) [Field F] [NumberField F], Ad F → StrongArtin F rec (Par.AdmKernel Ad F) := by
  intro a ε rec hL F _ _ hF N r hc hN hirr hker
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 F
  obtain ⟨j, ρ, hG, hρc, -, up, -, irr, -⟩ := hk.df.galEx k F σ N r hc
  obtain ⟨M, _, _, _, ι, hM, hι⟩ := hker
  obtain ⟨k', _, h, e, hk'⟩ := kerField σ j hG.1 M ι
  have ak : 𝒞 k := md k F σ hF
  have ak' : 𝒞 k' := md k' M e hM
  have triv : ∀ g : Gal k, (g : CharactersWithLocalConditions.G) ∈ Gal k' → ρ g = 1 := by
    intro g hg
    obtain ⟨g', hg'⟩ := up g
    have : r g' = 1 := hι g' fun x => by
      apply j.injective
      rw [hg']
      exact hg ⟨_, (hk' _).2 ⟨x, rfl⟩⟩
    rw [hG.2 g g' hg', this]
    rfl
  obtain ⟨⟨⟨n, π⟩, h0, hU⟩, hn, hA, hI⟩ := hd.c5 k k' h ak ak' N ρ (irr hN hirr) triv
  obtain rfl : n = N := hn
  obtain ⟨ρ', hρ'⟩ := (hl a ε rec hL k F σ n).2 h0 π
  obtain ⟨φ, hφ⟩ := hρ'.ex
  refine ⟨ρ', φ, hρ'.cusp, hρ'.uni.2 hU, (hρ'.rc φ).2 hφ, fun v ι₀ h₀ => ?_, ?_⟩
  · obtain ⟨V, hV, hw, hp⟩ := hA (plE σ v)
    have hf : FinPar σ v (φ.fin v) V.par := by
      have := hφ.1 v
      rwa [show (famC π).fin (plE σ v) = V.par from hp] at this
    exact hk.df.gal k F σ n r j ρ v (φ.fin v) V hG hρc hV hw hf ι₀ h₀
  · exact hk.di.gal k F σ n r j ρ φ (famC π) hG hφ hI
end AutomorphicRepComparison.ArtinRepresentationModel.ArtinClauseOverClass
namespace AutomorphicRepComparison.ClausesOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
theorem tTr (kit : AutomorphicHypotheses) (kd : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (tw : TwJ) (md : Models) (md' : AdmissibleClasses.P.Mod Ad 𝒞) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) :
    AllR fun rec => ∀ (F : Type) [Field F] [NumberField F], Ad F → ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Ad K →
      Induction F rec (Formal rec) K ∧ BaseChange F rec (Formal rec) K := by
  intro a ε rec hL F _ _ hF K _ _ _ hK
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := md.2.1 F K
  have hf : 𝒞 f := md' f F s hF
  have hk : 𝒞 k := md' k K σ hK
  have J := (tw kit.sch kit.df.dim f).2.2 k h
  exact ⟨Tr.ind kit lc ls hL h s σ hs (J.1 (kd.c1 f k h hf hk)), Tr.res kit lc ls hL h s σ hs (J.2 (kd.c6 f k h hf hk))⟩
theorem clauses_mono (rec : LocalCorrespondence.Rec) (A B : Notion)
    (h : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (ψ : Fam F n) (u : Set ℝ), A ψ u → B ψ u)
    (hc : Par.Clauses Ad rec A) : Par.Clauses Ad rec B := by
  intro F _ _ hF
  obtain ⟨t, s, ra, ar, ik⟩ := hc F hF
  refine ⟨?_, ?_, ra, ar, fun K _ _ _ hK => ?_⟩
  · intro n n' π π' x x' a b c d
    obtain ⟨φ, φ', ψ, h1, h2, h3, h4, h5, h6⟩ := t n n' π π' x x' a b c d
    exact ⟨φ, φ', ψ, h1, h2, h _ _ _ _ h3, h4, h5, fun q => ⟨(h6 q).1, h _ _ _ _ (h6 q).2⟩⟩
  · intro π x k a b
    obtain ⟨φ, ψ, h1, h2, h3⟩ := s π x k a b
    exact ⟨φ, ψ, h1, h2, h _ _ _ _ h3⟩
  · obtain ⟨i1, i2⟩ := ik K hK
    refine ⟨fun n π x a b => ?_, fun n π x a b => ?_⟩
    · obtain ⟨φ, ψ, h1, h2, h3⟩ := i1 n π x a b
      exact ⟨φ, ψ, h1, h2, h _ _ _ _ h3⟩
    · obtain ⟨φ, ψ, h1, h2, h3⟩ := i2 n π x a b
      exact ⟨φ, ψ, h1, h2, h _ _ _ _ h3⟩
theorem clauses0 (k : AutomorphicHypotheses) (g : MonodromyZeroOnModel) (d : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (md : AdmissibleClasses.P.Mod Ad 𝒞) : AllR fun rec => Par.Clauses Ad rec (Formal rec) := by
  intro a ε rec h F _ _ hF
  obtain ⟨f, _, ⟨σ⟩⟩ := models.1 F
  have hf : 𝒞 f := md f F σ hF
  exact ⟨FormalSumUnramified.TensorClausesOverClass.tensor g k d twJ (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) temperednessHypothesesOverClass_holds h σ hf, FormalSumUnramified.TensorClausesOverClass.symPower k d twJ (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) h σ hf,
    FormalSumUnramified.TensorClausesOverClass.ramanujan k d (cuspidalModelLifting_holds k) ramL temperednessHypothesesOverClass_holds h σ hf, ArtinRepresentationModel.ArtinClauseOverClass.artin k d models md (cuspidalModelLifting_holds k) a ε rec h F hF,
    tTr k d twJ models md (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) a ε rec h F hF⟩
end AutomorphicRepComparison.ClausesOverClass
namespace AdmissibleClasses.P
theorem main (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (d : MainClauseHypotheses 𝒞) (md : Mod Ad 𝒞) : AutomorphicRepresentation.Par.Main Ad := by
  obtain ⟨l, lg, M⟩ := AutomorphicRepresentation.mainOf hG
  refine ⟨l, lg, fun a ε rec h => ?_⟩
  obtain ⟨wd, I, -, c⟩ := M a ε rec h
  exact ⟨wd, I, AutomorphicRepComparison.ClausesOverClass.clauses_mono rec _ _ (fun _ _ _ _ ψ u q => AutomorphicRepComparison.PlaceInclusionComparison.formal_auto rec _ I ψ u q)
    (AutomorphicRepComparison.ClausesOverClass.clauses0 (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) WeilDeligneDictionary.gN0 d md a ε rec h), c⟩
end AdmissibleClasses.P
end

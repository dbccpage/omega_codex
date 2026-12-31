import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSums
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Twisting
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.InductionBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.BoundedTempered
import Gln.Functoriality.Statements.AutomorphicRepresentations.Temperedness
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.IsobaricSums
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.StrongMultiplicityOne
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.ConstantFunctions
section
namespace AutomorphicRepComparison
theorem tLs : TLs := FormalSumTransport.main
end AutomorphicRepComparison
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace FormalSumUnramified
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymmetricPowerDeduction.Loc (Unr sat shift)

theorem q_gt (x : WeilDeligneTheory.Pt) : (1 : ℝ) < x.q := by
  have hq : 1 < x.q := (LocalCoefficients.wlf.weil.phi x).2.2.1
  exact_mod_cast hq

theorem norm_pow (x : WeilDeligneTheory.Pt) (t : ℝ) : ‖((x.q : ℕ) : ℂ) ^ (-(t : ℂ))‖ = (x.q : ℝ) ^ (-t) := by
  have hq := (LocalCoefficients.wlf.weil.phi x).2.2.1
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp

theorem exponent_eq_of_unramified_of_norm_sat (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (hu : Unr φ) (t : ℝ) (hs : ∀ z ∈ sat φ, ‖z‖ = (x.q : ℝ) ^ (-t)) :
    ∀ a ∈ φ, a.2 = t := by
  intro a ha
  have h1 := hs _ (Multiset.mem_map_of_mem _ ha)
  have h2 : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := WeilDeligneTheory.IsUnramifiedIrreducible.norm LocalCoefficients.wlf.weil x (hu a ha).2
  change ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * ((x.q : ℕ) : ℂ) ^ (-(a.2 : ℂ))‖ = _ at h1
  rw [norm_mul, h2, one_mul, norm_pow] at h1
  have := (Real.strictMono_rpow_of_base_gt_one (q_gt x)).injective h1
  linarith

theorem unr_one (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (hu : Unr φ) (h : ∀ a ∈ φ, a.2 = 0) : ∀ z ∈ sat φ, ‖z‖ = 1 := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
  have h2 : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := WeilDeligneTheory.IsUnramifiedIrreducible.norm LocalCoefficients.wlf.weil x (hu a ha).2
  change ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * ((x.q : ℕ) : ℂ) ^ (-(a.2 : ℂ))‖ = 1
  rw [norm_mul, h2, one_mul, norm_pow, h a ha]
  simp

section
variable {k : Fld} [NumberField k] {n : ℕ}
theorem par_sph (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (v : Pl k) :
    ((π.loc v).Sph ↔ Unr ((famC π).fin v)) ∧ ((π.loc v).Sph → sat ((famC π).fin v) = satR π v) := by
  have P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems := LocalLanglandsCorrespondence.recs.locP S
  have g : (π.loc v).Good := (LocalHarmonicAnalysis.locAll.1 _ _ π v).1.1
  refine ⟨P.cas (WeilDeligneTheory.ptV k v) _ _ g, fun s => ?_⟩
  obtain ⟨z, h, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g s
  obtain ⟨α, a, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.loc v) α ∧ t = ms α) ⟨_, _, h, rfl⟩
  exact (Lt.hecke_sat LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g a).2.trans e.symm

theorem tw_back (π : Cusp k (Fin n)) (x : ℝ) : (π.twAbs (-x : ℝ)).twAbs x = π := by
  rw [twAbs_add, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, twAbs_zero]

theorem fin_tw (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) (π : Cusp k (Fin n)) (x : ℝ) (v : Pl k) :
    (famC π).fin v = shift x ((famC (π.twAbs (-x : ℝ))).fin v) := by
  conv_lhs => rw [← tw_back π x]
  exact (D.1 S (WeilDeligneTheory.ptV k v) n _).2 x

theorem residueCard_modelPlace_eq {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (v : Pl K) :
    ((WeilDeligneTheory.ptV k (plE σ v)).q : ℝ) = RamanujanSelberg.q v := by
  have e : (WeilDeligneTheory.ptV k (plE σ v)).q = Ideal.absNorm (plE σ v).asIdeal := by
    change Nat.card (𝓞 k ⧸ (WeilDeligneTheory.ptV k (plE σ v)).P.under (𝓞 k)) = _
    have ov : Ideal.under (𝓞 k) (WeilDeligneTheory.ptV k (plE σ v)).P = (plE σ v).asIdeal := (WeilDeligneTheory.ptV k (plE σ v)).ov
    rw [ov]
    rfl
  rw [e]
  exact (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm

variable {K : Type} [Field K] [NumberField K] {rec : LocalCorrespondence.Rec} {σ : k ≃+* K}

theorem eventually_exponent_eq_of_pureAE (S : SupercuspidalCorrespondenceExists) {ρ : Rep K n} {π' : Cusp k (Fin n)} (L : IsRepresentationOfModelCuspForm rec σ ρ π') (x : ℝ) (h : ρ.IsTwistTemperedAlmostEverywhere x) :
    ∀ᶠ v in cofinite, ∀ a ∈ (famC π').fin v, a.2 = x := by
  have ev := ((plE σ).symm.injective.tendsto_cofinite).eventually h
  filter_upwards [ev] with w hw
  obtain ⟨a, hs, hn⟩ := hw
  obtain ⟨s, e⟩ := (L.sat _ a).1 hs
  have hq := residueCard_modelPlace_eq σ ((plE σ).symm w)
  rw [Equiv.apply_symm_apply] at s e hq
  have P := par_sph S π' w
  refine exponent_eq_of_unramified_of_norm_sat _ _ (P.1.1 s) x ?_
  rw [P.2 s, e, hq]
  exact hn

theorem sat_one (S : SupercuspidalCorrespondenceExists) {ρ : Rep K n} {π' : Cusp k (Fin n)} (L : IsRepresentationOfModelCuspForm rec σ ρ π') (T : IsTemperedFamily (famC π'))
    (v : Pl K) (a : Multiset ℂ) (hs : ρ.HasSatakeParameters v a) : ∀ z ∈ a, ‖z‖ = 1 := by
  obtain ⟨s, rfl⟩ := (L.sat v a).1 hs
  have P := par_sph S π' (plE σ v)
  rw [← P.2 s]
  exact unr_one _ _ (P.1.1 s) (T.1 _)

theorem exponent_eq_of_tempered_twist (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) (π : Cusp k (Fin n)) (x : ℝ) (T : IsTemperedFamily (famC (π.twAbs (-x : ℝ)))) :
    ∀ v, ∀ a ∈ (famC π).fin v, a.2 = x := by
  intro v p hp
  rw [fin_tw S D π x v] at hp
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hp
  simp [T.1 v b hb]
end
end FormalSumUnramified
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP)
namespace FormalSumUnramified
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem place (K : Type) [Field K] [NumberField K] : Nonempty (Pl K) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩⟩

theorem ramanujan (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (lc : CuspidalModelLifting) (rl : RamanujanAlmostSquareIntegrableOfBounded) (ri : RamanujanTemperednessOnModel) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : SolubleTowers.Adm k) : Ramanujan F rec := by
  intro n π φ hc hu hr hyp
  obtain ⟨π₁, L⟩ := (lc a ε rec h k F σ n).1 π hc
  have U := L.uni.1 hu
  have P := (L.rc φ).1 hr
  have T := ri kit kd lc a ε rec h k F σ hk n π π₁ φ L U P (Or.inr hyp)
  have R := rl kit a ε rec h k F σ n π π₁ L U T
  exact ⟨R.1, R.2 φ P, fun v b hb => sat_one kit.sch L T v b hb⟩

theorem exponent_eq_of_rank_le_six (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (lc : CuspidalModelLifting) (ri : RamanujanTemperednessOnModel) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : SolubleTowers.Adm k) {n : ℕ}
    (π₁ : Cusp k (Fin n)) (x : ℝ) (hn : 0 < n) (E : HasDeterminantExponent π₁ x) (c : n ≤ 6) : ∀ v, ∀ p ∈ (famC π₁).fin v, p.2 = x := by
  obtain ⟨ρ, L⟩ := (lc a ε rec h k F σ n).2 hn (π₁.twAbs (-x : ℝ))
  obtain ⟨φ, hφ⟩ := L.ex
  exact exponent_eq_of_tempered_twist kit.sch kit.df.dim π₁ x (ri kit kd lc a ε rec h k F σ hk n ρ _ φ L E hφ (Or.inr (Or.inl c)))

theorem tensor (gn : MonodromyZeroOnModel) (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (ri : RamanujanTemperednessOnModel) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : SolubleTowers.Adm k) :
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
      · exact Or.inl (Eventually.of_forall (exponent_eq_of_rank_le_six kit kd lc ri h σ hk π₁ x hc.1 E c))
      · exact Or.inr (Eventually.of_forall (exponent_eq_of_rank_le_six kit kd lc ri h σ hk π₂ x' hc'.1 E' c))
      · exact Or.inl (eventually_exponent_eq_of_pureAE kit.sch L x c)
      · exact Or.inr (eventually_exponent_eq_of_pureAE kit.sch L' x' c)
    obtain ⟨h0, hi⟩ := hc2 c'
    refine ⟨⟨fun v => ?_, fun τ => ?_⟩, (S.1 ψ₀ _ _ h0).2 ψ hψ⟩
    · exact (D v).1.1 (hi.1 _)
    · exact (kit.di.lc k F σ τ).2.1 _ _ _ _ _ _ _ _ _ (hφ.2 τ) (hφ'.2 τ) (hψ.2 τ) hi

theorem symPower (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (hk : SolubleTowers.Adm k) :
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

end FormalSumUnramified

theorem tTs : TTs := by
  intro gn kit kd tw md lc ls rl ri a ε rec h F _ _ hF
  obtain ⟨k, _, ⟨σ⟩⟩ := md.1 F
  have hk : SolubleTowers.Adm k := md.2.2.1 k F σ hF
  exact ⟨FormalSumUnramified.tensor gn kit kd tw lc ls ri h σ hk, FormalSumUnramified.symPower kit kd tw lc ls h σ hk,
    FormalSumUnramified.ramanujan kit kd lc rl ri h σ hk⟩

end AutomorphicRepComparison
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
namespace ArtinRepresentationModel
theorem real_comp {k F : Type} [Field k] [Field F] (σ : k ≃+* F) (τ : F →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    have := congrArg (fun f : F →+* ℂ => f (σ x)) h
    simpa using this
  · intro h
    ext x
    have := congrArg (fun f : k →+* ℂ => f (σ.symm x)) h
    simpa using this

theorem wellDef (hk : AutomorphicHypotheses) (hm : Models) (hl : CuspidalModelLifting) : AllR WellDefined := by
  intro a ε rec hL F _ _ n ρ hρ
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 F
  obtain ⟨π, hπ⟩ := ((hl a ε rec hL k F σ n).1 ρ hρ)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (AutomorphicRepresentationsGL.cusps k n π).2.2.2.2.2.2 hρ.1
    refine ⟨-y, (hπ.expo _).2 ?_⟩
    simpa [HasDeterminantExponent] using hy
  · obtain ⟨φ, hφ⟩ := hπ.ex
    exact ⟨φ, (hπ.rc φ).2 hφ⟩
  · intro φ φ' h h'
    have p := (hπ.rc φ).1 h
    have p' := (hπ.rc φ').1 h'
    refine ⟨fun v => ?_, fun τ => ?_⟩
    · have e := ((hk.df.ex k F σ v n).2 (φ.fin v)).2 _ (p.1 v)
      exact (e.2.2 (φ'.fin v)).1 (p'.1 v)
    · have e := ((hk.di.ex k F τ (τ.comp σ.toRingHom) n (famC π) (real_comp σ τ)).2 (φ.inf τ) (p.2 τ)).1
      exact (e (φ'.inf τ)).1 (p'.2 τ)

theorem kerField {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
    (j : AlgebraicClosure F ≃+* CharactersWithLocalConditions.Qb) (hj : ∀ a : k, j (algebraMap F _ (σ a)) = a)
    (M : Type) [Field M] [NumberField M] [Algebra F M] (ι : M →ₐ[F] AlgebraicClosure F) :
    ∃ (k' : Fld) (_ : NumberField k') (h : k ≤ k') (_ : k' ≃+* M), ∀ z : CharactersWithLocalConditions.Qb, z ∈ k' ↔ ∃ x : M, j (ι x) = z := by
  let f : M →ₐ[ℚ] CharactersWithLocalConditions.Qb := ((j : AlgebraicClosure F →+* CharactersWithLocalConditions.Qb).comp (ι : M →+* AlgebraicClosure F)).toRatAlgHom
  have hf : ∀ x, f x = j (ι x) := fun x => rfl
  let e : M ≃ₐ[ℚ] f.fieldRange := AlgEquiv.ofInjectiveField f
  have : FiniteDimensional ℚ f.fieldRange := e.toLinearEquiv.finiteDimensional
  have : NumberField f.fieldRange := ⟨⟩
  have mem : ∀ z : CharactersWithLocalConditions.Qb, z ∈ f.fieldRange ↔ ∃ x : M, j (ι x) = z := fun z => by
    simp [AlgHom.mem_fieldRange, hf]
  refine ⟨f.fieldRange, inferInstance, ?_, e.symm.toRingEquiv, mem⟩
  intro a ha
  refine (mem a).2 ⟨algebraMap F M (σ ⟨a, ha⟩), ?_⟩
  rw [AlgHom.commutes]
  exact hj ⟨a, ha⟩

theorem artin (hk : AutomorphicHypotheses) (hd : AdmissibleModelClauses) (hm : Models) (hl : CuspidalModelLifting) :
    ForAllAdmissibleFields fun rec F _ _ => StrongArtin F rec (AdmKernel F) := by
  intro a ε rec hL F _ _ hF N r hc hN hirr hker
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 F
  obtain ⟨j, ρ, hG, hρc, -, up, -, irr, -⟩ := hk.df.galEx k F σ N r hc
  obtain ⟨M, _, _, _, ι, hM, hι⟩ := hker
  obtain ⟨k', _, h, e, hk'⟩ := kerField σ j hG.1 M ι
  have ak : SolubleTowers.Adm k := hm.2.2.1 k F σ hF
  have ak' : SolubleTowers.Adm k' := hm.2.2.1 k' M e hM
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
end ArtinRepresentationModel
theorem tAr : TAr := fun hk hd hm hl => ⟨ArtinRepresentationModel.artin hk hd hm hl, ArtinRepresentationModel.wellDef hk hm hl⟩
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace PlaceInclusionComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (GLv)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter)
section iso
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V₀ V₁ W V : Submodule ℂ (Fa K n)}

theorem exists_finiteInclusion_eq (v : Pl K) (g : GLv (Fin n) v) : ∃ h, finitePlaceEmbeddingGL (ι := Fin n) v g = ((1, h) : GK K n) :=
  ⟨_, rfl⟩

theorem exists_realInclusion_eq (w : RP K) (k : GLFin n ℝ) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) :
    ∃ k' ∈ ArchimedeanMaximalCompactGL K n, jR (ι := Fin n) w k = ((k', 1) : GK K n) := by
  refine ⟨(Pi.mulSingle w k, 1), ?_, rfl⟩
  refine ⟨?_, one_mem _⟩
  intro u _
  by_cases h : u = w
  · subst h; simpa using hk
  · simp [Pi.mulSingle_eq_of_ne h, one_mem]

theorem exists_complexInclusion_eq (w : CP K) (k : GLFin n ℂ) (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) :
    ∃ k' ∈ ArchimedeanMaximalCompactGL K n, jC (ι := Fin n) w k = ((k', 1) : GK K n) := by
  refine ⟨(1, Pi.mulSingle w k), ?_, rfl⟩
  refine ⟨one_mem _, ?_⟩
  intro u _
  by_cases h : u = w
  · subst h; simpa using hk
  · simp [Pi.mulSingle_eq_of_ne h, one_mem]

theorem loc_pass (h : IsIrreducibleAdelicSubquotient V₀ V₁) (hI : IsAdelicSubquotientIso V₀ V₁ W V) (v : Pl K) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ (GLv (Fin n) v) Y) (hL : IsSubquotientLocalComponent V₀ V₁ v σ) : IsSubquotientLocalComponent W V v σ := by
  obtain ⟨-, -, hlt, -⟩ := h
  obtain ⟨I, hV, hI⟩ := hI
  obtain ⟨T, ⟨y, hy⟩, hT⟩ := hL
  have hle : V₁.map I ≤ V := by rw [← hV]; exact le_sup_left
  refine ⟨I ∘ₗ T, ⟨y, fun e => hy (((hI _ (hT y).1).1).1 e)⟩, fun y => ⟨hle ⟨_, (hT y).1, rfl⟩, fun g => ?_⟩⟩
  obtain ⟨b, hb⟩ := exists_finiteInclusion_eq v g
  have h1 := (hT y).2 g
  have h3 : I (T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y)) ∈ W :=
    ((hI _ (hlt.le h1)).1).2 h1
  have h4 := (hI _ (hT y).1).2.2.2 b
  rw [← hb] at h4
  have := W.add_mem h3 h4
  simpa [map_sub] using this

theorem recv_pass (hlt : V₀ ≤ V₁) {I : Fa K n →ₗ[ℂ] Fa K n} (hV : V₁.map I ≤ V) (h0 : ∀ f ∈ V₁, I f ∈ W ↔ f ∈ V₀)
    (hk : ∀ k ∈ ArchimedeanMaximalCompactGL K n, ∀ f ∈ V₁, I (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (I f) ∈ W)
    {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n)
    (hj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ k' ∈ ArchimedeanMaximalCompactGL K n, j k = ((k', 1) : GK K n))
    (hl : ∀ X, ∀ f ∈ V₁, I (lieDerivativeAlong j X f) - lieDerivativeAlong j X (I f) ∈ W)
    (M : Set (GLFin n 𝕜 → ℂ)) (hR : SubquotientReceivesModule V₀ V₁ j M) : SubquotientReceivesModule W V j M := by
  obtain ⟨T, ⟨f, hf, hy⟩, hT⟩ := hR
  refine ⟨I ∘ₗ T, ⟨f, hf, fun e => hy ((h0 _ (hT f hf).1).1 e)⟩, fun f hf => ⟨hV ⟨_, (hT f hf).1, rfl⟩, fun k hk' => ?_, fun X => ?_⟩⟩
  · obtain ⟨k', hk1, hb⟩ := hj k hk'
    have h1 := (hT f hf).2.1 k hk'
    have h3 := (h0 _ (hlt h1)).2 h1
    have h4 := hk k' hk1 _ (hT f hf).1
    rw [← hb] at h4
    have := W.add_mem h3 h4
    simpa [map_sub] using this
  · have h1 := (hT f hf).2.2 X
    have h3 := (h0 _ (hlt h1)).2 h1
    have h4 := hl X _ (hT f hf).1
    have := W.add_mem h3 h4
    simpa [map_sub] using this

theorem std_pass (h : IsIrreducibleAdelicSubquotient V₀ V₁) (hI : IsAdelicSubquotientIso V₀ V₁ W V) (w : InfinitePlace K) (re : RP K → ArchimedeanWeilGroup.RealParameter₃) (co : CP K → ArchimedeanWeilGroup.ComplexParameter₄)
    (hS : StdAt V₀ V₁ w re co) : StdAt W V w re co := by
  obtain ⟨-, -, hlt, -⟩ := h
  obtain ⟨I, hV, hI⟩ := hI
  have hle : V₁.map I ≤ V := by rw [← hV]; exact le_sup_left
  have h0 : ∀ f ∈ V₁, I f ∈ W ↔ f ∈ V₀ := fun f hf => (hI f hf).1
  have hk : ∀ k ∈ ArchimedeanMaximalCompactGL K n, ∀ f ∈ V₁, I (rt ((k, 1) : GK K n) f) - rt ((k, 1) : GK K n) (I f) ∈ W :=
    fun k hk f hf => (hI f hf).2.2.1 k hk
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨β, a, ε, h1, h2, h3, h4⟩ := hS.1 hw
    exact ⟨β, a, ε, h1, h2, h3, recv_pass hlt.le hle h0 hk _ (exists_realInclusion_eq _) (fun X f hf => (hI f hf).2.1.1 _ X) _ h4⟩
  · obtain ⟨a, h2, h3, h4⟩ := hS.2 hw
    exact ⟨a, h2, h3, recv_pass hlt.le hle h0 hk _ (exists_complexInclusion_eq _) (fun X f hf => ((hI f hf).2.1.2 _).1 X) _ h4⟩
end iso
section sums
theorem directSum_equiv_perm {G : Type} [Monoid G] {ι : Type} {V : ι → Type} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (p : ι ≃ ι) :
    Nonempty ((Representation.directSum ρ).Equiv (Representation.directSum fun j => ρ (p j))) := by
  refine ⟨Representation.Equiv.mk (DirectSum.lequivCongrLeft ℂ p.symm) fun g => ?_⟩
  refine LinearMap.ext fun f => DFinsupp.ext fun j => ?_
  simp [DirectSum.lequivCongrLeft_apply]

theorem sort_anti {r : ℕ} (x : Fin r → ℝ) : ∃ p : Equiv.Perm (Fin r), Antitone (x ∘ p) :=
  ⟨Tuple.sort (fun i => -x i), fun a b h => by
    have := Tuple.monotone_sort (fun i => -x i) h
    simpa using this⟩

variable {F : Type} [Field F] [NumberField F] (rec : LocalCorrespondence.Rec)

theorem sum_perm {n r : ℕ} {m : Fin r → ℕ} {ψ : Fam F n} {σ : ∀ i, AutomorphicRepresentation.Rep F (m i)} (p : Equiv.Perm (Fin r))
    (h : ψ.Sum rec σ) : ψ.Sum rec (m := fun i => m (p i)) (fun i => σ (p i)) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  refine ⟨fun i => φ (p i), fun i => h1 (p i), fun v => ?_, fun τ => ?_⟩
  · obtain ⟨hn, j, hj, hc⟩ := h2 v
    refine ⟨hn.trans (Equiv.sum_comp p _).symm, fun i => j (p i), ?_, fun i => hc (p i)⟩
    rw [← hj]
    exact p.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)
  · obtain ⟨e⟩ := h3 τ
    obtain ⟨d⟩ := directSum_equiv_perm (fun i => (φ i).inf τ) p
    exact ⟨e.trans d⟩

theorem formal_auto (M : Match) (hI : Isobaric rec M) {n : ℕ} (ψ : Fam F n) (u : Set ℝ) (h : Formal rec ψ u) :
    Automorphic rec M ψ u := by
  obtain ⟨r, m, σ, x, ⟨hS, hE⟩, hu⟩ := h
  obtain ⟨p, hp⟩ := sort_anti x
  have hS' := sum_perm rec p hS
  have hn : n = ∑ i, m (p i) := by
    obtain ⟨φ, -, h2, -⟩ := hS'
    obtain ⟨v⟩ : Nonempty (Pl F) := inferInstance
    exact (h2 v).1
  subst hn
  obtain ⟨P, hP, hM⟩ := hI F r (fun i => m (p i)) (fun i => σ (p i)) (x ∘ p) ψ ⟨hS', fun i => hE (p i)⟩ hp
  exact ⟨r, fun i => m (p i), fun i => σ (p i), x ∘ p, rfl, P, ⟨hS', fun i => hE (p i)⟩, fun i => hu (p i), hp, hP, hM⟩

theorem clauses_mono (A B : Notion)
    (h : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (ψ : Fam F n) (u : Set ℝ), A ψ u → B ψ u)
    (hc : Clauses rec A) : Clauses rec B := by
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

theorem clauses_to_c (hM : Models) (A : Notion) (hc : Clauses rec A) : TotallyRealClauses rec A := by
  intro F _ _ _
  obtain ⟨t, s, ra, ar, ik⟩ := hc F (hM.2.2.2.1 F (Or.inl inferInstance))
  refine ⟨t, s, ra, fun N ρ c h0 hi hs => ar N ρ c h0 hi (hM.2.2.2.2 F N ρ c hs), fun K _ _ _ hK => ?_⟩
  have hK' := hM.2.2.2.1 K hK
  exact ⟨(hc K hK').2.2.1, ik K hK'⟩
end sums
end PlaceInclusionComparison
end AutomorphicRepComparison
end
end
section
noncomputable section
namespace AutomorphicRepComparison

theorem isoP : TransportAlongModuleIsomorphism := fun _ _ _ _ _ _ _ _ h hI =>
  ⟨fun v _ _ _ σ hL => PlaceInclusionComparison.loc_pass h hI v σ hL, fun w re co hS => PlaceInclusionComparison.std_pass h hI w re co hS⟩

theorem tUp : TUp := fun hM =>
  ⟨fun rec A hc => PlaceInclusionComparison.clauses_to_c rec hM A hc, fun rec M hI hc =>
    PlaceInclusionComparison.clauses_mono rec _ _ (fun _ _ _ _ ψ u h => PlaceInclusionComparison.formal_auto rec M hI ψ u h) hc⟩

end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open AutomorphicComparison (Rp GLv)
namespace LocalComponent
theorem contDiffOn_comp_symm {E F : Type} {iE : NormedAddCommGroup E} {jE : NormedSpace ℝ E} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → ℂ} {s : Set E} (h : ContDiffOn ℝ ∞ Φ s) {t : Set F} (l : E ≃L[ℝ] F) (hp : Set.MapsTo l.symm t s) :
    ContDiffOn ℝ ∞ (Φ ∘ l.symm) t := ContDiffOn.comp h l.symm.contDiff.contDiffOn hp
theorem smooth_of_smoothFinite_comp {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n)
    (c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n) (l : (Fin n → Fin n → InfiniteAdeleSpace K) ≃L[ℝ] ArchimedeanMatrixAlgebra₂ K n) (a1 : ∀ h, e (jArch h) = (c h, 1))
    (a3 : ∀ h, rI (c h) = l h.val) (a4 : ∀ x, IsUnit (Matrix.of x).det ↔ l x ∈ Set.range rI)
    {φ : Fa K n} (aut : SmFin (φ ∘ e)) : RankinSelbergTheory.Sm φ := by
  intro g
  obtain ⟨Φ, hΦ, hE⟩ := aut.smooth (e.symm g)
  have hm : ∀ x, φ (g * (x, 1)) = Φ (l.symm (rI x)) := by
    intro x
    have h1 : φ (e (e.symm g * jArch (c.symm x))) = Φ (c.symm x).val := hE (c.symm x)
    have h4 := a3 (c.symm x)
    rw [c.apply_symm_apply] at h4
    have h3 : l.symm (rI x) = (c.symm x).val := by
      rw [h4]; exact l.symm_apply_apply _
    rw [map_mul, e.apply_symm_apply, a1, c.apply_symm_apply] at h1
    rw [h1, h3]
  have hp : Set.MapsTo l.symm (Set.range rI) {x | IsUnit (Matrix.of x).det} := fun M hM =>
    (a4 _).2 (by rw [l.apply_symm_apply]; exact hM)
  have hc := contDiffOn_comp_symm hΦ l hp
  refine ContDiffOn.congr hc ?_
  rintro _ ⟨x, rfl⟩
  rw [RankinSelbergTheory.A1.localChart_matrixRealisation]
  exact hm x
theorem smooth_of_mem_representation (h0 : E0) {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (π : AutomorphicRepresentation.Rep K n) {V : Submodule ℂ (Fa K n)} (hV : π.V = pl e V) : ∀ φ ∈ V, RankinSelbergTheory.Sm φ := by
  intro φ hφ
  have aut : IsAut (φ ∘ e) := π.aut _ (by rw [hV]; exact Submodule.mem_map_of_mem hφ)
  obtain ⟨c, l, a1, a2, a3, a4, -⟩ := h0 K n e he
  exact smooth_of_smoothFinite_comp e c l a1 a3 a4 aut.toSmFin
end LocalComponent
theorem localUniquenessImplication_holds : LocalUniquenessImplication := by
  intro h0 h2 F _ _ n π v σ σ' l1 l2
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  have E := h2 h0 F n e he
  obtain ⟨W, hW⟩ := E.1 π.W
  obtain ⟨V, hV⟩ := E.1 π.V
  have E' := E.2 W V
  have irr : IsIrreducibleAdelicSubquotient W V := E'.2.1.1 (hW ▸ hV ▸ π.irr)
  have L := (E'.2.2 π hW hV).1
  have s := LocalComponent.smooth_of_mem_representation h0 e he π hV
  have i1 := LocalComponent.irred_of (H := GLv (Fin n) v) σ.π σ.irr
  have i2 := LocalComponent.irred_of (H := GLv (Fin n) v) σ'.π σ'.irr
  obtain ⟨f, f0, hf⟩ := LocalComponent.core (v := v) (σ := σ'.π) (σ' := σ.π) irr s ((L v _ σ'.π).1 l2) ((L v _ σ.π).1 l1) i2.2
  obtain ⟨u, hu⟩ := AutomorphicRepresentationsGL.Loc.iso_of_irreducible_of_ne_zero (a := ⟨σ.V, σ.π⟩) (b := ⟨σ'.V, σ'.π⟩) i1 i2 f f0 hf
  exact ⟨u, fun g a => by simpa using (hu g a).symm⟩
end AutomorphicRepComparison
end
end
section
namespace AutomorphicRepComparison
open AutomorphicRepresentation
theorem checks : Checks :=
  ⟨localUniquenessImplication_holds e0 e2, (multiplicityOneImplication_holds e0 e1 e2 u1 upR dnR ofR).1, (multiplicityOneImplication_holds e0 e1 e2 u1 upR dnR ofR).2, examplesImplication_holds e0 e1 e2 u1 upR dnR ofR⟩
theorem automorphicHypotheses_of_components (s : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (p : RamanujanSelberg.UnramifiedParameterSatakeMatch) (j : RamanujanSelberg.JacquetTemperedCasselmanBound) (d : WeilDeligneDictionary.WeilDeligneDictionary₂) (g : CompletionExtensionClauses) (i : ArchimedeanDictionary) : AutomorphicHypotheses :=
  ⟨s, p, j, d, g, i, e0, e1, e2, e3, u1, upR, dnR, ofR⟩
section
variable (k : AutomorphicHypotheses)
include k
theorem cuspidalModelLifting_holds : CuspidalModelLifting := tLc k
theorem formalSumModelLifting_holds : FormalSumModelLifting := tLs k (cuspidalModelLifting_holds k)
theorem clauses0 (g : MonodromyZeroOnModel) (d : AdmissibleModelClauses) : AllR fun rec => WellDefined rec ∧ Clauses rec (Formal rec) := fun a ε rec h =>
  ⟨(tAr k d models (cuspidalModelLifting_holds k)).2 a ε rec h, fun F _ _ hF =>
    have t := tTs g k d twJ models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) ramL ramanujan_temperedness_hypotheses_model a ε rec h F hF
    ⟨t.1, t.2.1, t.2.2, (tAr k d models (cuspidalModelLifting_holds k)).1 a ε rec h F hF, tTr k d twJ models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) a ε rec h F hF⟩⟩
theorem main0 (g : MonodromyZeroOnModel) (d : AdmissibleModelClauses) (l : LocalCorrespondence.LLC) : FunctorialityFormalSums := ⟨l, fun a ε rec h =>
  ⟨(clauses0 k g d a ε rec h).1, (clauses0 k g d a ε rec h).2, (tUp models).1 rec _ (clauses0 k g d a ε rec h).2⟩⟩
theorem mainM (g : MonodromyZeroOnModel) (d : AdmissibleModelClauses) (l : LocalCorrespondence.LLC) (A : A2I) (M : Match) (I : AllR fun rec => Isobaric rec M) : FunctorialityForMatch M :=
  ⟨l, langlands A, fun a ε rec h =>
    have c := (tUp models).2 rec M (I a ε rec h) (clauses0 k g d a ε rec h).2
    ⟨(clauses0 k g d a ε rec h).1, I a ε rec h, c, (tUp models).1 rec _ c⟩⟩
variable (g : MonodromyZeroOnModel) (d : AdmissibleModelClauses) (l : LocalCorrespondence.LLC) (A : A2I)
include g d l A
theorem main1 : FunctorialityAutomorphicConstituents := ⟨main0 k g d l, langlands A⟩
theorem main2 (q : LanglandsQuotientFinitePlaces) : FunctorialityFiniteComponents := mainM k g d l A _ fun a ε rec h => (tIso k models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) isoP A a ε rec h).1 q
theorem main3 (q : LanglandsQuotientConstantRealPart) : FunctorialityFiniteAndTempered := mainM k g d l A _ fun a ε rec h => (tIso k models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) isoP A a ε rec h).2.1 q
theorem main_of_langlandsQuotientAllPlaces (q : LanglandsQuotientAllPlaces) : Main := mainM k g d l A _ fun a ε rec h => (tIso k models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) isoP A a ε rec h).2.2.1 q
omit g d l in
theorem rigid2 (q : L2I) : RigidityForMatch fun rec _ _ _ _ => Rep.RecFin rec := fun a ε rec h =>
  (tIso k models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) isoP A a ε rec h).2.2.2.1 q
omit g d l in
theorem rigid4 (q : L2I) (q' : L4Any) : RigidityForMatch fun rec _ _ _ _ => Rep.Rec rec := fun a ε rec h =>
  (tIso k models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) isoP A a ε rec h).2.2.2.2 q q'
end
end AutomorphicRepComparison
end

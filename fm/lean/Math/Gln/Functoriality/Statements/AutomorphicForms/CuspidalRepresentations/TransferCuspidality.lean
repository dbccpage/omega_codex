import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.InductionBaseChange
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
open SymmetricPowerDeduction.Loc (sup tenP)
namespace TransferCuspidality₂
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem place (K : Type) [Field K] [NumberField K] : Nonempty (Pl K) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩⟩

theorem real_comp {k : Fld} {K : Type} [Field K] (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    simpa using RingHom.congr_fun h (σ x)
  · intro h
    ext y
    simpa using RingHom.congr_fun h (σ.symm y)

section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem iso_of (kit : AutomorphicHypotheses) (σ : k ≃+* K) {n : ℕ} {φ₁ φ₂ : Fam K n} {φ' : TotallyRealAndCMFunctoriality.Fam k}
    (h₁ : FamPar σ φ₁ φ') (h₂ : FamPar σ φ₂ φ') : AutomorphicRepresentation.Fam.Iso φ₁ φ₂ := by
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · exact ((((kit.df.ex k K σ v n).2 (φ₁.fin v)).2 _ (h₁.1 v)).2.2 _).1 (h₂.1 v)
  · exact (((kit.di.ex k K τ (τ.comp σ.toRingHom) n φ' (real_comp σ τ)).2 (φ₁.inf τ) (h₁.2 τ)).1 (φ₂.inf τ)).1 (h₂.2 τ)

theorem up (lc : CuspidalModelLifting) (cm : UnitarySumCuspidalIffFamily) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {ψ' : TotallyRealAndCMFunctoriality.Fam k} {N : ℕ} {b : Pl K → Multiset ℂ}
    (hS : IsSumOfCuspidalParameters ψ' N {0}) (hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' b) (hc : TransferCuspidality.IsCuspidalFamily b) {ψ : Fam K N} (hψ : FamPar σ ψ ψ') : ψ.Cuspidal rec := by
  obtain ⟨π, hN, hu, rfl⟩ := ((cm a ε rec hL k K σ).2 ψ' N b hS hb).2 hc
  obtain ⟨P, l⟩ := (lc a ε rec hL k K σ N).2 hN π
  exact ⟨P, l.cusp, l.uni.2 hu, (l.rc ψ).2 hψ⟩

theorem down (kit : AutomorphicHypotheses) (lc : CuspidalModelLifting) (cm : UnitarySumCuspidalIffFamily) (fl : FamLink) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {ψ' : TotallyRealAndCMFunctoriality.Fam k} {N : ℕ}
    {b : Pl K → Multiset ℂ} (hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' b) {ψ ψ₁ : Fam K N} (hψ : FamPar σ ψ ψ') (hc : ψ₁.Cuspidal rec)
    (hi : AutomorphicRepresentation.Fam.Iso ψ₁ ψ) : TransferCuspidality.IsCuspidalFamily b := by
  obtain ⟨P, pc, pu, pr⟩ := hc
  obtain ⟨π, l⟩ := (lc a ε rec hL k K σ N).1 P pc
  have h1 := (l.rc ψ₁).1 pr
  have e : ∀ v, (famC π).fin (plE σ v) = ψ'.fin (plE σ v) := fun v => by
    have h2 := ((((kit.df.ex k K σ v N).2 (ψ₁.fin v)).2 _ (h1.1 v)).2.2 _).2 (hi.1 v)
    exact (((kit.df.ex k K σ v N).2 (ψ.fin v)).2 _ h2).2.1 _ (hψ.1 v)
  have hs : IsSatakeFrobeniusEigenvalueFamily σ (famC π) b := by
    filter_upwards [hb] with v hv
    rwa [e v]
  exact (fl K b).2 ⟨N, P, pc, pu, ((cm a ε rec hL k K σ).1 N P π b l (l.uni.1 pu)).2 hs⟩

theorem sat_of (cm : UnitarySumCuspidalIffFamily) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {n : ℕ} {ρ : Rep K n} {π : Cusp k (Fin n)}
    (l : IsRepresentationOfModelCuspForm rec σ ρ π) {b : Pl K → Multiset ℂ} (h : ρ.IsUnitaryCuspidalWithSatake b) : IsSatakeFrobeniusEigenvalueFamily σ (famC π) b :=
  ((cm a ε rec hL k K σ).1 n ρ π b l (l.uni.1 h.2.1)).1 h.2.2

theorem exp_zero {n : ℕ} {σ : k ≃+* K} {ρ : Rep K n} {π : Cusp k (Fin n)} (l : IsRepresentationOfModelCuspForm rec σ ρ π) (h : ρ.Unitary) : HasDeterminantExponent π 0 :=
  (l.expo 0).1 fun z => by
    obtain ⟨c, hc, e⟩ := h z
    exact ⟨c, by simp [hc], e⟩

theorem clSym (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (cs : SatakeTensorSymmetricPower) (cm : UnitarySumCuspidalIffFamily) (fl : FamLink) (ru : RelUnique)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (hk : SolubleTowers.Adm k) (π : Rep K 2) (α β : Pl K → ℂ) (j : ℕ) (h : π.IsUnitaryCuspidalWithSatake (TransferCuspidality.two α β)) :
    SymCusp rec π j ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β j) := by
  obtain ⟨π₁, L⟩ := (lc a ε rec hL k K σ 2).1 π h.1
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨ψ₀, N, hs, hy⟩ := (tw kit.sch kit.df.dim k).1 (kd.c4 k hk) π₁ 0 j (exp_zero L h.2.1)
  have hs' : IsSumOfCuspidalParameters ψ₀ N {0} := by simpa using hs
  have S := ls a ε rec hL k K σ
  obtain ⟨v⟩ := place k
  have hN : N = j + 1 := by
    rw [← S.2.1 ψ₀ N _ hs' v]
    exact (kit.df.dim.2.1 _ j _ _ (hy.1 v)).1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, -⟩ := S.1 ψ₀ _ _ hs'
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.sym α β j) := (cs kit.sch k K σ).2 j _ _ α β hy (sat_of cm hL σ L h)
  have R : φ.Sym j ψ := ⟨fun v => (kit.df.lc k K σ v).2.2.1 j _ _ _ _ (hφ.1 v) (hψ.1 v) (hy.1 _),
    fun τ => (kit.di.lc k K σ τ).2.2 j _ _ _ _ (hφ.2 τ) (hψ.2 τ) hy⟩
  constructor
  · rintro ⟨φ₁, ψ₁, hr, hsym, hc⟩
    exact down kit lc cm fl hL σ hb hψ hc ((ru K).2.1 j _ _ _ _ (iso_of kit σ ((L.rc φ₁).1 hr) hφ) hsym R)
  · exact fun hc => ⟨φ, ψ, (L.rc φ).2 hφ, R, up lc cm hL σ hs' hb hc hψ⟩

theorem tensorTransferCuspidal_iff (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (tw : TwJ) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (ri : RamanujanTemperednessOnModel) (cs : SatakeTensorSymmetricPower) (cm : UnitarySumCuspidalIffFamily) (fl : FamLink)
    (ru : RelUnique) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (hk : SolubleTowers.Adm k) (n n' : ℕ) (π : Rep K n) (π' : Rep K n')
    (b b' : Pl K → Multiset ℂ) (h : π.IsUnitaryCuspidalWithSatake b) (h' : π'.IsUnitaryCuspidalWithSatake b') (c : n' ≤ 6 ∨ π'.RepTemperedAlmostEverywhere) :
    TensorTransferCuspidal rec π π' ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake b b') := by
  obtain ⟨π₁, L⟩ := (lc a ε rec hL k K σ n).1 π h.1
  obtain ⟨π₂, L'⟩ := (lc a ε rec hL k K σ n').1 π' h'.1
  have U := L.uni.1 h.2.1
  have U' := L'.uni.1 h'.2.1
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨φ', hφ'⟩ := L'.ex
  have T' : IsTemperedFamily (famC π₂) :=
    ri kit kd lc a ε rec hL k K σ hk n' π' π₂ φ' L' U' hφ' (c.elim (fun c => Or.inr (Or.inl c)) Or.inl)
  obtain ⟨ψ₀, -, -, -, hten⟩ := (tw kit.sch kit.df.dim k).2.1 (kd.c2 k hk) n n' π₁ π₂ 0 0 h.1.1 h'.1.1
    (exp_zero L h.2.1) (exp_zero L' h'.2.1)
  obtain ⟨h00, hi⟩ := hten (Or.inr (Eventually.of_forall T'.1))
  have h0 : IsSumOfCuspidalParameters ψ₀ (n * n') {0} := by simpa using h00
  obtain ⟨⟨ψ, hψ⟩, -⟩ := (ls a ε rec hL k K σ).1 ψ₀ _ _ h0
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.tensorSatake b b') := (cs kit.sch k K σ).1 _ _ ψ₀ b b' hi.1 (sat_of cm hL σ L h) (sat_of cm hL σ L' h')
  have R : φ.IsTensorFamily φ' ψ := ⟨fun v => ((kit.df.lc k K σ v).2.1 _ _ _ _ _ _ _ _ _ (hφ.1 v) (hφ'.1 v) (hψ.1 v)).1.1 (hi.1 _),
    fun τ => (kit.di.lc k K σ τ).2.1 _ _ _ _ _ _ _ _ _ (hφ.2 τ) (hφ'.2 τ) (hψ.2 τ) hi⟩
  constructor
  · rintro ⟨φ₁, φ₂, ψ₁, hr, hr', ht, hc⟩
    exact down kit lc cm fl hL σ hb hψ hc
      ((ru K).1 n n' _ _ _ _ _ _ (iso_of kit σ ((L.rc φ₁).1 hr) hφ) (iso_of kit σ ((L'.rc φ₂).1 hr') hφ') ht R)
  · exact fun hc => ⟨φ, φ', ψ, (L.rc φ).2 hφ, (L'.rc φ').2 hφ', R, up lc cm hL σ h0 hb hc hψ⟩
end

section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

theorem baseChange_automorphic_and_cuspidal_iff (kit : AutomorphicHypotheses) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (cs : SatakeInductionBaseChange) (cm : UnitarySumCuspidalIffFamily) (fl : FamLink) (ru : RelUnique)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (j6 : J6 h)
    (n : ℕ) (π : Rep F n) (b : Pl F → Multiset ℂ) (hu : π.IsUnitaryCuspidalWithSatake b) :
    TransferCuspidality.Aut (TransferCuspidality.bc K b) ∧ (BaseChangeTransferCuspidal rec K π ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.bc K b)) := by
  obtain ⟨π₁, L⟩ := (lc a ε rec hL f F s n).1 π hu.1
  obtain ⟨ψ', N, hS, hI, hII⟩ := j6 n π₁ 0 hu.1.1 (exp_zero L hu.2.1)
  have hN : N = n := by
    obtain ⟨u, u', o⟩ := Tr.exOver h
    have e := (ls a ε rec hL k K σ).2.1 ψ' N {0} hS u'
    rw [hI u u' o] at e
    rw [← e, (kit.df.dim.2.2 f k F K h s σ hs).2 u u' _ o]
    exact (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV f u) n π₁).1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, -⟩ := (ls a ε rec hL k K σ).1 ψ' _ {0} hS
  obtain ⟨φ, hφ⟩ := L.ex
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' (TransferCuspidality.bc K b) := (cs f k F K h s σ hs).2 _ _ b hI (sat_of cm hL s L hu)
  have R : φ.Res ψ := ⟨fun v w e he => kit.df.res f k F K h s σ hs (famC π₁).fin ψ'.fin hI v w e N (φ.fin v) (ψ.fin w) he (hφ.1 v) (hψ.1 w),
    kit.di.res f k F K h s σ hs N φ ψ _ ψ' hφ hψ hII⟩
  refine ⟨((cm a ε rec hL k K σ).2 ψ' _ _ hS hb).1, ?_, fun hc => ⟨φ, ψ, (L.rc φ).2 hφ, R, up lc cm hL σ hS hb hc hψ⟩⟩
  rintro ⟨φ₁, ψ₁, hr, hy, hc⟩
  exact down kit lc cm fl hL σ hb hψ hc (((ru F).2.2 K).1 _ _ _ _ _ (iso_of kit s ((L.rc φ₁).1 hr) hφ) hy R)

theorem automorphicInduction_automorphic_and_cuspidal_iff (kit : AutomorphicHypotheses) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) (cs : SatakeInductionBaseChange) (cm : UnitarySumCuspidalIffFamily) (fl : FamLink) (ru : RelUnique)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (j1 : J1 h)
    (n : ℕ) (π : Rep K n) (b : Pl K → Multiset ℂ) (hu : π.IsUnitaryCuspidalWithSatake b) :
    TransferCuspidality.Aut (TransferCuspidality.automorphicInductionSatake F b) ∧ (InductionTransferCuspidal F rec π ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.automorphicInductionSatake F b)) := by
  obtain ⟨π₁, L⟩ := (lc a ε rec hL k K σ n).1 π hu.1
  obtain ⟨ψ', N, hS, hI, hII⟩ := j1 n π₁ 0 hu.1.1 (exp_zero L hu.2.1)
  have hN : N = n * Module.finrank F K := by
    obtain ⟨u, u', -⟩ := Tr.exOver h
    have e := (ls a ε rec hL f F s).2.1 ψ' N {0} hS u
    rw [hI u] at e
    rw [← e]
    exact (kit.df.dim.2.2 f k F K h s σ hs).1 _ n u fun u' => (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV k u') n π₁).1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, -⟩ := (ls a ε rec hL f F s).1 ψ' _ {0} hS
  obtain ⟨φ, hφ⟩ := L.ex
  have hb : IsSatakeFrobeniusEigenvalueFamily s ψ' (TransferCuspidality.automorphicInductionSatake F b) := (cs f k F K h s σ hs).1 _ _ b hI (sat_of cm hL σ L hu)
  have R : φ.Ind ψ := ⟨fun v _ e he => kit.df.ind f k F K h s σ hs (famC π₁).fin v e n _ (fun w => φ.fin w.1) (ψ.fin v)
      (fun w => ⟨he w, hφ.1 w.1⟩) (by have := hψ.1 v; rwa [hI] at this),
    kit.di.ind f k F K h s σ hs n _ φ ψ _ ψ' hφ hψ hII⟩
  refine ⟨((cm a ε rec hL f F s).2 ψ' _ _ hS hb).1, ?_, fun hc => ⟨φ, ψ, (L.rc φ).2 hφ, R, up lc cm hL s hS hb hc hψ⟩⟩
  rintro ⟨φ₁, ψ₁, hr, hy, hc⟩
  exact down kit lc cm fl hL s hb hψ hc (((ru F).2.2 K).2 _ _ _ _ _ _ (iso_of kit σ ((L.rc φ₁).1 hr) hφ) hy R)
end
end TransferCuspidality₂

theorem tCi : TCi := by
  intro kit kd tw md lc ls ri c16 c24 cm fl ru a ε rec hL F _ _ hF
  obtain ⟨k, _, ⟨σ⟩⟩ := md.1 F
  have hk : SolubleTowers.Adm k := md.2.2.1 k F σ hF
  refine ⟨fun π α β j h => TransferCuspidality₂.clSym kit kd tw lc ls c24 cm fl ru hL σ hk π α β j h,
    fun n n' π π' b b' h h' c => TransferCuspidality₂.tensorTransferCuspidal_iff kit kd tw lc ls ri c24 cm fl ru hL σ hk n n' π π' b b' h h' c, ?_⟩
  intro K _ _ _ hK
  obtain ⟨f, k₂, _, _, h, s, σ₂, hs⟩ := md.2.1 F K
  have hf : SolubleTowers.Adm f := md.2.2.1 f F s hF
  have hk₂ : SolubleTowers.Adm k₂ := md.2.2.1 k₂ K σ₂ hK
  have J := (tw kit.sch kit.df.dim f).2.2 k₂ h
  exact ⟨fun n π b hu => TransferCuspidality₂.baseChange_automorphic_and_cuspidal_iff kit lc ls c16 cm fl ru hL h s σ₂ hs (J.2 (kd.c6 f k₂ h hf hk₂)) n π b hu,
    fun n π b hu => TransferCuspidality₂.automorphicInduction_automorphic_and_cuspidal_iff kit lc ls c16 cm fl ru hL h s σ₂ hs (J.1 (kd.c1 f k₂ h hf hk₂)) n π b hu⟩
end AutomorphicRepComparison

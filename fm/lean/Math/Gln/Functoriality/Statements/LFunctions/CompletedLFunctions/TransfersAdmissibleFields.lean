import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicRepresentations.Temperedness
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TransfersAdmissibleFields
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm AutomorphicHypotheses AdmissibleModelClauses IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

def emptyFamily₂ (k : Fld) [NumberField k] : TotallyRealAndCMFunctoriality.Fam k := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem isTemperedAtEmbedding_zeroF {k : Fld} [NumberField k] (t : k →+* ℂ) : IsTemperedAtEmbedding (emptyFamily₂ k) t := by
  intro p hp
  have e : atEm (emptyFamily₂ k) t = 0 := by
    unfold atEm
    split_ifs <;> simp [emptyFamily₂, AdmissibleField.In.cjC, restrictRealParameterToComplex]
  simp [e] at hp

theorem isTemperedAtEmbedding_of_isTemperedFamily (f2 : InducedParameterCompatibility) {k : Fld} [NumberField k] {χ : TotallyRealAndCMFunctoriality.Fam k} (h : IsTemperedFamily χ) : ∀ t, IsTemperedAtEmbedding χ t :=
  (f2.2 k (emptyFamily₂ k) (emptyFamily₂ k) isTemperedAtEmbedding_zeroF).2.2 χ h

section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem isTemperedFamily_cusp_of_tempered (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (hk : SolubleTowers.Adm k) {n : ℕ} {π : Rep K n}
    {π₁ : Cusp k (Fin n)} (L : IsRepresentationOfModelCuspForm rec σ π π₁) (U : π₁.Unitary) {φ : Fam K n} (hφ : FamPar σ φ (famC π₁)) (c : SmallRankOrTempered π) :
    IsTemperedFamily (famC π₁) :=
  AutomorphicRepComparison.ramanujan_temperedness_hypotheses_model kit kd (AutomorphicRepComparison.cuspidalModelLifting_holds kit) a ε rec hL k K σ hk n π π₁ φ L U hφ
    ((show n ≤ 6 ∨ π.RepTemperedAlmostEverywhere from c).elim (fun c => Or.inr (Or.inl c)) Or.inl)

theorem no_chr (xk : TransferCuspidality.CuspidalityInputs) (sc : TransferCuspidality.SymCrit) (sh : TransferCuspidality.SymChr) (fl : AutomorphicRepresentation.FamLink) (hF : SolubleTowers.Admissible K) {π : Rep K 2}
    {α β : RamanujanSelberg.Pl K → ℂ} {j : ℕ} (h : π.IsUnitaryCuspidalWithSatake (TransferCuspidality.two α β)) (hj : 0 < j) (d2 : TransferCuspidality.IsDihedral₂ α β → j < 2) (d4 : TransferCuspidality.IsTetrahedral α β → j < 4)
    (d6 : TransferCuspidality.IsOctahedral α β → j < 6) (d12 : TransferCuspidality.IsQuasiIcosahedral α β → j < 12) : ¬ TransferCuspidality.HasChr α β j := by
  intro hc
  obtain ⟨f, hf⟩ := (fl K _).2 ⟨2, π, h⟩
  have Ch := sh K hF f α β hf
  have Cr := sc K hF f α β hf
  have mem : j ∈ {j | 0 < j ∧ TransferCuspidality.HasChr α β j} := ⟨hj, hc⟩
  by_cases e2 : TransferCuspidality.IsDihedral₂ α β
  · have := (Ch.1 e2).2 mem
    have := d2 e2
    omega
  by_cases e4 : TransferCuspidality.IsTetrahedral α β
  · have := (Ch.2.1 e4).2 mem
    have := d4 e4
    omega
  by_cases e6 : TransferCuspidality.IsOctahedral α β
  · have := (Ch.2.2.1 e6).2 mem
    have := d6 e6
    omega
  by_cases e12 : TransferCuspidality.IsQuasiIcosahedral α β
  · have := (Ch.2.2.2 e12).2 mem
    have := d12 e12
    omega
  have cu : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β j) :=
    ((Cr.1 j).2.1).2 ⟨fun x => absurd x e2, fun x => absurd x e4, fun x => absurd x e6, fun x => absurd x e12⟩
  obtain ⟨c, ho⟩ := hc
  have iso := (xk.pr K).iso_of_cuspidalConstituent _ _ ho cu
  have r1 : TransferCuspidality.Rank (fun v => ({c v} : Multiset ℂ)) 1 := Eventually.of_forall fun v => by simp
  have r2 : TransferCuspidality.Rank (fun v => ({c v} : Multiset ℂ)) (j + 1) := by
    filter_upwards [iso, (xk.l3 K).rank α β j] with v e r
    rw [e]
    exact r
  have := (xk.dec K).rankU _ _ _ r1 r2
  omega

theorem symmetricPowerL_of_admissible (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (sc : TransferCuspidality.SymCrit) (sh : TransferCuspidality.SymChr) (ddc : DDc) (f2 : InducedParameterCompatibility) (tw : TwistedSumProperties)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (hk : SolubleTowers.Adm k) (hF : SolubleTowers.Admissible K) : SymmetricPowerLFunctions K ε rec := by
  intro π α β j φ ψ h hr hy
  have cm := AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ 2).1 π h.1
  have U := L.uni.1 h.2.1
  have hφ := (L.rc φ).1 hr
  obtain ⟨ψ₀, N, hs, hyy⟩ := (AutomorphicRepComparison.twJ kit.sch kit.df.dim k).1 (kd.c4 k hk) π₁ 0 j (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L h.2.1)
  have hs' : IsSumOfCuspidalParameters ψ₀ N {0} := by simpa using hs
  have S := AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k K σ
  obtain ⟨v⟩ := AutomorphicRepComparison.TransferCuspidality₂.place k
  have hN : N = j + 1 := by
    rw [← S.2.1 ψ₀ N _ hs' v]
    exact (kit.df.dim.2.1 _ j _ _ (hyy.1 v)).1
  subst hN
  obtain ⟨⟨ψ₁, hψ₁⟩, -⟩ := S.1 ψ₀ _ _ hs'
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.sym α β j) := (AutomorphicRepComparison.satakeTensorSymmetricPower_holds kit.sch k K σ).2 j _ _ α β hyy (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL σ L h)
  have R : φ.Sym j ψ₁ := ⟨fun v => (kit.df.lc k K σ v).2.2.1 j _ _ _ _ (hφ.1 v) (hψ₁.1 v) (hyy.1 _),
    fun τ => (kit.di.lc k K σ τ).2.2 j _ _ _ _ (hφ.2 τ) (hψ₁.2 τ) hyy⟩
  have hi : AutomorphicRepresentation.Fam.Iso ψ₁ ψ := (AutomorphicRepComparison.relUnique K).2.1 j _ _ _ _ (AutomorphicRepComparison.TransferCuspidality₂.iso_of kit σ hφ hφ) R hy
  have hψ := ((ddc k K σ _ ψ₁ ψ₀ hψ₁).2.1 ψ).1 hi
  have T := isTemperedAtEmbedding_of_isTemperedFamily f2 (isTemperedFamily_cusp_of_tempered kit kd hL σ hk L U hφ (Or.inl (by norm_num)))
  have W : Twists ε rec ψ (TransferCuspidality.sym α β j) True :=
    tw a ε rec hL k K σ hk _ ψ ψ₀ _ True (Nat.succ_pos _) hψ hs' hb fun _ => (f2.2 k _ ψ₀ T).1 j hyy
  refine ⟨W, fun hj d2 d4 d6 d12 => ?_⟩
  obtain ⟨⟨T', hT, hm⟩, -⟩ := W
  have : T' = 0 := Multiset.eq_zero_of_forall_notMem fun t ht => by
    refine no_chr xk sc sh cm.2.1 hF h hj d2 d4 d6 d12 ⟨fun v => ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) / 1, ?_⟩
    have e := (hm t).1 ht
    have c : (contra (F := K) t fun _ => ({1} : Multiset ℂ)) = fun v => {((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) / 1} := by
      funext v
      simp [contra]
    rwa [c] at e
  rw [this] at hT
  exact hT

theorem tripleL (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (ddc : DDc) (f2 : InducedParameterCompatibility) (tw : TwistedSumProperties)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (hk : SolubleTowers.Adm k) : TripleProductLFunctions K ε rec := by
  intro n n' π π' A A' φ φ' ψ h h' hr hr' c ht
  have cm := AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n).1 π h.1
  obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n').1 π' h'.1
  have U := L.uni.1 h.2.1
  have U' := L'.uni.1 h'.2.1
  have hφ := (L.rc φ).1 hr
  have hφ' := (L'.rc φ').1 hr'
  have T₁ := isTemperedFamily_cusp_of_tempered kit kd hL σ hk L U hφ
  have T₂ := isTemperedFamily_cusp_of_tempered kit kd hL σ hk L' U' hφ'
  obtain ⟨ψ₀, -, -, -, hten⟩ := (AutomorphicRepComparison.twJ kit.sch kit.df.dim k).2.1 (kd.c2 k hk) n n' π₁ π₂ 0 0 h.1.1 h'.1.1
    (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L h.2.1) (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L' h'.2.1)
  obtain ⟨h00, hi⟩ := hten (c.elim (fun c => Or.inl (Eventually.of_forall (T₁ c).1))
    fun c => Or.inr (Eventually.of_forall (T₂ c).1))
  have h0 : IsSumOfCuspidalParameters ψ₀ (n * n') {0} := by simpa using h00
  have e : ψ₀ = tenF (famC π₁) (famC π₂) := by
    obtain ⟨e1, e2, e3⟩ := hi
    calc ψ₀ = ⟨ψ₀.fin, ψ₀.re, ψ₀.co⟩ := rfl
      _ = tenF (famC π₁) (famC π₂) := by
        rw [funext e1, funext e2, funext e3]
        rfl
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.tensorSatake A A') :=
    (AutomorphicRepComparison.satakeTensorSymmetricPower_holds kit.sch k K σ).1 _ _ ψ₀ A A' hi.1 (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL σ L h) (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL σ L' h')
  have hχ := (ddc k K σ n φ _ hφ).2.2.2 n' φ' _ ψ hφ' ht
  rw [← e] at hχ
  refine tw a ε rec hL k K σ hk _ ψ ψ₀ _ _ (Nat.mul_pos h.1.1 h'.1.1) hχ h0 hb fun p => ?_
  rw [e]
  exact (f2.2 k _ (famC π₂) (isTemperedAtEmbedding_of_isTemperedFamily f2 (T₁ p.1))).2.1 (isTemperedAtEmbedding_of_isTemperedFamily f2 (T₂ p.2))
end

section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

theorem bcL (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (ddc : DDc) (f2 : InducedParameterCompatibility) (tw : TwistedSumProperties) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k)
    (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) (hf : SolubleTowers.Adm f) (hk : SolubleTowers.Adm k) :
    BaseChangeLFunctions F ε rec K := by
  intro n π A φ ψ hu hr hy
  have cm := AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂
  have ls := AutomorphicRepComparison.formalSumModelLifting_holds kit
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL f F s n).1 π hu.1
  have U := L.uni.1 hu.2.1
  have hφ := (L.rc φ).1 hr
  obtain ⟨ψ', N, hS, hI, hII⟩ := ((AutomorphicRepComparison.twJ kit.sch kit.df.dim f).2.2 k h).2 (kd.c6 f k h hf hk) n π₁ 0 hu.1.1
    (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L hu.2.1)
  have hN : N = n := by
    obtain ⟨u, u', o⟩ := AutomorphicRepComparison.Tr.exOver h
    have e := (ls a ε rec hL k K σ).2.1 ψ' N {0} hS u'
    rw [hI u u' o] at e
    rw [← e, (kit.df.dim.2.2 f k F K h s σ hs).2 u u' _ o]
    exact (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV f u) n π₁).1
  subst hN
  obtain ⟨⟨ψ₁, hψ₁⟩, -⟩ := (ls a ε rec hL k K σ).1 ψ' _ {0} hS
  have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' (TransferCuspidality.bc K A) := (AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ hs).2 _ _ A hI (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL s L hu)
  have R : φ.Res ψ₁ := ⟨fun v w e he => kit.df.res f k F K h s σ hs (famC π₁).fin ψ'.fin hI v w e N (φ.fin v) (ψ₁.fin w) he (hφ.1 v) (hψ₁.1 w),
    kit.di.res f k F K h s σ hs N φ ψ₁ _ ψ' hφ hψ₁ hII⟩
  have hi : AutomorphicRepresentation.Fam.Iso ψ₁ ψ := ((AutomorphicRepComparison.relUnique F).2.2 K).1 _ _ _ _ _ (AutomorphicRepComparison.TransferCuspidality₂.iso_of kit s hφ hφ) R hy
  have hψ := ((ddc k K σ _ ψ₁ ψ' hψ₁).2.1 ψ).1 hi
  exact tw a ε rec hL k K σ hk _ ψ ψ' _ _ hu.1.1 hψ hS hb fun c =>
    (f2.1 f k h).2 _ _ hII (isTemperedAtEmbedding_of_isTemperedFamily f2 (isTemperedFamily_cusp_of_tempered kit kd hL s hf L U hφ c))

theorem inductionL_of_admissible (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (ddc : DDc) (f2 : InducedParameterCompatibility) (tw : TwistedSumProperties) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k)
    (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) (hf : SolubleTowers.Adm f) (hk : SolubleTowers.Adm k) :
    InductionLFunctions F ε rec K := by
  intro n π B φ ψ hu hr hy
  have cm := AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂
  have ls := AutomorphicRepComparison.formalSumModelLifting_holds kit
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n).1 π hu.1
  have U := L.uni.1 hu.2.1
  have hφ := (L.rc φ).1 hr
  obtain ⟨ψ', N, hS, hI, hII⟩ := ((AutomorphicRepComparison.twJ kit.sch kit.df.dim f).2.2 k h).1 (kd.c1 f k h hf hk) n π₁ 0 hu.1.1
    (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L hu.2.1)
  have hN : N = n * Module.finrank F K := by
    obtain ⟨u, u', -⟩ := AutomorphicRepComparison.Tr.exOver h
    have e := (ls a ε rec hL f F s).2.1 ψ' N {0} hS u
    rw [hI u] at e
    rw [← e]
    exact (kit.df.dim.2.2 f k F K h s σ hs).1 _ n u fun u' => (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV k u') n π₁).1
  subst hN
  obtain ⟨⟨ψ₁, hψ₁⟩, -⟩ := (ls a ε rec hL f F s).1 ψ' _ {0} hS
  have hb : IsSatakeFrobeniusEigenvalueFamily s ψ' (TransferCuspidality.automorphicInductionSatake F B) := (AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ hs).1 _ _ B hI (AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL σ L hu)
  have R : φ.Ind ψ₁ := ⟨fun v _ e he => kit.df.ind f k F K h s σ hs (famC π₁).fin v e n _ (fun w => φ.fin w.1) (ψ₁.fin v)
      (fun w => ⟨he w, hφ.1 w.1⟩) (by have := hψ₁.1 v; rwa [hI] at this),
    kit.di.ind f k F K h s σ hs n _ φ ψ₁ _ ψ' hφ hψ₁ hII⟩
  have hi : AutomorphicRepresentation.Fam.Iso ψ₁ ψ := ((AutomorphicRepComparison.relUnique F).2.2 K).2 _ _ _ _ _ _ (AutomorphicRepComparison.TransferCuspidality₂.iso_of kit σ hφ hφ) R hy
  have hψ := ((ddc f F s _ ψ₁ ψ' hψ₁).2.1 ψ).1 hi
  have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
  exact tw a ε rec hL f F s hf _ ψ ψ' _ _ (Nat.mul_pos hu.1.1 Module.finrank_pos) hψ hS hb fun c =>
    ((f2.1 f k h).1 _ _ hII).2.2.2 (isTemperedAtEmbedding_of_isTemperedFamily f2 (isTemperedFamily_cusp_of_tempered kit kd hL σ hk L U hφ c))
end
end CompletedLFunctionTheory.TransfersAdmissibleFields
namespace CompletedLFunctionTheory
theorem h2a : H2a := fun kit kd xk sc sh ddc f2 tw a ε rec hL F _ _ hF => by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have hk : SolubleTowers.Adm k := AutomorphicRepComparison.models.2.2.1 k F σ hF
  refine ⟨TransfersAdmissibleFields.symmetricPowerL_of_admissible kit kd xk sc sh ddc f2 tw hL σ hk hF, TransfersAdmissibleFields.tripleL kit kd xk ddc f2 tw hL σ hk, fun K _ _ _ hK => ?_⟩
  obtain ⟨f, k₂, _, _, h, s, σ₂, hs⟩ := AutomorphicRepComparison.models.2.1 F K
  have hf : SolubleTowers.Adm f := AutomorphicRepComparison.models.2.2.1 f F s hF
  have hk₂ : SolubleTowers.Adm k₂ := AutomorphicRepComparison.models.2.2.1 k₂ K σ₂ hK
  exact ⟨TransfersAdmissibleFields.bcL kit kd xk ddc f2 tw hL h s σ₂ hs hf hk₂, TransfersAdmissibleFields.inductionL_of_admissible kit kd xk ddc f2 tw hL h s σ₂ hs hf hk₂⟩
end CompletedLFunctionTheory
end

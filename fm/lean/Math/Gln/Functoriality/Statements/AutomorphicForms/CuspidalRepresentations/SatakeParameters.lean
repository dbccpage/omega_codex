import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySumFamilies
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeTensorSymmetric
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TransferUniqueness
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Twisting
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.SatakeFrobeniusEigenvalues
open AutomorphicRepComparison AutomorphicRepresentation
open CharactersWithLocalConditions (Fld)
open WeilDeligneDictionary (FinPar ptOf)

theorem transp {x y : WeilDeligneTheory.Pt} (h : x = y) (p : WeilDeligneTheory.Par x) (q : WeilDeligneTheory.Par y) (e : h ▸ p = q) :
    SymmetricPowerDeduction.Loc.sat p = SymmetricPowerDeduction.Loc.sat q ∧ (SymmetricPowerDeduction.Loc.Unr p ↔ SymmetricPowerDeduction.Loc.Unr q) := by
  subst h; subst e; exact ⟨rfl, Iff.rfl⟩

theorem eigPt {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n : ℕ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (φ : WeilDeligneTheory.Par (ptOf σ v)) (hf : FinPar σ v V φ) (hu : SymmetricPowerDeduction.Loc.Unr φ) :
    V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = SymmetricPowerDeduction.Loc.sat φ := by
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  have e := hf M h E
  have t := transp h _ _ e
  have P := WeilDeligneDictionary.Fin1.pUnr (LocalCorrespondence.lf v) M n V
  have hU : V.Unr := P.1.2 (t.2.2 hu)
  exact ⟨hU, fun Φ hΦ => (P.2 hU Φ hΦ).trans t.1⟩

theorem eig {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) {ψ' : TotallyRealAndCMFunctoriality.Fam k}
    {b : RamanujanSelberg.Pl F → Multiset ℂ} (hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' b) {n : ℕ} {ψ : AutomorphicRepresentation.Fam F n} (hψ : FamPar σ ψ ψ') : Eig ψ b := by
  filter_upwards [hb] with v hv
  have := eigPt σ v (ψ.fin v) _ (hψ.1 v) hv.1
  exact ⟨this.1, fun Φ hΦ => (this.2 Φ hΦ).trans hv.2⟩
end TransferCuspidality.R.SatakeFrobeniusEigenvalues
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.SymTensorParameters
open AutomorphicRepComparison
open CharactersWithLocalConditions (Fld)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem unitarySum_of_formal_zero {F : Type} [Field F] [NumberField F] {n : ℕ} {ψ : AutomorphicRepresentation.Fam F n} {x : ℝ} (h : AutomorphicRepresentation.Formal rec ψ {x})
    (hx : x = 0) : USum rec ψ := by
  obtain ⟨r, m, σ, y, hI, hy⟩ := h
  have e : y = fun _ => 0 := funext fun i => by simpa [hx] using hy i
  subst e
  exact ⟨r, m, σ, hI⟩

theorem pureAE_zero_of_temperedAE {F : Type} [Field F] [NumberField F] {n : ℕ} {π : AutomorphicRepresentation.Rep F n} (h : π.RepTemperedAlmostEverywhere) : π.IsTwistTemperedAlmostEverywhere 0 :=
  h.mono fun v ⟨b, hb, hz⟩ => ⟨b, hb, fun z hz' => by rw [hz z hz']; simp⟩

theorem symP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : AutomorphicRepComparison.AdmissibleModelClauses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SolubleTowers.Admissible F) (π : AutomorphicRepresentation.Rep F 2) (α β : RamanujanSelberg.Pl F → ℂ) (j : ℕ)
    (hπ : IsUnitaryCuspidal π) (hp : Par π (TransferCuspidality.two α β)) :
    (∃ ψ, SymOf rec j π ψ ∧ USum rec ψ) ∧ ∀ ψ, SymOf rec j π ψ → Eig ψ (TransferCuspidality.sym α β j) := by
  have cl := (clauses0 kit WeilDeligneDictionary.gN0 kd a ε rec hL).2 F hF
  have e0 : π.HasCentralExponent₃ 0 := ((rd0 F).expo 2 π).2 hπ.2
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, ψ, h1, h2, h3⟩ := cl.2.1 π 0 j hπ.1 e0
    exact ⟨ψ, ⟨φ, h1, h2⟩, unitarySum_of_formal_zero h3 (by simp)⟩
  · rintro ψ ⟨φ₁, hr, hsym⟩
    have lc := cuspidalModelLifting_holds kit
    have ls := formalSumModelLifting_holds kit
    have cm := (tCm kit lc checks.2.1 js).1
    have ru := tRu kit.df.ext WeilDeligneDictionary.indUnique WeilDeligneDictionary.imExists
    obtain ⟨k, _, ⟨σ⟩⟩ := models.1 F
    have hk : SolubleTowers.Adm k := models.2.2.1 k F σ hF
    have h : π.IsUnitaryCuspidalWithSatake (TransferCuspidality.two α β) := ⟨hπ.1, hπ.2, hp⟩
    obtain ⟨π₁, L⟩ := (lc a ε rec hL k F σ 2).1 π h.1
    obtain ⟨φ, hφ⟩ := L.ex
    obtain ⟨ψ₀, N, hs, hy⟩ := (twJ kit.sch kit.df.dim k).1 (kd.c4 k hk) π₁ 0 j (TransferCuspidality₂.exp_zero L h.2.1)
    have hs' : IsSumOfCuspidalParameters ψ₀ N {0} := by simpa using hs
    have S := ls a ε rec hL k F σ
    obtain ⟨v⟩ := TransferCuspidality₂.place k
    have hN : N = j + 1 := by
      rw [← S.2.1 ψ₀ N _ hs' v]
      exact (kit.df.dim.2.1 _ j _ _ (hy.1 v)).1
    subst hN
    obtain ⟨⟨ψ₂, hψ⟩, -⟩ := S.1 ψ₀ _ _ hs'
    have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.sym α β j) := (satakeTensorSymmetricPower_holds kit.sch k F σ).2 j _ _ α β hy (TransferCuspidality₂.sat_of cm hL σ L h)
    have R : φ.Sym j ψ₂ := ⟨fun v => (kit.df.lc k F σ v).2.2.1 j _ _ _ _ (hφ.1 v) (hψ.1 v) (hy.1 _),
      fun τ => (kit.di.lc k F σ τ).2.2 j _ _ _ _ (hφ.2 τ) (hψ.2 τ) hy⟩
    have I := (ru F).2.1 j _ _ _ _ (TransferCuspidality₂.iso_of kit σ hφ ((L.rc φ₁).1 hr)) R hsym
    exact (rd1 a ε rec hL F).eigI _ ψ₂ ψ _ I.1 (SatakeFrobeniusEigenvalues.eig σ hb hψ)

theorem exists_tensor_unitarySum (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : AutomorphicRepComparison.AdmissibleModelClauses) (rd0 : SatakeFamilyBasics) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SolubleTowers.Admissible F) (n n' : ℕ) (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n')
    (hπ : IsUnitaryCuspidal π) (hπ' : IsUnitaryCuspidal π') (c : n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere) :
    ∃ ψ, TenOf rec π π' ψ ∧ USum rec ψ := by
  have cl := (clauses0 kit WeilDeligneDictionary.gN0 kd a ε rec hL).2 F hF
  obtain ⟨φ, φ', ψ, h1, h2, -, -, -, h3⟩ := cl.1 n n' π π' 0 0 hπ.1 hπ'.1 (((rd0 F).expo n π).2 hπ.2)
    (((rd0 F).expo n' π').2 hπ'.2)
  have hc : n ≤ 6 ∨ n' ≤ 6 ∨ π.IsTwistTemperedAlmostEverywhere 0 ∨ π'.IsTwistTemperedAlmostEverywhere 0 := by
    rcases c with c | c | c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (Or.inl (pureAE_zero_of_temperedAE c)))
    · exact Or.inr (Or.inr (Or.inr (pureAE_zero_of_temperedAE c)))
  obtain ⟨h4, h5⟩ := h3 hc
  exact ⟨ψ, ⟨φ, φ', h1, h2, h4⟩, unitarySum_of_formal_zero h5 (by simp)⟩
end TransferCuspidality.R.SymTensorParameters
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RestrictionInductionParameters
open AutomorphicRepComparison
open CharactersWithLocalConditions (Fld)
open LocalCorrespondence (lf)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem dimEq (kit : AutomorphicRepComparison.AutomorphicHypotheses) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n l l' : ℕ}
    (φ₁ φ₂ : AutomorphicRepresentation.Fam K n) (ψ₁ : AutomorphicRepresentation.Fam F l) (ψ₂ : AutomorphicRepresentation.Fam F l') (a₁ : φ₁.Ind ψ₁) (a₂ : φ₂.Ind ψ₂) : l = l' := by
  obtain ⟨v⟩ := TransferCuspidality₂.place F
  have : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := TransferUniqueness₂.over_finite v
  let _ : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := Fintype.ofFinite _
  have hx : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf w.1), e.Over := by
    rintro ⟨w, rfl⟩
    exact (kit.df.ext F K).1 w
  choose e he using hx
  rw [(a₁.1 v e he).1, (a₂.1 v e he).1]

theorem resP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : AutomorphicRepComparison.AdmissibleModelClauses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SolubleTowers.Admissible F) (K : Type) [Field K] [NumberField K] [Algebra F K]
    (hK : SolubleTowers.Admissible K) (n : ℕ) (π : AutomorphicRepresentation.Rep F n) (b : RamanujanSelberg.Pl F → Multiset ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π b) :
    (∃ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ ∧ USum rec ψ) ∧ ∀ ψ : AutomorphicRepresentation.Fam K n, ResOf rec π ψ → Eig ψ (bc K b) := by
  have cl := (clauses0 kit WeilDeligneDictionary.gN0 kd a ε rec hL).2 F hF
  have e0 : π.HasCentralExponent₃ 0 := ((rd0 F).expo n π).2 hπ.2
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, ψ, h1, h2, h3⟩ := (cl.2.2.2.2 K hK).2 n π 0 hπ.1 e0
    exact ⟨ψ, ⟨φ, h1, h2⟩, SymTensorParameters.unitarySum_of_formal_zero h3 rfl⟩
  · rintro ψ₁ ⟨φ₁, hr, hy⟩
    have lc := cuspidalModelLifting_holds kit
    have ls := formalSumModelLifting_holds kit
    have cm := (tCm kit lc checks.2.1 js).1
    have ru := tRu kit.df.ext WeilDeligneDictionary.indUnique WeilDeligneDictionary.imExists
    obtain ⟨f, k, _, _, h, s, σ, hs⟩ := models.2.1 F K
    have hf : SolubleTowers.Adm f := models.2.2.1 f F s hF
    have hk : SolubleTowers.Adm k := models.2.2.1 k K σ hK
    have j6 := ((twJ kit.sch kit.df.dim f).2.2 k h).2 (kd.c6 f k h hf hk)
    have hu : π.IsUnitaryCuspidalWithSatake b := ⟨hπ.1, hπ.2, hp⟩
    obtain ⟨π₁, L⟩ := (lc a ε rec hL f F s n).1 π hu.1
    obtain ⟨ψ', N, hS, hI, hII⟩ := j6 n π₁ 0 hu.1.1 (TransferCuspidality₂.exp_zero L hu.2.1)
    have hN : N = n := by
      obtain ⟨u, u', o⟩ := Tr.exOver h
      have e := (ls a ε rec hL k K σ).2.1 ψ' N {0} hS u'
      rw [hI u u' o] at e
      rw [← e, (kit.df.dim.2.2 f k F K h s σ hs).2 u u' _ o]
      exact (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV f u) n π₁).1
    subst hN
    obtain ⟨⟨ψ, hψ⟩, -⟩ := (ls a ε rec hL k K σ).1 ψ' _ {0} hS
    obtain ⟨φ, hφ⟩ := L.ex
    have hb : IsSatakeFrobeniusEigenvalueFamily σ ψ' (TransferCuspidality.bc K b) := (satakeInductionBaseChange_holds f k F K h s σ hs).2 _ _ b hI (TransferCuspidality₂.sat_of cm hL s L hu)
    have R : φ.Res ψ := ⟨fun v w e he => kit.df.res f k F K h s σ hs (famC π₁).fin ψ'.fin hI v w e _ (φ.fin v) (ψ.fin w)
        he (hφ.1 v) (hψ.1 w), kit.di.res f k F K h s σ hs _ φ ψ _ ψ' hφ hψ hII⟩
    have I := ((ru F).2.2 K).1 _ _ _ _ _ (TransferCuspidality₂.iso_of kit s hφ ((L.rc φ₁).1 hr)) R hy
    exact (rd1 a ε rec hL K).eigI _ ψ ψ₁ _ I.1 (SatakeFrobeniusEigenvalues.eig σ hb hψ)

theorem indP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : AutomorphicRepComparison.AdmissibleModelClauses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SolubleTowers.Admissible F) (K : Type) [Field K] [NumberField K] [Algebra F K]
    (hK : SolubleTowers.Admissible K) (n : ℕ) (π : AutomorphicRepresentation.Rep K n) (b : RamanujanSelberg.Pl K → Multiset ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π b) :
    (∃ ψ : AutomorphicRepresentation.Fam F (n * Module.finrank F K), IndOf rec π ψ ∧ USum rec ψ) ∧
      ∀ l (ψ : AutomorphicRepresentation.Fam F l), IndOf rec π ψ → Eig ψ (automorphicInductionSatake F b) := by
  have cl := (clauses0 kit WeilDeligneDictionary.gN0 kd a ε rec hL).2 F hF
  have e0 : π.HasCentralExponent₃ 0 := ((rd0 K).expo n π).2 hπ.2
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, ψ, h1, h2, h3⟩ := (cl.2.2.2.2 K hK).1 n π 0 hπ.1 e0
    exact ⟨ψ, ⟨φ, h1, h2⟩, SymTensorParameters.unitarySum_of_formal_zero h3 rfl⟩
  · rintro l ψ₁ ⟨φ₁, hr, hy⟩
    have lc := cuspidalModelLifting_holds kit
    have ls := formalSumModelLifting_holds kit
    have cm := (tCm kit lc checks.2.1 js).1
    have ru := tRu kit.df.ext WeilDeligneDictionary.indUnique WeilDeligneDictionary.imExists
    obtain ⟨f, k, _, _, h, s, σ, hs⟩ := models.2.1 F K
    have hf : SolubleTowers.Adm f := models.2.2.1 f F s hF
    have hk : SolubleTowers.Adm k := models.2.2.1 k K σ hK
    have j1 := ((twJ kit.sch kit.df.dim f).2.2 k h).1 (kd.c1 f k h hf hk)
    have hu : π.IsUnitaryCuspidalWithSatake b := ⟨hπ.1, hπ.2, hp⟩
    obtain ⟨π₁, L⟩ := (lc a ε rec hL k K σ n).1 π hu.1
    obtain ⟨ψ', N, hS, hI, hII⟩ := j1 n π₁ 0 hu.1.1 (TransferCuspidality₂.exp_zero L hu.2.1)
    have hN : N = n * Module.finrank F K := by
      obtain ⟨u, u', -⟩ := Tr.exOver h
      have e := (ls a ε rec hL f F s).2.1 ψ' N {0} hS u
      rw [hI u] at e
      rw [← e]
      exact (kit.df.dim.2.2 f k F K h s σ hs).1 _ n u fun u' => (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV k u') n π₁).1
    subst hN
    obtain ⟨⟨ψ, hψ⟩, -⟩ := (ls a ε rec hL f F s).1 ψ' _ {0} hS
    obtain ⟨φ, hφ⟩ := L.ex
    have hb : IsSatakeFrobeniusEigenvalueFamily s ψ' (TransferCuspidality.automorphicInductionSatake F b) := (satakeInductionBaseChange_holds f k F K h s σ hs).1 _ _ b hI (TransferCuspidality₂.sat_of cm hL σ L hu)
    have R : φ.Ind ψ := ⟨fun v _ e he => kit.df.ind f k F K h s σ hs (famC π₁).fin v e n _ (fun w => φ.fin w.1) (ψ.fin v)
        (fun w => ⟨he w, hφ.1 w.1⟩) (by have := hψ.1 v; rwa [hI] at this),
      kit.di.ind f k F K h s σ hs n _ φ ψ _ ψ' hφ hψ hII⟩
    have hl := dimEq kit φ φ₁ ψ ψ₁ R hy
    subst hl
    have I := ((ru F).2.2 K).2 _ _ _ _ _ _ (TransferCuspidality₂.iso_of kit σ hφ ((L.rc φ₁).1 hr)) R hy
    exact (rd1 a ε rec hL F).eigI _ ψ ψ₁ _ I.1 (SatakeFrobeniusEigenvalues.eig s hb hψ)
end TransferCuspidality.R.RestrictionInductionParameters
end
end
section
namespace TransferCuspidality.R
theorem rd2 : AutomorphicRepComparison.AutomorphicHypotheses → AutomorphicRepComparison.AdmissibleModelClauses → TransferCuspidality.JacquetShalikaCuspidalityCriterion → TransferCuspidality.R.SatakeFamilyBasics → TransferCuspidality.R.ParameterFamilyComparison → TransferCuspidality.R.TransferEigenvalues := by
  intro kit kd js rd0 rd1 a ε rec hL F _ _ hF
  exact ⟨fun π α β k hπ hp => SymTensorParameters.symP kit kd js rd0 rd1 hL F hF π α β k hπ hp,
    fun n n' π π' hπ hπ' c => SymTensorParameters.exists_tensor_unitarySum kit kd rd0 hL F hF n n' π π' hπ hπ' c,
    fun K _ _ _ hK n π c hπ hp => RestrictionInductionParameters.resP kit kd js rd0 rd1 hL F hF K hK n π c hπ hp,
    fun K _ _ _ hK n π b hπ hp => RestrictionInductionParameters.indP kit kd js rd0 rd1 hL F hF K hK n π b hπ hp⟩
end TransferCuspidality.R
end

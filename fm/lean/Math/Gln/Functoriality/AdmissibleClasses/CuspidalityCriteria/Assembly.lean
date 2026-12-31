import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Mackey
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Main
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.InductionMatching
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
namespace AdmissibleClasses.P.DihedralCuspidalityModels
end AdmissibleClasses.P.DihedralCuspidalityModels
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (js bc automorphicInductionSatake)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (rd0 SatakeFamilyBasics ParameterFamilyComparison IsUnitaryCuspidal Par SymOf USum Eig TenOf ResOf IndOf)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.SymTensorParameters
export _root_.TransferCuspidality.R.SymTensorParameters (unitarySum_of_formal_zero pureAE_zero_of_temperedAE)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.SymTensorParameters
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.SatakeFrobeniusEigenvalues
export _root_.TransferCuspidality.R.SatakeFrobeniusEigenvalues (eig)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.SatakeFrobeniusEigenvalues
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R.RestrictionInductionParameters
export _root_.TransferCuspidality.R.RestrictionInductionParameters (dimEq)
end AdmissibleClasses.P.CuspidalityCriteria₃.R.RestrictionInductionParameters
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open Filter
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R.SymTensorParameters
open _root_.AutomorphicRepComparison hiding AdmissibleModelClauses models Models clauses0 ForAllAdmissibleFields
open _root_.AdmissibleClasses.P.DihedralCuspidalityModels
open _root_.CharactersWithLocalConditions (Fld)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
theorem symP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : DihedralCuspidalityModels.ModelClassClauseHypotheses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SO.Admissible F) (π : AutomorphicRepresentation.Rep F 2) (α β : RamanujanSelberg.Pl F → ℂ) (j : ℕ)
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
    have hk : SO.Adm k := models.2.2.1 k F σ hF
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
theorem exists_tensor_unitarySum₂ (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : DihedralCuspidalityModels.ModelClassClauseHypotheses) (rd0 : SatakeFamilyBasics) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SO.Admissible F) (n n' : ℕ) (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n')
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
end CuspidalityCriteria₃.R.SymTensorParameters
end
end
section
open NumberField
open Filter
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃.R.RestrictionInductionParameters
open _root_.AutomorphicRepComparison hiding AdmissibleModelClauses models Models clauses0 ForAllAdmissibleFields
open _root_.AdmissibleClasses.P.DihedralCuspidalityModels
open _root_.CharactersWithLocalConditions (Fld)
open _root_.LocalCorrespondence (lf)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
theorem resP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : DihedralCuspidalityModels.ModelClassClauseHypotheses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SO.Admissible F) (K : Type) [Field K] [NumberField K] [Algebra F K]
    (hK : SO.Admissible K) (n : ℕ) (π : AutomorphicRepresentation.Rep F n) (b : RamanujanSelberg.Pl F → Multiset ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π b) :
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
    have hf : SO.Adm f := models.2.2.1 f F s hF
    have hk : SO.Adm k := models.2.2.1 k K σ hK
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
theorem indP (kit : AutomorphicRepComparison.AutomorphicHypotheses) (kd : DihedralCuspidalityModels.ModelClassClauseHypotheses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) (rd0 : SatakeFamilyBasics) (rd1 : ParameterFamilyComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (hF : SO.Admissible F) (K : Type) [Field K] [NumberField K] [Algebra F K]
    (hK : SO.Admissible K) (n : ℕ) (π : AutomorphicRepresentation.Rep K n) (b : RamanujanSelberg.Pl K → Multiset ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π b) :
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
    have hf : SO.Adm f := models.2.2.1 f F s hF
    have hk : SO.Adm k := models.2.2.1 k K σ hK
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
end CuspidalityCriteria₃.R.RestrictionInductionParameters
end
end
section
namespace CuspidalityCriteria₃.R
theorem rd2 : AutomorphicRepComparison.AutomorphicHypotheses → DihedralCuspidalityModels.ModelClassClauseHypotheses → TransferCuspidality.JacquetShalikaCuspidalityCriterion → TransferCuspidality.R.SatakeFamilyBasics → TransferCuspidality.R.ParameterFamilyComparison → CuspidalityCriteria₃.R.AllLiftEigenvalueComparison := by
  intro kit kd js rd0 rd1 a ε rec hL F _ _ hF
  exact ⟨fun π α β k hπ hp => SymTensorParameters.symP kit kd js rd0 rd1 hL F hF π α β k hπ hp,
    fun n n' π π' hπ hπ' c => SymTensorParameters.exists_tensor_unitarySum₂ kit kd rd0 hL F hF n n' π π' hπ hπ' c,
    fun K _ _ _ hK n π c hπ hp => RestrictionInductionParameters.resP kit kd js rd0 rd1 hL F hF K hK n π c hπ hp,
    fun K _ _ _ hK n π b hπ hp => RestrictionInductionParameters.indP kit kd js rd0 rd1 hL F hF K hK n π b hπ hp⟩
end CuspidalityCriteria₃.R
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
export _root_.TransferCuspidality.CuspidalityAssembly (localIsogenyCalculus_holds modAll representation_family_dictionary core adjAll jacquetShalika criterion critAll)
end AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (tri basedRingBasicLemmas_holds tensorGL2GL2Criterion_holds tensorGL2GL3Criterion_holds)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
namespace CuspidalityCriteria₃.CuspidalityAssembly₂
theorem first (t : AdmissibleTransfers₂) : SymM := symM localIsogenyCalculus_holds t modAll representation_family_dictionary core
theorem mainOf (t : AdmissibleTransfers₂) (t2 : AdmissibleSecondCondition) (i : TensorProductRepresentative) (b : SO.BaseChange) : Main :=
  have s := symCrit localIsogenyCalculus_holds t tri (first t)
  have e := selfInd localIsogenyCalculus_holds adjAll (cyc b)
  ⟨jacquetShalika, criterion, s.1, s.2, symDec localIsogenyCalculus_holds t modAll representation_family_dictionary core (first t), e.2, e.1, tenCrit localIsogenyCalculus_holds t,
    tenAny localIsogenyCalculus_holds t2 i, rankTwoTensorCuspCriterion_of_tensor_criteria localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds tensorGL2GL2Criterion_holds tensorGL2GL3Criterion_holds, critAll, baseChange_and_automorphic_induction localIsogenyCalculus_holds adjAll t, tenDih localIsogenyCalculus_holds adjAll (cyc b)⟩
end CuspidalityCriteria₃.CuspidalityAssembly₂
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
export _root_.TransferCuspidality.CuspidalityAssembly (localIsogenyCalculus_holds finite matchingFunctoriality₂ artinQ artinP modAll representation_family_dictionary core classification mackeyAll adjAll galIrrAll critAll soluble)
end AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (classFunctionMatching₂ finite_galois_character_reciprocity finite_order_character_is_galois finiteGroupCharacterTheory cheb basedRingBasicLemmas_holds towerClebschGordanLaws_holds tensorGL2GL2EqualAdjoint_holds primeRank_baseChange_not_cuspidal_induced suba primeRank_baseChange_of_induced baseChangeInductionTransitive_holds rk1 continuous_galois_character_reciprocity invariant_irreducible_extends soluble_tower_closure)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
namespace CuspidalityCriteria₃.CuspidalityAssembly₂
theorem types (t : AdmissibleTransfers₂) (m : Main) : GalType := galType localIsogenyCalculus_holds classFunctionMatching₂ finite m.2.2.1
  (galDih localIsogenyCalculus_holds classFunctionMatching₂ matchingFunctoriality₂ finite_galois_character_reciprocity finite_order_character_is_galois artinQ finiteGroupCharacterTheory (cheb artinQ) finite)
  (galOrd localIsogenyCalculus_holds t classFunctionMatching₂ artinP (cheb artinQ) finite (poly localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds towerClebschGordanLaws_holds core (first t)))
theorem extraOf (t : AdmissibleTransfers₂) (m : Main) (b : SO.BaseChange) (s : StrongArtinSolvableImage) (d : NonSolubleDescent.NonSolubleDescentTheorem) : Extra :=
  ⟨classification, adTwist localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds tensorGL2GL2EqualAdjoint_holds,
    icoPair localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds towerClebschGordanLaws_holds core (first t) m.2.2.2.2.1, mackeyAll, mackeyAdm localIsogenyCalculus_holds adjAll t admissible_compositum mackeyAll,
    fun F L _ _ _ _ _ g h f a p n => ⟨primeRank_baseChange_not_cuspidal_induced localIsogenyCalculus_holds adjAll t suba d F L g h f a p n, fun ⟨K, μ, e, θ, χ, h1, h2, h3⟩ =>
      primeRank_baseChange_of_induced localIsogenyCalculus_holds adjAll t suba baseChangeInductionTransitive_holds rk1 (continuous_galois_character_reciprocity classFunctionMatching₂ finite_galois_character_reciprocity finite) F L g h f a p n K μ e θ χ h1 h2 h3⟩,
    galIrrAll, types t m, finArtin localIsogenyCalculus_holds adjAll (cyc b) admissible_of_prime_galois m.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2.1 critAll soluble
      (desc localIsogenyCalculus_holds adjAll (cyc b) s classFunctionMatching₂ matchingFunctoriality₂ artinQ finiteGroupCharacterTheory invariant_irreducible_extends soluble_tower_closure finite soluble)⟩
end CuspidalityCriteria₃.CuspidalityAssembly₂
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
end AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
namespace AdmissibleClasses.P.CuspidalityCriteria₃.R
export _root_.TransferCuspidality.R (rd1 basic_representation_family_dictionary rd3 twists ePole infl contragredient_arithmetic_frobenius cjb)
end AdmissibleClasses.P.CuspidalityCriteria₃.R
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
namespace CuspidalityCriteria₃.R
open _root_.TransferCuspidality.CuspidalityAssembly hiding extraOf types first mainOf
open _root_.AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂
theorem mainOf (k : AutomorphicRepComparison.AutomorphicHypotheses) (d : DihedralCuspidalityModels.ModelClassClauseHypotheses) (l : LocalCorrespondence.LLC) (t : AdmissibleTransfers₂) (b : SO.BaseChange) (m : CuspidalityCriteria₃.Main) (e : Extra) : Main :=
  have r1 := rd1 k criterion
  have r2 := rd2 k d criterion basic_representation_family_dictionary r1
  have r3 := rd3 localIsogenyCalculus_holds basic_representation_family_dictionary r1
  have r4 := rd4 localIsogenyCalculus_holds basic_representation_family_dictionary r1 r2 r3
  have sc := m.2.2.1
  have ty := typ localIsogenyCalculus_holds basic_representation_family_dictionary twists r4 (nonDihedralTetrahedralOctahedralCase_holds localIsogenyCalculus_holds t modAll representation_family_dictionary core (first t)) sc m.2.2.2.2.1
  ⟨l, fun a ε rec h F _ _ => ⟨ePole localIsogenyCalculus_holds m.1 basic_representation_family_dictionary r1 r3 a ε rec h F, fun hF =>
    ⟨eSym localIsogenyCalculus_holds basic_representation_family_dictionary r4 ty sc m.2.2.2.1 a ε rec h F hF,
      eMore localIsogenyCalculus_holds t basic_representation_family_dictionary twists r4 ty (infl k) sc e.2.1 a ε rec h F hF,
      eGal localIsogenyCalculus_holds basic_representation_family_dictionary r1 ty contragredient_arithmetic_frobenius e.2.2.2.2.2.2.2.1 a ε rec h F hF,
      eTen localIsogenyCalculus_holds t basic_representation_family_dictionary twists r4 ty m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1 a ε rec h F hF,
      eSelf localIsogenyCalculus_holds admissible_of_prime_galois basic_representation_family_dictionary r4 ty m.2.2.2.2.2.2.1 a ε rec h F hF, fun K _ _ _ hK =>
      have x := eExt localIsogenyCalculus_holds adjAll basic_representation_family_dictionary twists r4 critAll m.2.2.2.2.2.2.2.2.2.2.2.1 sc a ε rec h F hF K hK
      have y := eCyc localIsogenyCalculus_holds adjAll (cyc b) admissible_compositum basic_representation_family_dictionary twists r1 r2 r3 r4 cjb critAll m.2.2.2.2.2.2.2.2.2.2.2.2
        e.2.2.2.2.1 a ε rec h F hF K hK
      ⟨x.1, x.2.1, x.2.2, y.1, y.2⟩⟩⟩⟩
end CuspidalityCriteria₃.R
end
end
end AdmissibleClasses.P

namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open Filter
open scoped Classical
noncomputable section
namespace CuspidalityCriteria₃
namespace TensorInfinitesimalCharacter
theorem core (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {F : Type} [Field F] [NumberField F] (adm : SO.Admissible F) (π π' ρ : AutomorphicRepresentationsGL.UC F)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v ∧ RamanujanSelberg.sph π' v ∧ RamanujanSelberg.sph ρ v ∧ RamanujanSelberg.sat ρ v = AutomorphicTensorProduct.tens (RamanujanSelberg.sat π v) (RamanujanSelberg.sat π' v))
    (τ : F →+* ℂ) : RamanujanSelberg.inf ρ τ = (RamanujanSelberg.inf π τ).bind fun z => (RamanujanSelberg.inf π' τ).map (z + ·) := by
  obtain ⟨k, k', _, _, _, s, σ, -⟩ := _root_.SolubleTowers.modelsInAlgClosure_of_towers _root_.SolubleTowers.twF F F
  have hAd := ClassCuspidalityHypotheses.md k F s
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr s
  obtain ⟨x, rx⟩ := hd π
  obtain ⟨x', rx'⟩ := hd π'
  obtain ⟨y, ry⟩ := hd ρ
  have W : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp x} {TotallyRealFunctoriality.ofUnitaryCusp x'} {TotallyRealFunctoriality.ofUnitaryCusp y} := by
    filter_upwards [pl.symm.injective.tendsto_cofinite.eventually h] with w hw
    obtain ⟨a, b, c, e⟩ := hw
    rw [AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton]
    have e1 := rx.hsat _ a
    have e2 := rx'.hsat _ b
    have e3 := ry.hsat _ c
    rw [Equiv.apply_symm_apply] at e1 e2 e3
    exact e3.trans (e.trans (by rw [← e1, ← e2]; rfl))
  have := ClassCuspidalityHypotheses.inf k {TotallyRealFunctoriality.ofUnitaryCusp x} {TotallyRealFunctoriality.ofUnitaryCusp x'} {TotallyRealFunctoriality.ofUnitaryCusp y} (hAd adm) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp x) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp x')
    (TotallyRealFunctoriality.unitary_singleton_unitaryCusp y) W (τ.comp (s : k →+* F))
  rw [SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, rx.hinf, rx'.hinf, ry.hinf] at this
  exact this
end TensorInfinitesimalCharacter
theorem tensorProductRepresentative_holds (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductRepresentative := by
  intro F _ _ adm f f' a a' hf hf' g hg
  obtain ⟨π, -, hπS, hπI, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨π', -, hπS', hπI', -⟩ := RamanujanSelberg.dnF F f'
  obtain ⟨ρ, hρn, hρS, -, -⟩ := RamanujanSelberg.dnF F g
  obtain ⟨g', hn, hS, hI⟩ := RamanujanSelberg.up F ρ
  refine ⟨g', hn.trans hρn, fun v c hc => ?_, fun τ l l' hl hl' => ?_⟩
  · obtain ⟨s1, s2⟩ := hρS v c hc
    rw [← s2]
    exact hS v s1
  · rw [← hπI τ l hl, ← hπI' τ l' hl']
    have e := TensorInfinitesimalCharacter.core hG adm π π' ρ ?_ τ
    · rw [← e]
      exact hI τ
    filter_upwards [hf, hf', hg] with v h1 h2 h3
    obtain ⟨a1, b1⟩ := hπS v _ h1
    obtain ⟨a2, b2⟩ := hπS' v _ h2
    obtain ⟨a3, b3⟩ := hρS v _ h3
    refine ⟨a1, a2, a3, ?_⟩
    rw [b3, b1, b2]
    rfl
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P

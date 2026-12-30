import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
namespace AdmissibleClasses.P.CuspidalityAuxiliary
export _root_.AutomorphicRepresentation (Rep Notion)
end AdmissibleClasses.P.CuspidalityAuxiliary
namespace AdmissibleClasses.P.DihedralCuspidalityModels
export _root_.AutomorphicRepComparison (Fa AllR)
end AdmissibleClasses.P.DihedralCuspidalityModels
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Par two HasCuspidalSymmetricPower IsCuspidalFamily sym IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral Pole tw HasChr IsNontrivialHeckeCharacter Iso ad tensorSatake SelfTw Pairs HasCuspidalTensorProduct hom Aut IsCuspidalConstituent NoCommonConstituent IsUnitaryHeckeCharacter₂ Ext zeta bc HasCuspidalBaseChange automorphicInductionSatake HasCuspidalInduction Fam IsGaloisConjugate OfGal projCard JacquetShalikaPoleOrder JacquetShalikaCuspidalityCriterion TransferCuspidalityCriteria JacquetShalikaClassification Mackey BaseChangePrimeRankCriterion GalIrr)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Matrix
open Complex
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace DihedralCuspidalityModels
open _root_.AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open _root_.AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open _root_.RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open _root_.CharactersWithLocalConditions (Fld Gal)
open _root_.LocalCorrespondence (lf)
open _root_.WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open _root_.AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open _root_.TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open _root_.SymmetricPowerDeduction.Loc (sup tenP)
def ForAllAdmissibleNumberFields (P : LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  AllR fun rec => ∀ (F : Type) [Field F] [NumberField F], SO.Admissible F → P rec F
end DihedralCuspidalityModels
end
end
section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
def Adm (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], SO.Admissible F → P F
def GL2 (P : ∀ (F : Type) [Field F] [NumberField F], Form F → (Pl F → ℂ) → (Pl F → ℂ) → Prop) : Prop :=
  Adm fun F _ _ => ∀ (f : Form F) (α β : Pl F → ℂ), Par f (two α β) → P F f α β
def SymCrit : Prop := GL2 fun _ _ _ f α β => (∀ k, (HasCuspidalSymmetricPower f k ↔ IsCuspidalFamily (sym α β k)) ∧
    (IsCuspidalFamily (sym α β k) ↔ (IsDihedral₂ α β → k < 2) ∧ (IsTetrahedral α β → k < 3) ∧ (IsOctahedral α β → k < 4) ∧ (IsQuasiIcosahedral α β → k < 6)) ∧
    (IsCuspidalFamily (sym α β k) ↔ ∀ j, 0 < j → j ≤ k → Pole (tw ((α * β)⁻¹ ^ j) (sym α β (2 * j))) 0)) ∧
  ((∀ k, IsCuspidalFamily (sym α β k)) ↔ IsCuspidalFamily (sym α β 6)) ∧ ((∀ k, IsCuspidalFamily (sym α β k)) ↔ ∀ j, 0 < j → j ≤ 12 → ¬ HasChr α β j) ∧
  ((∀ k, IsCuspidalFamily (sym α β k)) ↔ ¬ Dihedral f ∧ ¬ Bounded f) ∧
  (¬ IsDihedral₂ α β → (∃ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} ∧ s ≠ t) → ∀ k, HasCuspidalSymmetricPower f k)
def SymChr : Prop := GL2 fun _ _ _ _ α β => (IsDihedral₂ α β → IsLeast {j | 0 < j ∧ HasChr α β j} 2) ∧
  (IsTetrahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 4) ∧ (IsOctahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 6) ∧
  (IsQuasiIcosahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 12)
def SymDec : Prop := GL2 fun _ _ _ _ α β =>
  (IsTetrahedral α β → ∃ μ, IsNontrivialHeckeCharacter μ ∧ (∀ᶠ v in cofinite, μ v ^ 3 = 1) ∧ Iso (tw μ (ad (two α β))) (ad (two α β)) ∧
    Iso (sym α β 3) (tw (α * β * μ) (two α β) + tw (α * β * μ ^ 2) (two α β)) ∧
    Iso (sym α β 4) (tw (α * β) (sym α β 2) + fun v => {(α v * β v) ^ 2 * μ v, (α v * β v) ^ 2 * μ v ^ 2})) ∧
  (IsOctahedral α β → ∃ η σ, IsNontrivialHeckeCharacter η ∧ (∀ᶠ v in cofinite, η v ^ 2 = 1) ∧ Iso (tw η (sym α β 3)) (sym α β 3) ∧ IsCuspidalFamily σ ∧ Iso (tw η σ) σ ∧
    Iso (sym α β 4) (tw (α * β * η) (sym α β 2) + σ)) ∧
  (IsQuasiIcosahedral α β → ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) ∧ IsCuspidalFamily (ad b) ∧ IsCuspidalFamily (tensorSatake b (two α β)) ∧
    Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β))) ∧
    Iso (sym α β 6) (tw ((α * β) ^ 2) (tensorSatake b (two α β)) + tw ((α * β) ^ 3) (ad b)))
def DihedralIffInduced : Prop := GL2 fun F _ _ f α β => IsDihedral₂ α β ↔ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (μ : Form K),
  Module.finrank F K = 2 ∧ μ.n = 1 ∧ SolubleTowers.IsWeakAutomorphicInduction₂ μ f
def SelfInd : Prop := Adm fun F _ _ => ∀ (f : Form F) a, Par f a → (SelfTw a ↔ ∃ (K : Type) (_ : Field K) (_ : NumberField K)
  (_ : Algebra F K) (g : Form K), IsGalois F K ∧ (Module.finrank F K).Prime ∧ SolubleTowers.IsWeakAutomorphicInduction₂ g f)
def TensorCuspidalityCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => f'.IsTemperedAtAlmostAllPlaces ∨ f'.n ≤ 6 → (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) ∧ Aut (ad a') ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ ∀ d, IsCuspidalConstituent d (ad a') → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
  (f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → (IsCuspidalFamily (tensorSatake a a') ↔ NoCommonConstituent (ad a) (ad a'))))
def GeneralTensorCuspCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1))
def RamakrishnanWangTensorCuspCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => f.n = 2 → ¬ SelfTw a →
  (f'.n = 2 → (IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)) ∧ (Iso (ad a) (ad a') ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a))) ∧
  (f'.n = 3 → (IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c (ad a)))))
section
variable {F : Type} [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]
variable (F)
def Good : Prop := SO.Admissible F ∧ SO.Admissible K
end
def BaseChangeInductionCriteria : Prop := Ext fun F K _ _ _ _ _ => Good F K → Aut (zeta F K) ∧
  (∀ (f : Form F) a, Par f a → Aut (bc K a) ∧ (HasCuspidalBaseChange K f ↔ IsCuspidalFamily (bc K a)) ∧
    (IsCuspidalFamily (bc K a) ↔ ∀ d, IsCuspidalConstituent d (zeta F K) → ¬ Iso d (fun _ => {1}) → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
    (f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → (IsCuspidalFamily (bc K a) ↔ NoCommonConstituent (ad a) (zeta F K))) ∧
    (f.n = 2 → ¬ Dihedral f → ¬ Bounded f → IsCuspidalFamily (bc K a))) ∧
  ∀ (g : Form K) b, Par g b → Aut (automorphicInductionSatake F b) ∧ (HasCuspidalInduction F g ↔ IsCuspidalFamily (automorphicInductionSatake F b))
def DihedralTensorCuspCriterion : Prop := Ext fun F K _ _ _ _ _ => SO.Admissible F → Module.finrank F K = 2 → ∀ σ : Gal(K/F), σ ≠ 1 →
  ∀ (a : Fam F) (μ : Pl K → ℂ), IsCuspidalFamily a → IsUnitaryHeckeCharacter₂ μ →
    (IsCuspidalFamily (tensorSatake a (automorphicInductionSatake F fun w => {μ w})) ↔ IsCuspidalFamily (bc K a) ∧ ¬ IsGaloisConjugate σ (tw μ (bc K a)) (tw μ (bc K a)))
def FinArtin : Prop := GL2 fun F _ _ _ α β => IsTetrahedral α β ∨ IsOctahedral α β → (∃ N, 0 < N ∧ ∀ᶠ v in cofinite, (α v * β v) ^ N = 1) →
  ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) ∧ Group.IsSolvable ρ.range
def AdTwist : Prop := Adm (Pairs fun _ _ _ f f' a a' => f.n = 2 → f'.n = 2 → (Iso (ad a) (ad a') ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)))
def IcoPair : Prop := GL2 fun F _ _ _ α β => IsQuasiIcosahedral α β → ∃ α' β' : Pl F → ℂ, IsCuspidalFamily (two α' β') ∧ IsQuasiIcosahedral α' β' ∧ α' * β' = α * β ∧
  Iso (sym α' β' 3) (sym α β 3) ∧ (¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso (two α' β') (tw c (two α β))) ∧
  Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad (two α' β')) (two α β)))
def MackeyAdm : Prop := Ext fun F K _ _ _ _ _ => Good F K → ∀ b : Fam K, IsCuspidalFamily b →
  (IsCuspidalFamily (automorphicInductionSatake F b) ↔ ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M), i ≠ j → i.fieldRange ⊔ j.fieldRange = ⊤ →
    NoCommonConstituent (@bc K _ _ M _ _ i.toRingHom.toAlgebra b) (@bc K _ _ M _ _ j.toRingHom.toAlgebra b))
def GalType : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsDihedral₂ α β ↔ ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
  (¬ IsDihedral₂ α β → (IsTetrahedral α β ↔ projCard ρ = 12) ∧ (IsOctahedral α β ↔ projCard ρ = 24) ∧ (IsQuasiIcosahedral α β ↔ projCard ρ = 60)) ∧
  (IsDihedral₂ α β ∨ IsTetrahedral α β ∨ IsOctahedral α β ∨ IsQuasiIcosahedral α β)
def Main : Prop := JacquetShalikaPoleOrder ∧ JacquetShalikaCuspidalityCriterion ∧ SymCrit ∧ SymChr ∧ SymDec ∧ DihedralIffInduced ∧ SelfInd ∧ TensorCuspidalityCriterion ∧ GeneralTensorCuspCriterion ∧ RamakrishnanWangTensorCuspCriterion ∧ TransferCuspidalityCriteria ∧ BaseChangeInductionCriteria ∧ DihedralTensorCuspCriterion
def Extra : Prop := JacquetShalikaClassification ∧ AdTwist ∧ IcoPair ∧ Mackey ∧ MackeyAdm ∧ BaseChangePrimeRankCriterion ∧ GalIrr ∧ GalType ∧ FinArtin
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (TransfersOverField Ext Pairs Par tensorSatake IsCuspidalFamily sym Pole tw IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral HasChr Fam CuspidalityInputs AdjunctionInExtensions Adj SatakeFamilyIdentities₂ BaseChangeSatakeIdentities GaloisConjugateSatakeIdentities DecompositionFacts Pairing IsUnitaryHeckeCharacter₂ Aut bc automorphicInductionSatake Rank homPoleOrder Iso)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.TensorWithDihedral
export _root_.TransferCuspidality.TensorWithDihedral (gal_two self_pos tw_inv)
end AdmissibleClasses.P.CuspidalityCriteria₃.TensorWithDihedral
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
def AdmissibleTransfers₂ : Prop := Adm TransfersOverField ∧ Ext fun F K _ _ _ _ _ => Good F K → C1 F K ∧ BaseChangeExists F K
instance : Coe AdmissibleTransfers₂ _root_.TransferCuspidality.AdmissibleTransfers := ⟨fun _ => (_root_.TransferCuspidality.transfers_of_admissible_theorem (AdmissibleField.theoremD ModusPonensForm.ga1)).1⟩
def AdmissibleSecondCondition : Prop := Adm C2
def TensorProductRepresentative : Prop := Adm (Pairs fun F _ _ f f' a a' => ∀ g : Form F, Par g (tensorSatake a a') → ∃ g' : Form F, g'.n = g.n ∧
  (∀ v c, Sat v g.φ c → Sat v g'.φ c) ∧ ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → HasInfinitesimalCharacter τ g'.φ (l.bind fun z => l'.map (z + ·)))
def PrimeDegreeTransferCriteria : Prop := Ext fun F K _ _ _ _ _ => SO.Admissible F → IsGalois F K → (Module.finrank F K).Prime →
  C1 F K ∧ BaseChangeExists F K ∧ SolubleTowers.Criteria F K ∧ SolubleTowers.Fibres F K
end CuspidalityCriteria₃
end
end
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
def SymM : Prop := GL2 fun _ _ _ _ α β => ∃ m : ℕ∞, (∀ k : ℕ, IsCuspidalFamily (sym α β k) ↔ k < m) ∧
  (∀ k, IsCuspidalFamily (sym α β k) ↔ ∀ j, 0 < j → j ≤ k → Pole (tw ((α * β)⁻¹ ^ j) (sym α β (2 * j))) 0) ∧
  (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = ⊤) ∧ (IsDihedral₂ α β ↔ m = 2) ∧ (IsTetrahedral α β ↔ m = 3) ∧ (IsOctahedral α β ↔ m = 4) ∧ (IsQuasiIcosahedral α β ↔ m = 6) ∧
  (m = 2 → IsLeast {j | 0 < j ∧ HasChr α β j} 2) ∧ (m = 3 → IsLeast {j | 0 < j ∧ HasChr α β j} 4) ∧
  (m = 4 → IsLeast {j | 0 < j ∧ HasChr α β j} 6) ∧ (m = 6 → IsLeast {j | 0 < j ∧ HasChr α β j} 12) ∧
  (m = ⊤ → ∀ j, 0 < j → ¬ HasChr α β j)
end CuspidalityCriteria₃
end
end
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
theorem tenDih : CuspidalityInputs → AdjunctionInExtensions → PrimeDegreeTransferCriteria → DihedralTensorCuspCriterion := by
  intro k A Y0 F K _ _ _ _ _ adm h2 σ hσ a μ ha hμ
  obtain ⟨hgal, hx⟩ := TensorWithDihedral.gal_two h2 σ hσ
  have hp : (Module.finrank F K).Prime := by rw [h2]; exact Nat.prime_two
  obtain ⟨c1, c6, -, -⟩ := Y0 F K adm hgal hp
  have AD : Adj F K := A F K
  have LK : SatakeFamilyIdentities₂ K := k.l0 K
  have LF : SatakeFamilyIdentities₂ F := k.l0 F
  have L1 : BaseChangeSatakeIdentities F K := k.l1 F K
  have L2 : GaloisConjugateSatakeIdentities F K := k.l2 F K
  have DF : DecompositionFacts F := k.dec F
  have DK : DecompositionFacts K := k.dec K
  have PF : Pairing F := k.pr F
  have PK : Pairing K := k.pr K
  obtain ⟨-, -, hO⟩ := k.ops K
  have hO' := hO
  obtain ⟨-, -, -, hz⟩ := hO _ hμ
  have hz' : ∀ᶠ w in cofinite, μ w ≠ 0 := by
    filter_upwards [hz] with w hw h0
    exact hw.1 (by simp [h0])
  have hμi : IsUnitaryHeckeCharacter₂ μ⁻¹ := (DK.chr μ hμ).2.1
  have hb : Aut (bc K a) := AD.bc c6 a (DF.ofCusp a ha)
  set Y : Fam K := tw μ (bc K a) with hYdef
  have hY : Aut Y := DK.twA _ μ hμ hb
  have hAY : Aut (automorphicInductionSatake F Y) := AD.ai c1 Y hY
  have hT : tensorSatake a (automorphicInductionSatake F fun w => {μ w}) = automorphicInductionSatake F Y := by
    rw [LF.comm, L1.proj, hYdef, LK.twE]
    rfl
  rw [hT]
  obtain ⟨n, hn, hr⟩ := DF.rankC a ha
  have hrY : Rank Y n := by
    have := LK.rank_tensorSatake _ _ 1 n (LK.rankS μ) (L1.rank_baseChangeSatake a n hr)
    rw [one_mul, ← LK.twE] at this
    exact this
  have h1 : 1 ≤ homPoleOrder Y Y := TensorWithDihedral.self_pos LK DK PK hY hn hrY
  choose c hc using fun s => L2.ex s Y
  have hc1 : Iso Y (c 1) := (L2.one _ _).1 (hc 1)
  have hcσ : Aut (c σ) := ((AD.conj σ Y _ (hc σ)).1 hY)
  have hsum : homPoleOrder (automorphicInductionSatake F Y) (automorphicInductionSatake F Y) = homPoleOrder Y Y + homPoleOrder Y (c σ) := by
    rw [AD.gal hgal Y Y c hY hY hc, Fintype.sum_eq_add 1 σ hσ.symm
      (fun x h => absurd (hx x) (by tauto)), PK.iso Y (c 1) Y Y (LK.refl Y) (LK.symm _ _ hc1)]
  constructor
  · intro hC
    have e1 := (PF.crit _ hAY).1 hC
    have hYY : homPoleOrder Y Y = 1 := by omega
    have hYc : homPoleOrder Y (c σ) = 0 := by omega
    have hCY : IsCuspidalFamily Y := (PK.crit Y hY).2 hYY
    refine ⟨DK.isoC _ _ (TensorWithDihedral.tw_inv hz' _) ((hO' Y hCY).2.2.1 _ hμi), fun hcon => ?_⟩
    have hi : Iso (c σ) Y := ((L2.uniq σ Y (c σ) Y (hc σ)).1 hcon)
    have := PK.iso Y (c σ) Y Y (LK.refl Y) hi
    omega
  · rintro ⟨hCb, hnc⟩
    have hCY : IsCuspidalFamily Y := (hO' _ hCb).2.2.1 _ hμ
    have hCc : IsCuspidalFamily (c σ) := (AD.conj σ Y _ (hc σ)).2 hCY
    have hYY : homPoleOrder Y Y = 1 := (PK.crit Y hY).1 hCY
    have hni : ¬ Iso Y (c σ) := fun h =>
      hnc ((L2.uniq σ Y (c σ) Y (hc σ)).2 (LK.symm _ _ h))
    have hYc : homPoleOrder Y (c σ) = 0 := by rw [PK.cusp _ _ hCY hCc, if_neg hni]
    exact (PF.crit _ hAY).2 (by omega)
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (CuspidalityInputs AdjunctionInExtensions IsCuspidalFamily Aut bc Rank IsTemperedFamily₂ IsTemperedAutomorphic homPoleOrder ad zeta automorphicInductionSatake)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
open _root_.TransferCuspidality.BaseChangeAndInduction₂
theorem baseChange_and_automorphic_induction : CuspidalityInputs → AdjunctionInExtensions → AdmissibleTransfers₂ → BaseChangeInductionCriteria := by
  intro k hA hT F K _ _ _ _ _ hG
  have A := hA F K
  have D := k.dec F
  have DK := k.dec K
  have P := k.pr F
  have L := k.l0 F
  have L1 := k.l1 F K
  have hT1 := hT.1 F hG.1
  obtain ⟨h1, h6⟩ := hT.2 F K hG
  have T := k.tena F hT1
  refine ⟨zAut k A h1, ?_, ?_⟩
  · intro f a hp
    have hc : IsCuspidalFamily a := ⟨f, hp⟩
    have ha := D.ofCusp a hc
    have hB : Aut (bc K a) := A.bc h6 a ha
    have hr : Rank a f.n := D.rankP f a hp
    refine ⟨hB, ⟨?_, ?_⟩, cuspidal_baseChange_iff_constituents_zeta k A hT1 h1 a hc hB, ?_, ?_⟩
    · rintro ⟨g, -, hg, -⟩
      exact ⟨g, (L1.up _ hp).mono fun w hw => hg w _ hw⟩
    · intro hcb
      obtain ⟨S, hS, -, hs, hi⟩ := h6 f
      obtain ⟨g, hg, hs', hi'⟩ := k.exa K S (bc K a) ((L1.up _ hp).mono fun w hw => hs w _ hw) hcb
      exact ⟨g, hg.trans hS, fun w b h => hs' _ _ (hs w b h), fun τ l h => hi' τ l (hi τ l h)⟩
    · intro htm
      obtain ⟨hd, -, hcr⟩ := cuspidal_baseChange_iff_homPoleOrder_ad_zeta k A hT1 h1 a hc hB (T.2.2.2.1 f a hp htm)
      exact hcr.trans (P.disj _ _ hd (zAut k A h1)).symm
    · intro h2 hnd hnb
      by_contra hnc
      rw [h2] at hr
      have hta : IsTemperedFamily₂ a := T.2.2.2.1 f a hp (Or.inr (by omega))
      have ta : IsTemperedAutomorphic a := ⟨ha, hta⟩
      have hh := (T.2.1 a a ta ta).2.1
      obtain ⟨hd, h0, hcr⟩ := cuspidal_baseChange_iff_homPoleOrder_ad_zeta k A hT1 h1 a hc hB hta
      obtain ⟨hd', hi, -⟩ := P.adj a hc hh
      have hpos : 0 < homPoleOrder (ad a) (zeta F K) := Nat.pos_of_ne_zero fun h => hnc (hcr.2 h)
      obtain ⟨d, hda, hdz⟩ := P.common _ _ hd (zAut k A h1) hpos
      have hcad : IsCuspidalFamily (ad a) := by
        by_contra hn
        obtain ⟨c, hc', ho⟩ := sumRank D L (ad a) hd (adRank D L a ha hr hd) hn
        exact noChr k f a hp hd hi h0 hnd c hc' ho
      have hdi := P.iso_of_cuspidalConstituent d _ hda hcad
      obtain ⟨-, r, -, hzr⟩ := hdz
      exact hnb (bddOf k L1 f a hp hr ⟨r, L.trans _ _ _ hzr (L.addI _ _ _ _ hdi (L.refl _))⟩)
  · intro g b hp
    have hc : IsCuspidalFamily b := ⟨g, hp⟩
    refine ⟨A.ai h1 b (DK.ofCusp b hc), ?_, ?_⟩
    · rintro ⟨f, -, hf, -⟩
      refine ⟨f, ?_⟩
      exact ((L1.down _ hp).and L1.unr).mono fun v hv => hf v b fun w hw => ⟨hv.2 w hw, hv.1 w hw⟩
    · intro hca
      obtain ⟨S, hS, -, hs, hi⟩ := h1 g
      obtain ⟨f, hf, hs', hi'⟩ := k.exa F S (automorphicInductionSatake F b)
        (((L1.down _ hp).and L1.unr).mono fun v hv => hs v b fun w hw => ⟨hv.2 w hw, hv.1 w hw⟩) hca
      exact ⟨f, hf.trans hS, fun v b' h => hs' _ _ (hs v b' h), fun τ l h => hi' τ _ (hi τ l h)⟩
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Model CuspidalityInputs MOD BasedRingDictionaryHolds Core TransfersOverField BasedRingDictionary DecompositionFacts SatakeFamilyIdentities₂ RankTwoSatakeIdentities IsCuspidalFamily two IsTemperedAutomorphic sym)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerDecompositions
export _root_.TransferCuspidality.SymPowerDecompositions (mEq tetrahedral_symPower_decomposition octahedral_symPower_decomposition icosahedral_sym_decomposition)
end AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerDecompositions
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
theorem symDec : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → Core → SymM → SymDec := by
  intro kit trf mod dict core hsm F _ _ adm f α β hpar
  have TR : TransfersOverField F := trf.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := mod F TR
  have D : BasedRingDictionary M := dict F TR R M
  have K : DecompositionFacts F := kit.dec F
  have L : SatakeFamilyIdentities₂ F := kit.l0 F
  have l3 : RankTwoSatakeIdentities F := kit.l3 F
  have hC : IsCuspidalFamily (two α β) := ⟨f, hpar⟩
  obtain ⟨hw, ht, tow⟩ := D.tow α β hC
  have tena := kit.tena F TR
  have hs : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => tena.2.2.2.2.2 α β k hC
  obtain ⟨mc, hmc, -, -, -, -, -, -, d3, d4, d6, -⟩ := core R M.B _ _ _ tow
  obtain ⟨ms, hms, -, -, -, hT, hO, hI, -⟩ := hsm F adm f α β hpar
  have hm : mc = ms := SymPowerDecompositions.mEq fun k => by
    rw [← hmc k, ← hms k]
    exact D.cusp _ (hs k)
  subst hm
  have hops := (kit.ops F).2.2
  have h0 : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [(hops _ hC).2.2.2] with v hv
    exact hv.1
  refine ⟨fun h => SymPowerDecompositions.tetrahedral_symPower_decomposition D K L l3 hw ht hs h0 (d3 (hT.1 h)),
    fun h => SymPowerDecompositions.octahedral_symPower_decomposition D K L hw hs (d4 (hO.1 h)),
    fun h => SymPowerDecompositions.icosahedral_sym_decomposition D K L l3 hw ht hs (fun b hb => (hops b hb).2.1)
      (fun a b ha hb => (tena.2.1 a b ha hb).1) (d6 (hI.1 h))⟩
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P

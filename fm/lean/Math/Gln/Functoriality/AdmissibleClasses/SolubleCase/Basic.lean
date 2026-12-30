import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleClasses.P
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
class AdmissibleFieldClass where
  A : Fld → Prop
  IsAdmissible₃ : ∀ (K : Type) [Field K], Prop
class NumberFieldClassFrame [AdmissibleFieldClass] : Prop where
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), AdmissibleFieldClass.A k → SolubleTowers.PrimeCyclicTowerLe n k K → AdmissibleFieldClass.A K
  cm : ∀ (k : Fld) [NumberField k], IsTotallyReal k ∨ IsCMField k → AdmissibleFieldClass.A k
  aca : CyclicBaseChange.C.ArthurClozel₂ fun _ => True
  frameCondition : CyclicBaseChange.C.InfCharCompatibility fun _ => True
  tpw : ∀ (k : Fld) [NumberField k], AdmissibleFieldClass.A k → SolubleTowers.TPw k
class KFr3 [AdmissibleFieldClass] : Prop where
  tp : ∀ (k : Fld) [NumberField k], AdmissibleFieldClass.A k → ∃ (F : Fld) (_ : NumberField F) (h : F ≤ k), SolubleTowers.HasTensorProducts h
  t4 : ∀ (k : Fld) [NumberField k], AdmissibleFieldClass.A k → ∀ π : AutomorphicRepresentationsGL.UC k, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
namespace SO
export _root_.SolubleTowers (PrimeCyclicTowerLe HasFiniteLevel₅ TPw)
variable [AdmissibleFieldClass]
def Adm (K : Fld) : Prop := AdmissibleFieldClass.A K
def Tow (K : Fld) : Prop := AdmissibleFieldClass.A K
def IsAdmissibleTotallyComplex (K : Fld) : Prop := AdmissibleFieldClass.A K ∧ CyclicBaseChange.C.TCx K
def Admissible (K : Type) [Field K] : Prop := AdmissibleFieldClass.IsAdmissible₃ K
def ForAdmissibleCyclicExtensions (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → Prop) : Prop :=
  Cyc fun k k' _ _ d s σ η C => Adm k → P k k' d s σ η C
def TwF : Prop := (∀ n k K, PrimeCyclicTowerLe n k K → k ≤ K ∧ (FiniteDimensional ℚ k → FiniteDimensional ℚ K) ∧ (∀ m, n ≤ m → PrimeCyclicTowerLe m k K) ∧
    (∀ m K', PrimeCyclicTowerLe m K K' → PrimeCyclicTowerLe (n + m) k K') ∧ (∀ X : Fld, FiniteDimensional ℚ X → FiniteDimensional ℚ k → PrimeCyclicTowerLe n (k ⊔ X) (K ⊔ X)) ∧
    (FiniteDimensional ℚ k → Adm k → Adm K)) ∧
  (∀ k K : Fld, FiniteDimensional ℚ k → SolStep k K → ∃ n, PrimeCyclicTowerLe n k K) ∧
  (∀ (k K : Fld) [NumberField k] [NumberField K], SolStep k K → k ≠ K → ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s σ η : _),
    d.Prime ∧ CycExt k k₁ d s σ η ∧ SolStep k₁ K ∧ k₁.relfinrank K < k.relfinrank K) ∧
  (∀ k K X : Fld, FiniteDimensional ℚ X → k ≤ X → SolStep k K → SolStep X (K ⊔ X) ∧ X.relfinrank (K ⊔ X) ≤ k.relfinrank K) ∧
  (∀ (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ), HasFiniteLevel₅ χ → ∃ K : Fld, SolStep k K ∧ ∀ g : Gal k, (g : G) ∈ Gal K ↔ χ g = 1) ∧
  (∀ (k : Fld) [NumberField k], (IsTotallyReal k ∨ IsCMField k → Adm k) ∧ (Tow k ∨ IsAdmissibleTotallyComplex k → Adm k) ∧ (IsAdmissibleTotallyComplex k → IsTotallyComplex k)) ∧
  ∀ (k X : Fld) [NumberField k] [NumberField X], ∃ _ : NumberField (k ⊔ X : Fld),
    (IsTotallyReal X → IsCMField k → IsCMField (k ⊔ X : Fld)) ∧ (IsTotallyReal X → IsTotallyReal k → IsTotallyReal (k ⊔ X : Fld))
def ArthurClozelCyclic : Prop := ForAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def ArthurClozelTotallyComplex₂ : Prop := ForAdmissibleCyclicExtensions fun k k' _ _ d _ _ _ C => IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k') → AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def InfinitesimalCharacterCyclicLifts : Prop := ForAdmissibleCyclicExtensions fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le))) ∧ (IsWeakAutomorphicInduction C.le A' A →
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ')
def BCt : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), Adm k → PrimeCyclicTowerLe n k K → ∀ A : Isob k,
  ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def TPu : Prop := ∀ (K : Fld) [NumberField K], Tow K ∨ IsAdmissibleTotallyComplex K → TPw K
instance : Coe TwF _root_.SolubleTowers.TwF := ⟨fun _ => _root_.SolubleTowers.twF⟩
instance : Coe ArthurClozelCyclic _root_.SolubleTowers.CyclicInductionAndBaseChange := ⟨fun _ => _root_.SolubleTowers.M.ac⟩
instance : Coe ArthurClozelTotallyComplex₂ _root_.SolubleTowers.ComplexCyclicInductionAndBaseChange := ⟨fun _ => _root_.SolubleTowers.M.arthur_clozel_induction_baseChange⟩
instance : Coe InfinitesimalCharacterCyclicLifts _root_.SolubleTowers.CyclicTransferInfinitesimalCharacters := ⟨fun _ => _root_.SolubleTowers.M.infinitesimalCharArtin_holds⟩
instance : Coe BCt _root_.SolubleTowers.BCt := ⟨fun _ => _root_.SolubleTowers.M.bct⟩
instance : Coe TPu _root_.SolubleTowers.TPu := ⟨fun _ => _root_.SolubleTowers.M.tpu⟩
theorem adm_tw (T : TwF) {n : ℕ} {k K : Fld} [NumberField k] (t : PrimeCyclicTowerLe n k K) (a : Adm k) : Adm K :=
  (T.1 n k K t).2.2.2.2.2 inferInstance a
theorem totallyComplex_of_tower (T : TwF) {n : ℕ} {k K : Fld} [NumberField k] (t : PrimeCyclicTowerLe n k K) (a : IsAdmissibleTotallyComplex k) : IsAdmissibleTotallyComplex K :=
  ⟨adm_tw T t a.1, fun φ r => a.2 _ (r.comp (IntermediateField.inclusion (T.1 n k K t).1).toRingHom)⟩
variable [NumberFieldClassFrame]
theorem twF : TwF :=
  have T := _root_.SolubleTowers.twF
  ⟨fun n k K t => have a := T.1 n k K t
    ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, fun f x => have := CharactersWithLocalConditions.nf k; NumberFieldClassFrame.up k K n x t⟩,
    T.2.1, T.2.2.1, T.2.2.2.1, T.2.2.2.2.1,
    fun k _ => ⟨NumberFieldClassFrame.cm k, fun h => h.elim id (·.1), fun h => (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k).1 h.2⟩, T.2.2.2.2.2.2⟩
theorem totallyComplex_of_prime_cyclic {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (a : IsAdmissibleTotallyComplex k) : IsAdmissibleTotallyComplex k' :=
  totallyComplex_of_tower twF (.step 0 k k k' d s σ η C (.refl 0 k) hd) a
theorem adm_step {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (a : Adm k) : Adm k' :=
  adm_tw twF (.step 0 k k k' d s σ η C (.refl 0 k) hd) a
theorem M.ac : ArthurClozelCyclic := fun k k' _ _ d s σ η C hd _ => NumberFieldClassFrame.aca k k' d s σ η C hd trivial
theorem M.arthur_clozel_induction_baseChange : ArthurClozelTotallyComplex₂ := fun k k' _ _ d s σ η C hd _ _ => NumberFieldClassFrame.aca k k' d s σ η C hd trivial
theorem M.infinitesimal_character_cyclic_lifts_holds : InfinitesimalCharacterCyclicLifts := fun k k' _ _ d s σ η C hd _ => NumberFieldClassFrame.frameCondition k k' d s σ η C hd trivial
theorem M.bct : BCt := fun n k K _ _ h _ =>
  CyclicBaseChange.C.bCt CyclicBaseChange.C.SolubleTransferFields.upAny _root_.SolubleTowers.M.I _root_.SolubleTowers.M.nonUnitaryLifts_holds NumberFieldClassFrame.aca NumberFieldClassFrame.frameCondition n k K h trivial
theorem M.tpu : TPu := fun K _ h => NumberFieldClassFrame.tpw K (h.elim id (·.1))
end SO
end AdmissibleClasses.P

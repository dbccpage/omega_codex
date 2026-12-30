import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin

namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
section
variable {F K : Fld} [NumberField F] [NumberField K]
end
def InfCharTensorAdmissible : Prop := ∀ (k : Fld) [NumberField k] (X Z A : Isob k), Adm k → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit A →
  IsWeakTensorProduct₂ X Z A → ∀ φ, isobaricInfinitesimalCharacter A φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·)
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (PP Sys RelativeGaloisSubgroup PrimeWithFrobenius MatchesAlmostEverywhere₂ Trs inc Coc IsEigenvalueMultiset IsVirtuallyAutomorphic HasFiniteLevel₅ Sol Rad)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def SolubleInductionHypothesis (n : ℕ) : Prop := ∀ (F M : Fld) [NumberField F] [NumberField M], IsAdmissibleTotallyComplex F → SolStep F M → F.relfinrank M < n → PP F M
structure Cfg where
  F : Fld
  M : Fld
  F₁ : Fld
  [nF : NumberField F]
  [nM : NumberField M]
  [n₁ : NumberField F₁]
  p : ℕ
  s : G
  σ : F₁ ≃+* F₁
  η : Hecke F
  C : CycExt F F₁ p s σ η
  pp : p.Prime
  tc : IsAdmissibleTotallyComplex F
  sol : SolStep F M
  le : F₁ ≤ M
attribute [instance] Cfg.nF Cfg.nM Cfg.n₁
def Cfg.sys (c : Cfg) : Sys (Gal c.F) where
  p := c.p
  A := RelativeGaloisSubgroup c.F c.M
  η := c.C.eta.choose
  Lv := {N | ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver c.F L ∧ N = RelativeGaloisSubgroup c.F L}
  Pl := PrimeWithFrobenius c.F
  Fr w := w.g
  In w := (Ine w.P).subgroupOf _
  Ne w w' := w.v ≠ w'.v
  Y := CF c.F
  sat y w := satI {y} w.v
  Dn y θ := y.f.Unitary ∧ ∃ Y, WBC c.C.le {y} Y ∧ MatchesAlmostEverywhere₂ Y (subgroupExtendByZero₃ θ)
def HoldsUnderSolubleInduction (P : Cfg → Prop) : Prop := ∀ (n : ℕ), SolubleInductionHypothesis n → ∀ c : Cfg, c.F.relfinrank c.M ≤ n → P c
def ImpliesForBoundedDegree (P Q : Cfg → Prop) : Prop := ∀ (n : ℕ), (∀ c : Cfg, c.F.relfinrank c.M ≤ n → P c) → ∀ c : Cfg, c.F.relfinrank c.M ≤ n → Q c
section
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]
end
def AxB : Prop := ∀ c : Cfg, c.sys.Base ∧ c.sys.Res ∧ c.sys.MarkedCharactersExist
def AxE : Prop := HoldsUnderSolubleInduction fun c => c.sys.DescentExists ∧ c.sys.DescentUniqueUpToTwist ∧ c.sys.Inv
def SystemPropertyOfUniqueness : Prop := ∀ c : Cfg, c.sys.DescentUniqueUpToTwist → (c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)) → c.sys.Pw
def AxI : Prop := HoldsUnderSolubleInduction fun c => c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)
def SystemTensorProperty : Prop := HoldsUnderSolubleInduction fun c => c.sys.DescentExists → c.sys.TensorDescent
def Up : Prop := ∀ (c : Cfg) (F' L : Fld) [NumberField F'] (h : c.F ≤ F'), SolStep c.F F' → FiniteDimensional ℚ L → GalOver c.F L → c.M ≤ L →
  (∀ g ∈ Gal c.F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) → ∃ (c' : Cfg) (h' : c.F ≤ c'.F), c'.F = F' ∧ c'.p = c.p ∧
    c'.F.relfinrank c'.M ≤ c.F.relfinrank c.M ∧ c'.sys.η = c.sys.η.comp (inc h') ∧ c'.sys.A = c.sys.A.comap (inc h') ∧
    ∀ (X : Type) [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X), e.Kill (RelativeGaloisSubgroup c.F L) → c.sys.Ok e → Trs X c.sys.η.ker →
      letI := MulAction.compHom X (inc h')
      c'.sys.Ok (e.comp (inc h')) ∧ Trs X c'.sys.η.ker ∧ ∀ y, c.sys.Dn y e.ch → ∃ y', c'.sys.Dn y' (e.comp (inc h')).ch ∧
        ∀ w, SphI {y} (und h' w) → satI {y'} w = (satI {y} (und h' w)).map (· ^ fd h' w)
def Ref : Prop := ∀ c : Cfg, c.sys.All fun X _ e => (∀ y w, c.sys.Dn y e.ch → c.sys.Good e w → SphI {y} w.v ∧
    (c.sys.η w.g = 1 → IsEigenvalueMultiset (c.sys.sat y w) e.ch w.g)) ∧
  (∀ y (j : ℕ), c.sys.Dn y e.ch → ∃ y', c.sys.Dn y' e.ch ∧ ∀ w, c.sys.Good e w →
    c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η w.g : ℂ) ^ j * ·)) ∧
  (Trs X c.sys.η.ker → ∀ (L : Fld) (T : Finset (AutomorphicTensorProduct.Pl c.F)), FiniteDimensional ℚ L → GalOver c.F L → ∃ w : PrimeWithFrobenius c.F, w.v ∉ T ∧
    Ine w.P ⊓ Gal c.F ≤ Gal L ∧ c.sys.Good e w ∧ c.sys.η w.g ≠ 1 ∧ e.ch w.g ≠ 0)
def T9 (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X), c.sys.Adm φ → c.sys.Ok (φ ^ c.p) →
  Trs X c.sys.η.ker → ∃ y, c.sys.Dn y (φ ^ c.p).ch ∧ ∀ w, c.sys.Good φ w → (c.sys.sat y w).sum = (φ ^ c.p).ch w.g
def TransitivePowerMatching (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X), c.sys.Adm φ → c.sys.Ok (φ ^ c.p) →
  Trs X c.sys.η.ker → ∃ y : CF c.F, c.sys.Dn y (φ ^ c.p).ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ (φ ^ c.p).ch)
def CocycleMatching (c : Cfg) : Prop := c.sys.All fun X _ e => ∃ y : CF c.F, MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)
def TransitiveCocycleAutomorphy (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X), c.sys.Adm e → Trs X (⊤ : Subgroup (Gal c.F)) →
  IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ e.ch)
def M9 : Prop := ∀ c : Cfg, c.sys.Ax → c.sys.TwoPlaceComparison → T9 c
def TransitivePowerMatchingStep : Prop := ImpliesForBoundedDegree (fun c => c.sys.Ax ∧ T9 c) TransitivePowerMatching
def CocycleMatchingStep : Prop := ImpliesForBoundedDegree (fun c => c.sys.Ax ∧ TransitivePowerMatching c ∧
  c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)) CocycleMatching
def CocycleAutomorphyStep : Prop := ∀ c : Cfg, c.sys.Ax → CocycleMatching c → TransitiveCocycleAutomorphy c
def M4 : Prop := (∀ c : Cfg, TransitiveCocycleAutomorphy c → PP c.F c.M) ∧ ∀ (F : Fld) [NumberField F], PP F F
def SolubleInductionAllDegrees : Prop := ∀ n, SolubleInductionHypothesis n
def SolubleArtinTotallyComplex : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), IsAdmissibleTotallyComplex F → HasFiniteLevel₅ ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def SolubleArtinOverTower : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), Tow F → HasFiniteLevel₅ ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def Inf0 : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ) (A : Isob F), HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) →
  (Adm F ∧ Sol ρ) ∨ (IsTotallyReal F ∧ Rad ρ) → ∀ φ, isobaricInfinitesimalCharacter A φ = Multiset.replicate n 0
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (VAg MtA PP RelativeGaloisSubgroup MatchesAlmostEverywhere₂)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SolubleArtinTowers
export _root_.SolubleTowers.SolubleArtinAutomorphy (ker_fld sol_step Mt_finset_sum)
end AdmissibleClasses.P.SO.SolubleArtinTowers
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.SolubleArtinTowers
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem solubleArtinTotallyComplex_of_induction (hP : SolubleInductionAllDegrees) (hV : VAg) (hA : MtA) : SolubleArtinTotallyComplex := by
  intro F _ n ρ tc fl sol
  obtain ⟨M, le, fd, e⟩ := ker_fld ρ fl
  have nM : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have pp : PP F M := hP _ F M tc (sol_step le fd e sol) (Nat.lt_succ_self _)
  obtain ⟨I, _, d, r, hr, hs⟩ := (hV F).2.2.2 n ρ fl
  have one : ∀ (i) (a : Gal F), (a : G) ∈ Gal M → r i a = 1 := fun i a ha =>
    (hr i).2 a (by
      have : a ∈ RelativeGaloisSubgroup F M := ha
      rw [e] at this
      exact this)
  have ex : ∀ i, ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch (r i)) := fun i => pp (d i) (r i)
    ⟨M, fd, fun g hg => one i g hg⟩ (hr i).1 fun a b ha hb => by rw [one i a ha, one i b hb]
  choose π hπ using ex
  exact ⟨∑ i, {π i}, hs ▸ Mt_finset_sum hA _ _ hπ⟩
end SO.SolubleArtinTowers
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MtE PrimeWithFrobenius MonomialRepresentationOfCocycle Coc Chf Eig MtA VAg MatchesAlmostEverywhere₂ IsVirtuallyAutomorphic)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.CocycleAutomorphy
export _root_.SolubleTowers.MarkedCocycles (gal_over OrderFiveMarking main)
end AdmissibleClasses.P.SO.CocycleAutomorphy
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace CocycleAutomorphy
lemma exists_place (hM : MtE) (c : Cfg) : ∃ w : PrimeWithFrobenius c.F, c.sys.In w ≤ c.sys.A := by
  obtain ⟨B, hB⟩ := (hM c.F).2.1 c.M inferInstance
  obtain ⟨P, hP, off, -⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ c.F c.M c.sol.2.1 (gal_over c.sol) 1 (one_mem _) (B.filter Nat.Prime)
    fun p m => (Finset.mem_filter.1 m).2
  have o : Off B P := fun p m pp => off p (Finset.mem_filter.2 ⟨m, pp⟩)
  obtain ⟨w, rfl⟩ := (hM c.F).1 P hP
  exact ⟨w, fun g hg => Subgroup.mem_subgroupOf.2 (hB _ w.hP o (Subgroup.mem_subgroupOf.1 hg))⟩
lemma chf (hI : MonomialRepresentationOfCocycle) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (d : Coc (Gal c.F) X) (a : c.sys.Adm d) (x : X) :
    Chf c.F (subgroupExtendByZero₃ d.ch) := by
  obtain ⟨hf, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := a
  haveI := hf
  exact (hI c.F c.F c.M L X d x le_rfl c.sol.1 (gal_over c.sol) fL k fx).1
theorem m12 (E : Eig) (hT : TPu) (hA : MtA) (hI : MonomialRepresentationOfCocycle) (hV : VAg) (hM : MtE) : CocycleAutomorphyStep := by
  intro c ax t11 X _ e he tr
  haveI : Finite X := he.1
  obtain ⟨N, hN, hK⟩ := he.2.2
  obtain ⟨w, hw⟩ := exists_place hM c
  obtain ⟨χ, ad, -, -, -, -, i, hi, x₀, ho, h1⟩ := ax.mark X he.1 he.2.1 tr N hN w w 1 1 5 hw hw (Or.inr ⟨rfl, rfl⟩)
    (fun _ => ⟨IsOfFinOrder.one, rfl⟩) (fun _ => ⟨IsOfFinOrder.one, rfl⟩) (by norm_num)
  have bs := ax.base
  have lv := bs.2.2.2.2.2.1
  have m : OrderFiveMarking c.sys.A N χ i x₀ := ⟨(lv _ bs.2.2.2.2.1).1, (lv N hN).1, he.2.1, tr, hi, ho, h1⟩
  obtain ⟨ok1, ok2, o₀, hoff, hdiag⟩ := main E bs he ad hN hK m
  obtain ⟨y₁, m₁⟩ := t11 X (e * χ) ok1
  obtain ⟨y₂, m₂⟩ := t11 X χ ok2
  obtain ⟨⟨x⟩, -⟩ := tr
  have c1 : Chf c.F (subgroupExtendByZero₃ (e * χ).ch) := chf hI c _ ok1.1 x
  have c2 : Chf c.F (subgroupExtendByZero₃ χ.ch) := chf hI c _ ok2.1 x
  have c3 : Chf c.F (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) := ((hV c.F).1 _ _ c2 c2).2.2
  have cZ := ((hV c.F).1 _ _ c1 c3).2.1
  have d2 : MatchesAlmostEverywhere₂ (dualI {y₂}) (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) := (hA c.F {y₂} 0 _ 0 m₂).2.2.2.2.2.1
  have a1 := hA c.F {y₁} (dualI {y₂}) _ (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) m₁
  obtain ⟨Z, uZ, wZ⟩ := hT c.F (Or.inr c.tc) {y₁} (dualI {y₂}) m₁.1 d2.1 (a1.2.2.2.2.2.2.1 c1)
  have mZ := (a1.2.2.2.2.2.2.2.1 Z d2 uZ).1 wZ
  have vZ := (hV c.F).2.2.1 Z _ cZ mZ
  haveI : Fintype (MulAction.orbitRel.Quotient (Gal c.F) (X × X)) := Fintype.ofFinite _
  have vO : ∀ o : {o // o ≠ o₀}, IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch) := fun o => by
    obtain ⟨y, my⟩ := t11 _ _ (hoff o.1 o.2)
    exact (hV c.F).2.2.1 {y} _ (chf hI c _ (hoff o.1 o.2).1 ⟨o.1.out, MulAction.mem_orbit_self _⟩) my
  refine (hV c.F).2.1 (Option {o // o ≠ o₀}) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim (subgroupExtendByZero₃ (e * χ).ch * fun g => subgroupExtendByZero₃ χ.ch g⁻¹) fun o => subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch) _ ?_ ?_
  · rintro (_ | o)
    · exact vZ
    · exact vO o
  · intro g hg
    have hg' : g⁻¹ ∈ Gal c.F := inv_mem hg
    let g' : Gal c.F := ⟨g, hg⟩
    have i1 : subgroupExtendByZero₃ (e * χ).ch g = (e * χ).ch g' := subgroupExtendByZero_of_mem₂ _ hg
    have i2 : subgroupExtendByZero₃ χ.ch g⁻¹ = χ.ch g'⁻¹ := subgroupExtendByZero_of_mem₂ _ hg'
    have i3 : subgroupExtendByZero₃ e.ch g = e.ch g' := subgroupExtendByZero_of_mem₂ _ hg
    have i4 : ∀ o : {o // o ≠ o₀}, subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch g = (((e * χ).prod χ⁻¹).orb o.1.out).ch g' :=
      fun _ => subgroupExtendByZero_of_mem₂ _ hg
    have p1 := ((E.2 (Gal c.F) X (e * χ) g').2.2.2.2.2.1 X χ⁻¹).1
    have p2 := (E.2 (Gal c.F) X χ g').2.2.2.2.1
    have p3 := (E.2 (Gal c.F) (X × X) ((e * χ).prod χ⁻¹) g').2.2.2.1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_add_sum_subtype_ne _ o₀, hdiag, p1, p2] at p3
    rw [Fintype.sum_option]
    simp only [Option.elim, Pi.mul_apply, i1, i2, i3, i4, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Finset.sum_neg_distrib]
    rw [p3]
    ring
end CocycleAutomorphy
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (Mono VAg VirtualIrreducibleCuspidal PP RelativeGaloisSubgroup IsVirtuallyAutomorphic Fix)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise Matrix
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace CocycleAutomorphy
theorem fieldPair_property_of_configuration (Mo : Mono) (hV : VAg) (Vi : VirtualIrreducibleCuspidal) (c : Cfg) (t : TransitiveCocycleAutomorphy c) : PP c.F c.M := by
  intro n ρ fl irr cm
  have fl' := fl
  obtain ⟨N, fN, hN⟩ := fl'
  have fM : FiniteDimensional ℚ c.M := c.sol.2.1
  obtain ⟨nA, -⟩ := c.sol.2.2
  haveI : (RelativeGaloisSubgroup c.F c.M).Normal := nA
  haveI : (RelativeGaloisSubgroup c.F c.M).FiniteIndex := by
    have := gal_fi fM
    infer_instance
  have le1 : RelativeGaloisSubgroup c.F N ≤ ρ.ker := fun g hg => hN g (Subgroup.mem_subgroupOf.1 hg)
  haveI : (RelativeGaloisSubgroup c.F N).FiniteIndex := by
    have := gal_fi fN
    infer_instance
  have fk : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le le1
  obtain ⟨I, _, m, H, cc, h1, h2⟩ := Mo (Gal c.F) (RelativeGaloisSubgroup c.F c.M) n ρ fk
    (fun a ha b hb => cm a b (Subgroup.mem_subgroupOf.1 ha) (Subgroup.mem_subgroupOf.1 hb))
  obtain ⟨L, fL, nL, l1, l2⟩ := exists_normal_gal_le_gal fN fM
  have leM : c.M ≤ L := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) x hx
  have gL : GalOver c.F L := ⟨c.sol.1.trans leM, fun g _ h hh => nL.conj_mem h hh g⟩
  have hl : RelativeGaloisSubgroup c.F L ∈ c.sys.Lv := ⟨L, fL, gL, rfl⟩
  have le2 : RelativeGaloisSubgroup c.F L ≤ RelativeGaloisSubgroup c.F c.M ⊓ ρ.ker := fun g hg =>
    ⟨Subgroup.mem_subgroupOf.2 (l2 (Subgroup.mem_subgroupOf.1 hg)), hN g (l1 (Subgroup.mem_subgroupOf.1 hg))⟩
  have va : ∀ i, IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ (cc i).ch) := fun i => by
    have hi : (H i).FiniteIndex := Subgroup.finiteIndex_of_le (h1 i).1
    have fin : Finite (Gal c.F ⧸ H i) := Subgroup.finite_quotient_of_finiteIndex
    have fx : Fix (Gal c.F ⧸ H i) c.sys.A := fun a ha x => by
      induction x using QuotientGroup.induction_on with
      | H g =>
        show ((a * g : Gal c.F) : Gal c.F ⧸ H i) = g
        refine QuotientGroup.eq.2 ((h1 i).1 ?_)
        have := nA.conj_mem' a⁻¹ (inv_mem ha) g
        have e : (a * g)⁻¹ * g = g⁻¹ * a⁻¹ * g := by group
        rw [e]
        exact this
    exact t _ (cc i) ⟨fin, fx, _, hl, fun n' hn' x => (h1 i).2 n' (le2 hn') x⟩
      ⟨⟨QuotientGroup.mk 1⟩, fun x y => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Gal c.F) x y
        exact ⟨g, trivial, hg⟩⟩
  have vρ : IsVirtuallyAutomorphic c.F (WeilDeligneTheory.ch ρ) := (hV c.F).2.1 I m (fun i => subgroupExtendByZero₃ (cc i).ch) _ va fun g hg => by
    have := h2 ⟨g, hg⟩
    rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg]
    simp only [subgroupExtendByZero_of_mem₂ _ hg]
    exact this
  exact Vi c.F _ ⟨n, ρ, fl, irr, fun g => subgroupExtendByZero_of_mem₂ _ g.2⟩ vρ
end CocycleAutomorphy
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (Eig MtA MonomialRepresentationOfCocycle VAg MtE Mono VirtualIrreducibleCuspidal ArtinReciprocityForCharacters L6 L7 L8 L9)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.CocycleAutomorphy
export _root_.SolubleTowers.MarkedCocycles (aux_self)
end AdmissibleClasses.P.SO.CocycleAutomorphy
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem m12 (E : Eig) (hT : TPu) (hA : MtA) (hI : MonomialRepresentationOfCocycle) (hV : VAg) (hM : MtE) : CocycleAutomorphyStep := CocycleAutomorphy.m12 E hT hA hI hV hM
theorem m4 (Mo : Mono) (hV : VAg) (Vi : VirtualIrreducibleCuspidal) (Ar : ArtinReciprocityForCharacters) (hA : MtA) : M4 :=
  ⟨fun c t => CocycleAutomorphy.fieldPair_property_of_configuration Mo hV Vi c t, fun F _ => CocycleAutomorphy.aux_self Ar hA F⟩
theorem pAll : AxB → AxI → AxE → SystemPropertyOfUniqueness → SystemTensorProperty → L6 → L7 → L8 → L9 → M9 → TransitivePowerMatchingStep → CocycleMatchingStep → CocycleAutomorphyStep → M4 → TwF → SolubleInductionAllDegrees := by
  intro aB aI aE aP aT l6 l7 l8 l9 m9 m10 m11 m12 m4 tw n
  induction n with
  | zero => exact fun F M _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro F M _ _ tc sol lt
    rcases Nat.lt_or_ge (F.relfinrank M) n with h | h
    · exact ih F M tc sol h
    have hn : F.relfinrank M ≤ n := Nat.lt_succ_iff.1 lt
    by_cases e : F = M
    · subst e
      exact m4.2 F
    · obtain ⟨k₁, _, d, s, σ, η, dp, C, so, -⟩ := tw.2.2.1 F M sol e
      let c : Cfg := { F := F, M := M, F₁ := k₁, p := d, s := s, σ := σ, η := η, C := C, pp := dp, tc := tc, sol := sol, le := so.1 }
      have ax : ∀ c' : Cfg, c'.F.relfinrank c'.M ≤ n → c'.sys.Ax := fun c' h' => by
        obtain ⟨b, r, mk⟩ := aB c'
        obtain ⟨ex, uq, inv⟩ := aE n ih c' h'
        exact ⟨b, ex, uq, r, aP c' uq (aI n ih c' h'), inv, aT n ih c' h' ex, mk⟩
      have t9 : ∀ c' : Cfg, c'.F.relfinrank c'.M ≤ n → T9 c' := fun c' h' => by
        have a := ax c' h'
        exact m9 c' a (l9 _ _ a (l7 _ _ a (l6 _ _ a)) (l8 _ _ a))
      have t10 := m10 n fun c' h' => ⟨ax c' h', t9 c' h'⟩
      have t11 := m11 n fun c' h' => ⟨ax c' h', t10 c' h', aI n ih c' h'⟩
      exact m4.1 c (m12 c (ax c hn) (t11 c hn))
end SO
end
end
end AdmissibleClasses.P

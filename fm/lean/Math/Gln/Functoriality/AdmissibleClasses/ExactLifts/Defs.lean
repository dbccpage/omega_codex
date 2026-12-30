import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
structure A5 (k K L : Fld) where
  φ : Gal k →* alternatingGroup (Fin 5)
  sur : Function.Surjective φ
  c : alternatingGroup (Fin 5)
  orderFive : orderOf c = 5
  kK : k ≤ K
  KL : K ≤ L
  hL : ∀ g : Gal k, (g : G) ∈ Gal L ↔ φ g = 1
  hK : ∀ g : Gal k, (g : G) ∈ Gal K ↔ φ g ∈ Subgroup.zpowers c
theorem A5.kL {k K L : Fld} (X : A5 k K L) : k ≤ L := X.kK.trans X.KL
def ForAllAlternatingExtensions (P : ∀ (F K L : Fld) [NumberField F] [NumberField K] [NumberField L], A5 F K L → Prop) : Prop :=
  ∀ (F K L : Fld) [NumberField F] [NumberField K] [NumberField L] (X : A5 F K L), P F K L X
section
variable {k K : Fld} [NumberField k] [NumberField K] {m : ℕ}
def InC {u : AutomorphicTensorProduct.Pl k} (t : SimpleTraceFormula.SimpleSupercuspidalType u m) (a : Cl (ptV k u)) (l : ℂ) : Prop :=
  ∃ ρ : Rp (GLv (Fin m) u), ρ.Good ∧ t.In ρ l ∧ cl (x := ptV k u) ρ = a
def TyU (h : k ≤ K) (σ : Cusp K (Fin m)) (u : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u m) : Prop :=
  ∀ w e, IsSplitCompletionIso (incl h) u w e → ∃ l, InC t (pull e.toRingHom (localComponentClass σ w)) l
def Tame {x : Pt} (χ : Chr x) : Prop := Continuous χ ∧ ∀ a : x.Kˣ, ‖(a : x.K) - 1‖ < 1 → χ a = 1
def EqU {x : Pt} (χ χ' : Chr x) : Prop := ∀ a : x.Kˣ, ‖(a : x.K)‖ = 1 → χ a = χ' a
def HasPowerCharacterSupportsAt (h : k ≤ K) (σ : Cusp K (Fin m)) (v : AutomorphicTensorProduct.Pl k) (n : ℕ) : Prop :=
  ∃ (η : Chr (ptV k v)) (ι : {w // und h w = v} × Fin m ≃ Fin n) (μ : {w // und h w = v} → Fin m → Chr (ptV k v)),
    Tame η ∧ (∀ i : ℕ, 0 < i → i ≤ n + 1 → ¬ EqU (η ^ i) 1) ∧
    ∀ w, (∀ j, Continuous (μ w j) ∧ EqU (μ w j) (η ^ ((ι (w, j) : ℕ) + 1))) ∧
      supp (localComponentClass σ w.1) = Finset.univ.val.map fun j => ch (cN h w.1 (μ w j))
end
section
variable (k K L : Fld) [NumberField k] [NumberField K] [NumberField L]
def Two (n : ℕ) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (u v : AutomorphicTensorProduct.Pl k) : Prop := und (rationals_le k) u ≠ und (rationals_le k) v ∧
  ∀ x, x = u ∨ x = v → SplitIn (rationals_le L) (und (rationals_le k) x) ∧ und (rationals_le k) x ∉ Z ∧ (n + 2 : ℝ) < SymplecticTransfer.qv x
variable {k K L}
def TypedCuspidalWeakInduction (h : k ≤ K) (L : Fld) [NumberField L] (m : ℕ) (hm : 0 < m) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (R : Cusp K (Fin m) → Prop) : Prop :=
  ∀ (σ : Cusp K (Fin m)) (u v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u m), σ.Unitary → Two k L (12 * m) Z u v → TyU h σ u t → HasPowerCharacterSupportsAt h σ v (12 * m) → R σ →
    ∃ S : Cusp k (Fin (12 * m)), S.Unitary ∧ IsWeakAutomorphicInduction h {cf σ hm} {cf S (by omega)}
end
end AdmissibleClasses.E

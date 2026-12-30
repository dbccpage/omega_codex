import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.Towers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

abbrev UnitaryGroupProduct {s : ℕ} (n : Fin s → ℕ) : Type := ∀ i, unitaryGroup (Fin (n i)) ℂ
def traceRing {s : ℕ} (n : Fin s → ℕ) : Subring (UnitaryGroupProduct n → ℂ) := Subring.closure
  (⋃ i, {fun U => (U i).val.trace, fun U => conj (U i).val.trace, fun U => (U i).val.det, fun U => conj (U i).val.det})

section
variable {k : Type} [Field k] [NumberField k] {s m : ℕ} (f : Fin s → Form k)
def SatAt (v : Pl k) (U : UnitaryGroupProduct fun i => (f i).n) : Prop := ∀ i, Sat v (f i).φ (U i).val.charpoly.roots
def LiftAt (r : Param (UnitaryGroupProduct fun i => (f i).n) m) (Y : RealIsobaricSum k) (v : Pl k) : Prop := ∀ U, SatAt f v U → Y.HasIsobaricSatakeParameters v (r U).val.charpoly.roots
end

def Lifts (k : Type) [Field k] [NumberField k] : Prop := ∀ (s : ℕ) (f : Fin s → Form k), (∀ i, Eigen (f i)) →
  (∀ v, (∀ i, ∃ a, Sat v (f i).φ a) → ∃ U, SatAt f v U) ∧ ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m), ∃ Y : RealIsobaricSum k, Y.rank = m ∧ Y.Unitary ∧
    (∀ᶠ v in cofinite, LiftAt f r Y v) ∧ ((fun U => (r U).val.trace) ∈ traceRing _ → ∀ v, LiftAt f r Y v)

structure Frame3 : Type 1 extends Frame2 where
  repK : ∀ (E : Type) [Field E] [NumberField E] (α : Pl E → Multiset ℂ) (d : ℕ) (ρ : Param (level E).H d),
    (∀ᶠ v in cofinite, ∀ u, (level E).IsFrob v u → (ρ u).val.charpoly.roots = α v) → RepK E α

def EndLift : Prop := (Frame → Lifts ℚ) ∧ (Frame3 → Lifts GaussianRationalField ∧
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → Lifts K) ∧
  (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → Lifts K))

end GeneralLinearForms.LanglandsGroupStatements

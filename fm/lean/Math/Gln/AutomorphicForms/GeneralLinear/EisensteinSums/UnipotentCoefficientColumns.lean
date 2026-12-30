import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {R : Type} [CommRing R] {i l : ℕ}
def nuA (a : GL (Fin i) R) : GL (Fin (i + l)) R := (wb i l)⁻¹ * bl a 1 * wb i l
def eL (l : ℕ) {j : ℕ} (x : Fin j → R) : Fin (l + j) → R := fun r => if h : l ≤ r.val then x ⟨r.val - l, by omega⟩ else 0
def eU (p : ℕ) (x : Fin p → R) : Blk (i + l) l → R := fun P => if h : P.1.2.val = p then x ⟨P.1.1.val, by have := P.2; omega⟩ else 0
def lo (l : ℕ) {p : ℕ} (x : Fin p → R) : Fin p → R := fun r => if l ≤ r.val then x r else 0
def sh {p : ℕ} (hp : p ≤ i + l) (X : Blk (i + l) l → R) (x : Fin p → R) : Fin p → R := fun r => ∑ s : Fin p, blk X (Fin.castLE hp r) (Fin.castLE hp s) * x s
end
section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}
def PiU (c : k) (F : G k (i + l) → ℂ) (h : G k (i + l)) : ℂ := avg fun X : Blk (i + l) l → Ad k => F (uni X * h) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))
def EqU (c : k) (F : G k (i + l) → ℂ) : Prop := ∀ (X : Blk (i + l) l → Ad k) h, F (uni X * h) = psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))) * F h
end

def WeylConjugateBlockSwap : Prop := ∀ (R : Type) [CommRing R] (i l : ℕ), (∀ (a : GL (Fin i) R) (d : GL (Fin l) R), (wb i l)⁻¹ * bl a d * wb i l = nuA a * up (Nat.le_add_left l i) d) ∧
  ∀ (j : ℕ) (x : Fin j → R), j < i → (nuA (RankinSelbergDefinitions.col j x : GL (Fin i) R) : GL (Fin (i + l)) R) = RankinSelbergDefinitions.col (l + j) (eL l x)
def UnipotentColumnIdentities : Prop := ∀ (R : Type) [CommRing R] (i l p : ℕ) (hp : p ≤ i + l) (X : Blk (i + l) l → R) (x : Fin p → R), l ≤ p →
  (uni X * RankinSelbergDefinitions.col p x : GL (Fin (i + l)) R) = RankinSelbergDefinitions.col p x * uni (X + eU p (sh hp X x)) ∧ (RankinSelbergDefinitions.col p x : GL (Fin (i + l)) R) = uni (eU p x : Blk (i + l) l → R) * RankinSelbergDefinitions.col p (lo l x) ∧
  sup 0 (uni (X + eU p (sh hp X x)) : GL (Fin (i + l)) R) = sup 0 (uni X : GL (Fin (i + l)) R) ∧
  sup 0 (uni (eU p x : Blk (i + l) l → R) : GL (Fin (i + l)) R) = (if p = l ∧ p < i + l then lastEntry x else 0) ∧ ∀ Y : Blk (i + l) l → R, (uni (X + Y) : GL (Fin (i + l)) R) = uni X * uni Y
def UnipotentFixedCoefficientProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (Φ : G k n → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow 0 Φ → ∀ p,
  Continuous (co c p Φ) ∧ IsInvariantRationalUnipotentFromRow 0 (co c p Φ) ∧ ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → co c p Φ (y * g) = psi (algebraMap k _ c * sup p y) * co c p Φ g
def RadicalCoefficientEquivariant : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (F : G k (i + l) → ℂ), (Continuous F → IsInvariantRationalUnipotentFromRow 0 F → EqU c (PiU c F) ∧ Continuous (PiU c F)) ∧ (EqU c F → PiU c F = F)
def RadicalCoefficientCommutesSteps : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (F : G k (i + l) → ℂ) (p : ℕ), Continuous F → IsInvariantRationalUnipotentFromRow 0 F → l ≤ p → p < i + l → step c p (PiU c F) = PiU c (step c p F)
def FourierStepOnRadicalType : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (F : G k (i + l) → ℂ) (j : ℕ), Continuous F → EqU c F → j < i → 0 < l + j → ∀ h,
  step c (l + j) F h = avg fun x : Fin j → Ad k => F (RankinSelbergDefinitions.col (l + j) (eL l x) * h) * conj (psi (algebraMap k _ c * lastEntry x))

end GeneralLinearForms.EisensteinSums

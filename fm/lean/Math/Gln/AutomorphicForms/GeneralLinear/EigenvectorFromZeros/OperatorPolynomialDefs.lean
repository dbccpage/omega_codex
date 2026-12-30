import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeSeriesDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def pe {X : Type} {m : ℕ} (e : Fin m → (X → ℂ) → X → ℂ) (P : MvPolynomial (Fin m) ℂ) (F : X → ℂ) (g : X) : ℂ :=
  ∑ n ∈ P.support, P.coeff n * (List.finRange m).foldr (fun i G => (e i)^[n i] G) F g
def ElementaryShiftOnSequences {m : ℕ} (i : ℕ) (s : (Fin m → ℤ) → ℂ) (l : Fin m → ℤ) : ℂ :=
  if Antitone l then ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)), s fun j => l j - if j ∈ I then 1 else 0 else 0
def d0 {m : ℕ} (l : Fin m → ℤ) : ℂ := if l = 0 then 1 else 0
def firstCoordPowerSequence {m : ℕ} (α : ℂ) (l : Fin m → ℤ) : ℂ := if 0 ≤ l ∧ ∀ i, i.val ≠ 0 → l i = 0 then α ^ (∑ i, l i) else 0

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def pw (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin m → ℤ) : G k (m + 1) := uh (finitePlaceEmbedding v (dg fun i => ϖ ^ l i))
def sq [AdeleTopologyProperties k] (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (c : k) (F : G k (m + 1) → ℂ) (y : G k (m + 1)) (l : Fin m → ℤ) : ℂ :=
  co c 0 F (y * pw v ϖ l) * (√(q v) : ℂ) ^ (∑ i, ((m : ℤ) - 2 * i.val) * l i)
def K1 (v : Pl k) (M : (Ad k)ˣ) (x : GL (Fin (m + 1)) (v.adicCompletion k)) : Prop := x ∈ KO v (m + 1) ∧ ∀ b, ‖(x.val - 1) (Fin.last m) b‖ ≤ ‖pv v M.val‖
def IntegralLastRowIndicator (v : Pl k) (M : (Ad k)ˣ) (x : Mx (m + 1) (v.adicCompletion k)) : ℂ :=
  if (∀ a b, ‖x a b‖ ≤ 1) ∧ ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖ then 1 else 0
namespace Dat
variable (X : Dat k m)
def wi (Φ : G k (m + 1) → ℂ) : Dat k m := { X with Φ := Φ }
structure HeckePolynomialWhittakerData [AdeleTopologyProperties k] (c : k) (P : MvPolynomial (Fin m) ℂ) (Φ₀ : G k (m + 1) → ℂ) : Prop where
  un : IsUnramifiedCharacterOff c {X.v}ᶜ
  bas : (X.wi Φ₀).Bas
  van : (X.wi Φ₀).Van
  eq : X.Φ = pe (fun i : Fin m => ep X.v X.ϖ (i.val + 1)) P Φ₀
  z00 : ColumnMeansVanishOn c (CentreMirabolicLocus X.S) Φ₀
  w0 : ∀ y ∈ CentreMirabolicLocus X.S, gv X.v y = 1 → ∀ l, sq X.v X.ϖ c Φ₀ y l = d0 l * co c 0 Φ₀ y
  ne : ∃ y ∈ CentreMirabolicLocus X.S, gv X.v y = 1 ∧ co c 0 Φ₀ y ≠ 0
end Dat

end GeneralLinearForms.EigenvectorFromZeros

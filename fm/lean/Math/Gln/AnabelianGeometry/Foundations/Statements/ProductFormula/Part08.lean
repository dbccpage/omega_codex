import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part04
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
section
variable {p : ℕ} [Fact p.Prime] {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
def Ej {k : Type} (j : ℕ) (x y : WittVector p k) : Prop := ∀ i < j, x.coeff i = y.coeff i
def Wc (j : ℕ) (w : WittVector p K) (y : WittVector p (Cl K)) (ζ : (PadicAlgClosure₃ l)ˣ) (et : GK K →* (PadicAlgClosure₃ l)ˣ) : Prop := ζ ^ p ^ j = 1 ∧
  Ej j (WittVector.frobenius y - y) (WittVector.map (algebraMap K (Cl K)) w) ∧ ∀ g : GK K, ∃ n : ℕ, Ej j (WittVector.map (g : Cl K →+* Cl K) y - y) n ∧ et g = ζ ^ n
variable (p) in
def Vr (f : K) (x : B.HPlace ka K) (c : Cl K) : Prop := c ∈ kSet (K := K) p ∧ ∃ s : ClosureValuationSubring K, below s = x.1 ∧ s.valuation (algebraMap K _ f - c) < 1
def vs (D : B.HDiv ka K) (r : B.HPlace ka K → Cl K) : Multiset (Cl K) := ∑ x ∈ D.support, (D x).toNat • (Multiset.range x.deg).map fun i => r x ^ Nat.card ka ^ i
end
def W1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ j (w : WittVector p K) (ζ : (PadicAlgClosure₃ l)ˣ), ζ ^ p ^ j = 1 → ∃ y et, Wc j w y ζ et ∧ IsOpen (et.ker : Set (GK K))
def W2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (M : Finset (B.HPlace ka K)) (et : GK K →* (PadicAlgClosure₃ l)ˣ) j, IsOpen (et.ker : Set (GK K)) → (∀ g, et g ^ p ^ j = 1) →
  (∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → et i = 1) → ∃ (w : WittVector p K) (y : _) (ζ : _), Wc j w y ζ et ∧ ∀ x ∈ M, ∀ i, w.coeff i ∈ x.1
def W3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ j (w : WittVector p K) y (ζ : (PadicAlgClosure₃ l)ˣ) et (s : ClosureValuationSubring K), Wc j w y ζ et → (∀ i < j, w.coeff i ∈ below s) → (∀ g, InertAt g s → et g = 1) ∧
  ∀ g n (c : WittVector p (Cl K)), Fr p g s n → (∀ i < j, c.coeff i ∈ kSet (K := K) p ∧ s.valuation (algebraMap K _ (w.coeff i) - c.coeff i) < 1) →
    ∃ t : ℕ, Ej j (∑ k ∈ Finset.range n, WittVector.frobenius^[k] c) t ∧ et g = ζ ^ t
def W4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (n : ℕ) (A A' : Multiset k), (∀ i ≤ p ^ n, A.esymm i = A'.esymm i) →
  Ej (n + 1) (A.map (WittVector.teichmuller p)).sum (A'.map (WittVector.teichmuller p)).sum
def W5 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (f : K) (n : ℕ), ∃ N : ℕ, ∀ (a : K) (F : IntermediateField ka K) [FiniteDimensional F K], F = IntermediateField.adjoin ka {a} →
  (∀ v : B.HPlace ka K, f ∉ v.1 → FunctionFieldLFunctionRoots₂.Og v (a - 1) (N + 1)) → ∀ i ≤ n, (((Algebra.lmul F K f).charpoly.reverse.coeff i : F) : K) ∈ (algebraMap ka K).range
def W6 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (f a : K) (D : B.HDiv ka K) (r : B.HPlace ka K → Cl K) (F : IntermediateField ka K) [FiniteDimensional F K] (s : ClosureValuationSubring K), F = IntermediateField.adjoin ka {a} →
  B.IsDivOf ka K a D → (∀ x, 0 < D x → Vr p f x (r x)) → s.valuation (algebraMap K _ a) < 1 →
  ∀ i, s.valuation (algebraMap K _ (((Algebra.lmul F K f).charpoly.reverse.coeff i : F) : K) - (-1) ^ i * (vs D r).esymm i) < 1
def W7 : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (M T : Finset (B.HPlace ka K)) x j (ζ : (PadicAlgClosure₃ l)ˣ), M.Nonempty → Disjoint T M → x ∈ T → ζ ^ p ^ j = 1 → ∃ et : GK K →* (PadicAlgClosure₃ l)ˣ, IsOpen (et.ker : Set (GK K)) ∧
  (∀ g, et g ^ p ^ j = 1) ∧ (∀ g ∈ InertiaOff₂ {V | ∃ z ∈ M, z.1 = V}, et g = 1) ∧ ∀ z ∈ T, ∀ g, FunctionFieldLFunctionRoots.IsFrobeniusOverPlace z g → et g = if z = x then ζ else 1
def ProductFormulaDef1 : Prop := W1 → W3 → W7
def WTOf : Prop := W2 → W3 → W4 → W5 → W6 → W7 → PrimePowerCharacterReciprocity
def MuOf : Prop := W7 → HMu
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

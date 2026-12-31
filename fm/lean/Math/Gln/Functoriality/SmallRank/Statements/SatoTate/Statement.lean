import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg
section weights
abbrev Dominant (n : ℕ) := {l : Fin n → ℤ // Antitone l}
def gelfandTsetlinWeights : (n : ℕ) → (Fin n → ℤ) → Multiset (Fin n → ℤ)
  | 0, _ => {0}
  | n + 1, l => (Fintype.piFinset fun i : Fin n => Finset.Icc (l i.succ) (l i.castSucc)).val.bind fun m =>
      (gelfandTsetlinWeights n m).map fun w => Fin.snoc w (∑ i, l i - ∑ i, m i)
variable {n : ℕ}
def mon (x : Fin n → ℂ) (w : Fin n → ℤ) : ℂ := ∏ i, x i ^ w i
def eig (l : Dominant n) (x : Fin n → ℂ) : Multiset ℂ := (gelfandTsetlinWeights n l.1).map (mon x)
def LR (l k : Dominant n) (N : Multiset (Dominant n)) : Prop :=
  ((gelfandTsetlinWeights n l.1).bind fun w => (gelfandTsetlinWeights n k.1).map (w + ·)) = N.bind fun m => gelfandTsetlinWeights n m.1
def expo (n : ℕ) : ℕ := 2 * primorial (2 * n) * (n.choose (n / 2)).factorial
def IsClass (Φ : (Fin n → Circle) → ℂ) : Prop := Continuous Φ ∧ (∀ (s : Equiv.Perm (Fin n)) x, Φ (x ∘ s) = Φ x) ∧
  ∀ (c : Circle) x, Φ (fun i => c * x i) = Φ x
def weylIntegral (Φ : (Fin n → Circle) → ℂ) : ℂ := ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ *
  ∫ θ in Set.Icc (0 : Fin n → ℝ) fun _ => 2 * Real.pi, Φ (fun i => Circle.exp (θ i)) *
    ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(Circle.exp (θ i) : ℂ) - Circle.exp (θ j)‖ ^ 2 : ℝ) : ℂ)
end weights
section places
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def upperDens (A : Set (Pl F)) : ℝ≥0∞ := limsup
  (fun s : ℝ => (∑' v : A, ENNReal.ofReal (q v.1 ^ (-s))) / ENNReal.ofReal (Real.log (1 / (s - 1)))) (𝓝[>] 1)
def NatNull (A : Set (Pl F)) : Prop :=
  Tendsto (fun X : ℝ => ({v ∈ A | q v ≤ X}.ncard : ℝ) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 0)
variable (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ)
def Rel (β : Fin n → ℤ) : Set (Pl F) := {v | v ∉ S ∧ ∃ s : Equiv.Perm (Fin n), mon (t v ∘ s) β = 1}
def SatakeRelationsDensityZero : Prop := ∀ β : Fin n → ℤ, β ≠ 0 → ∑ i, β i = 0 → upperDens (Rel S t β) = 0
def ExceptionalPlaces : Set (Pl F) := {v | v ∉ S ∧ ∃ i j, i ≠ j ∧ (t v i / t v j) ^ expo n = 1}
def HaarEquidistributed : Prop := ∀ x : Pl F → Fin n → Circle, (∀ v ∉ S, ∀ i, t v i = x v i) → ∀ Φ, IsClass Φ →
  Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v | q v ≤ X}, Φ (x v)) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 (weylIntegral Φ))
def ST : Prop := (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) ∧ ∃ (P : Dominant n → Form F) (a : Dominant n → Pl F → Multiset ℂ),
  (∀ l, (P l).n = (gelfandTsetlinWeights n l.1).card ∧ ∀ v ∉ S, Sat v (P l).φ (a l v)) ∧
  (∀ l : Dominant n, (l.1 = fun i => if i.val = 0 then 1 else 0) → ∀ v ∉ S, a l v = Finset.univ.val.map (t v)) ∧
  (∀ l k, ∃ N, LR l k N ∧ ∀ v ∉ S, ((a l v).bind fun y => (a k v).map (y * ·)) = N.bind (a · v)) ∧
  (∀ v ∉ S, (∀ i j, IsOfFinOrder (t v i / t v j) → t v i / t v j = 1) → ∀ l, a l v = eig l (t v)) ∧
  (∀ v ∉ S, v ∉ ExceptionalPlaces S t → ∀ l, a l v = eig l (t v)) ∧ NatNull (ExceptionalPlaces S t) ∧ HaarEquidistributed S t
end places
def AllForms (P : ∀ (F : Type) [Field F] [NumberField F] (f : Form F), Finset (Pl F) → (Pl F → Fin f.n → ℂ) → Prop) :
    Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (f : Form F) (S : Finset (Pl F))
  (t : Pl F → Fin f.n → ℂ), 2 ≤ f.n → (∀ v ∉ S, Sat v f.φ (Finset.univ.val.map (t v))) → P F f S t
def TemperedSatoTateOfGeneric : Prop := AllForms fun _ _ _ f S t => SatakeRelationsDensityZero S t → f.Tempered ∧ ST S t
def Dichotomy : Prop := AllForms fun _ _ _ f S t =>
  (∃ β : Fin f.n → ℤ, β ≠ 0 ∧ ∑ i, β i = 0 ∧ 0 < upperDens (Rel S t β)) ∨ (f.Tempered ∧ ST S t)
def WeylCharacterFormula : Prop := ∀ (n : ℕ) (l : Dominant n) (x : Fin n → ℂ), (∀ i, x i ≠ 0) →
  (eig l x).sum * (Matrix.of fun i j : Fin n => x i ^ (n - 1 - j.val)).det =
    (Matrix.of fun i j : Fin n => x i ^ (l.1 j + (n - 1 - j.val : ℕ))).det
def LittlewoodRichardsonUnique : Prop := ∀ (n : ℕ) (l k : Dominant n) N N', LR l k N → LR l k N' → N = N'
def WeylOrthonormality : Prop := ∀ (n : ℕ) (l k : Dominant n),
  weylIntegral (fun x => (eig l fun i => x i).sum * star (eig k fun i => x i).sum) = if l = k then 1 else 0
def UpperDensityUnivOne : Prop := ∀ (F : Type) [Field F] [NumberField F], upperDens (Set.univ : Set (Pl F)) = 1
end SchurFunctorLifts

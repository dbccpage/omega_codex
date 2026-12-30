import Gln.Functoriality.SmallRank.Statements.SatoTate.Statement
open NumberField Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg
section
variable {r : ℕ} {n : Fin r → ℕ}
def exteriorTensorEigenvalues (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ) : Multiset ℂ :=
  (Multiset.pi Finset.univ.val fun i => eig (l i) (x i)).map fun c => ∏ i, c i (Finset.mem_univ i)
def IsProductClassFunction (Φ : (∀ i, Fin (n i) → Circle) → ℂ) : Prop := Continuous Φ ∧
  (∀ (s : ∀ i, Equiv.Perm (Fin (n i))) x, Φ (fun i => x i ∘ s i) = Φ x) ∧
  ∀ (c : Fin r → Circle) x, Φ (fun i j => c i * x i j) = Φ x
def productWeylIntegral (Φ : (∀ i, Fin (n i) → Circle) → ℂ) : ℂ := (∏ i, ((n i).factorial : ℂ) * (2 * Real.pi) ^ n i)⁻¹ *
  ∫ θ in Set.Icc (0 : ∀ i, Fin (n i) → ℝ) fun _ _ => 2 * Real.pi, Φ (fun i j => Circle.exp (θ i j)) *
    ((∏ i, ∏ j, ∏ k ∈ Finset.Ioi j, ‖(Circle.exp (θ i j) : ℂ) - Circle.exp (θ i k)‖ ^ 2 : ℝ) : ℂ)
variable {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (t : Pl F → ∀ i, Fin (n i) → ℂ)
def JointSatakeRelationsDensityZero : Prop := ∀ β : ∀ i, Fin (n i) → ℤ, β ≠ 0 → (∀ i, ∑ j, β i j = 0) →
  upperDens {v | v ∉ S ∧ ∃ s : ∀ i, Equiv.Perm (Fin (n i)), ∏ i, mon (t v i ∘ s i) (β i) = 1} = 0
def ExceptionalPlacesProduct : Set (Pl F) := {v | v ∉ S ∧ ∃ i j k, j ≠ k ∧ (t v i j / t v i k) ^ expo (∑ i, n i) = 1}
def HaarEquidistributedProduct : Prop := ∀ x : Pl F → ∀ i, Fin (n i) → Circle, (∀ v ∉ S, ∀ i j, t v i j = x v i j) → ∀ Φ, IsProductClassFunction Φ →
  Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v | q v ≤ X}, Φ (x v)) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 (productWeylIntegral Φ))
def SatoTateSeveralForms : Prop := (∀ v ∉ S, ∀ i j, ‖t v i j‖ = 1) ∧
  (∃ (P : (∀ i, Dominant (n i)) → Form F) (a : (∀ i, Dominant (n i)) → Pl F → Multiset ℂ),
    (∀ l, (P l).n = ∏ i, (gelfandTsetlinWeights (n i) (l i).1).card ∧ ∀ v ∉ S, Sat v (P l).φ (a l v)) ∧
    ∀ v ∉ S, v ∉ ExceptionalPlacesProduct S t → ∀ l, a l v = exteriorTensorEigenvalues l (t v)) ∧ NatNull (ExceptionalPlacesProduct S t) ∧ HaarEquidistributedProduct S t
end
def JointSatoTate : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (r : ℕ) (f : Fin r → Form F)
  (S : Finset (Pl F)) (t : Pl F → ∀ i, Fin (f i).n → ℂ), (∀ v ∉ S, ∀ i, Sat v (f i).φ (Finset.univ.val.map (t v i))) →
  JointSatakeRelationsDensityZero S t → (∀ i, (f i).Tempered) ∧ SatoTateSeveralForms S t
end SchurFunctorLifts

import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def Q1v : Prop := ForAllDualData fun p b _ K k L _ _ _ _ _ _ _ _ T c D => ∀ Y₀ (N₂ : ℕ), T.z ∉ Y₀ → ∃ (κ F : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : Field F) (_ : Algebra k κ) (_ : Algebra κ F) (_ : Algebra L F)
  (M : FrobeniusShiftedData k L κ F D.n T.m) (w : ValuationSubring κ), ∃ Y ⊇ Y₀, Algebra.trdeg k κ = 1 ∧ FrobeniusShiftedData.IsAdmissibleMovedData T c D M Y N₂ ∧ M.θ ∉ Set.range M.up ∧ (∀ f, vl M.θ (algebraMap L F f) ∈ w ↔ f ∈ D.z.1) ∧
    ∀ cl : κ → Prop, (cl = fun x => w.valuation x ^ p ^ b ≤ w.valuation (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K)))) → (∀ x, c.bl x ∈ Y → cl (vl (M.up x) M.r - 1)) ∧
    (∀ a i e, cl (M.A a i e - algebraMap k κ (D.A a i e))) ∧ cl (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K) * M.r / (FrobeniusShiftedData.j (L := L) (T.pi T.z : K) - algebraMap κ F (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K))))) - 1) ∧
    ∀ l, cl (vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F D.g₀ * (M.r - 1))) ∧ ∀ a i, cl (vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F D.g₀ * (M.r * M.Γ a i - algebraMap L F (D.Γ a i))))
section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
def IsConstantReduction (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L) : Prop := u.comap (algebraMap κ F) = w ∧ IsLocalHom rd ∧
  (∀ f : L, ∃ h : algebraMap L F f ∈ u, rd ⟨_, h⟩ = f) ∧ (∀ f : F, ∃ a : κ, u.valuation f = u.valuation (algebraMap κ F a)) ∧ (∀ x f, f ∈ (rp x).1 → algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w) ∧
  (∀ f : u, rd f ≠ 0 → dvF k (rd f) = Finsupp.mapDomain rp (dvF κ (f : F))) ∧
  ∀ (f : u) y, (∀ x, rp x = y → (f : F) ∈ x.1) → rd f ∈ y.1 ∧ ∀ x, rp x = y → w.valuation (vl x (f : F) - algebraMap k κ (vl y (rd f))) < 1
end
def ForAllConstantFieldExtensions (P : ∀ (k L κ F : Type) [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], Prop) : Prop := ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L]
  [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], B.IsFunField k L → B.IsFunField κ F → Algebra.trdeg k κ = 1 →
  (∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) → Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ →
  (∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F)) → P k L κ F
def ConstantReductionExists₂ : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => (∀ w : ValuationSubring κ, w ≠ ⊤ → (∀ a, algebraMap k κ a ∈ w) → ∃ u rd rp, IsConstantReduction (k := k) (L := L) (F := F) w u rd rp) ∧
  ∀ f : F, f ≠ 0 → ∃ S : Finset κ, 0 ∉ S ∧ ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → (∀ a ∈ S, w.valuation a = 1) → u.valuation f = 1
def GenericConstantReduction : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ E : B.HDiv κ F, ∃ S : Finset κ, 0 ∉ S ∧ ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → (∀ a ∈ S, w.valuation a = 1) →
  Module.finrank k (B.LSp (Finsupp.mapDomain rp E : B.HDiv k L)) = Module.finrank κ (B.LSp E)
def ReductionLevelClassProperty : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L) (ϖ : κ) (f : B.HPlace k L → u) (G : F), IsConstantReduction (k := k) (L := L) w u rd rp → w.valuation ϖ < 1 → (Function.support f).Finite → G ≠ 0 →
  (∀ x, dvF κ G x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x) → ∃ (a : κ) (h : u), algebraMap κ F a * G = 1 + algebraMap κ F ϖ * h ∧ (ϖ ≠ 0 → ∀ y, rd (f y) - rd h ∈ y.1)
def J1 : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∃ P : Polynomial ℤ, P.eval 1 = Nat.card (B.PicardZero ka K) ∧ ∀ E E' : B.HDiv k L, E.deg = 0 →
  (∀ x, E' x = P.sum fun i a => a * (Nat.card ka : ℤ) ^ i * E (c.fr^[i] x)) → E' ∈ B.Prin k L
def FunctionFieldPlaceStatement : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] g K0 om (t : L) (z : B.HPlace k L), B.IsFunField k L → WeilDifferentialData k L g K0 om → B.IsUnif z t → K0 z = 0 →
  ∃ (w : L) (Y : Finset (B.HPlace k L)), w ≠ 0 ∧ z ∉ Y ∧ ∀ x ∉ Y, dvF k w x = 0 ∧ t ∈ x.1 ∧ om (Pi.single x (t - algebraMap k L (vl x t))⁻¹) = vl x w
def SubspaceValuationAtPlace : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (g : ℤ) (z : B.HPlace k L) (E : B.HDiv k L) (U : Submodule k L) (n : ℕ), B.IsFunField k L → B.IsGenus k L g →
  E z = 0 → U ≤ B.LSp E → Module.finrank k (B.LSp E) ≤ Module.finrank k U + n → ({i : ℕ | (i : ℤ) ≤ E.deg ∧ ∀ f ∈ U, f ≠ 0 → dvF k f z ≠ i}.ncard : ℤ) ≤ n + g
def IntegerSequenceExistsOfBound : Prop := ∀ (q b r J : ℕ) (x : ℕ → ℕ), b < q → 1 ≤ r → (∀ l, x l + q + r ≤ b * q) → (2 * b + 2) * q ^ (r - 1) ≤ J → ∃ (y : ℕ → ℕ) (i : ℕ), (∀ l, y l < q) ∧
  i ≤ J / q ^ (r - 1) ∧ J / q ^ (r - 1) ≤ i + 2 * b + 1 ∧ J = (i + 1) * q ^ (r - 1) + ∑ l ∈ Finset.Icc 2 r, (x l + y l + l) * q ^ (r - l)
def GenericityOfReduction : Prop := ConstantReductionExists₂ → GenericConstantReduction
def ValuationReductionFirst : Prop := ConstantReductionExists₂ → GenericConstantReduction → J1
def ValuationReductionSecond : Prop := ConstantReductionExists₂ → GenericConstantReduction → ReductionLevelClassProperty → J1 → FunctionFieldPlaceStatement → Q1v
def ReciprocityExtensionOfGenericity : Prop := ConstantReductionExists₂ → GenericConstantReduction → ReciprocityOverBaseField → ReciprocityOverExtensionField
def ShiftedDegreeSecondOfValuationReduction : Prop := ReciprocityOverExtensionField → Q1v → ShiftedDegreeSecondProperty
def ValuationReductionThird : Prop := CzE → G0 → PW → SubspaceValuationAtPlace → IntegerSequenceExistsOfBound → ShiftedDegreeThirdProperty

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

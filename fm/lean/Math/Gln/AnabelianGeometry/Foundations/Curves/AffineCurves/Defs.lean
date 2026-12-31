import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)
structure Cv (K : Type) [Field K] where
  F : IntermediateField K (HE.Cl K)
  S : Set (ValuationSubring F)
abbrev Cv.G (X : Cv K) : Subgroup (HE.GK K) := X.F.fixingSubgroup
abbrev Cv.I (X : Cv K) : Type := {v : ValuationSubring X.F // v ≠ ⊤ ∧ v ∉ X.S}
def Cv.IsAdmissibleCurve (X : Cv K) (p a : ℕ) : Prop := FiniteDimensional K X.F ∧ X.S.Finite ∧ 1 ≤ a ∧ (∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a = c) ∧
  (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard
def GeometricProLKernelSet (X : Cv K) : Set (HE.GK K) := {g | ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → U ≤ X.G → (∀ h ∈ X.G, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
  (∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → i ∈ U) → (∀ h ∈ HE.barPart (K := K) p X.G, ∃ e : ℕ, h ^ l ^ e ∈ U) → g ∈ U}
def Cor (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) : Prop := IsClosed (C : Set (HE.GK K × HE.GK K)) ∧ (∀ g, g ∈ X.G ↔ ∃ g', (g, g') ∈ C) ∧
  (∀ q ∈ C, q.2 ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, q.1 c = q.2 c) ∧ IsOpen {g' : HE.GK K | ∃ g, (g, g') ∈ C} ∧
  (∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ GeometricProLKernelSet p l Y) ∧ ∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C
def AreDegreesAndFrobeniusElements (X : Cv K) (a : ℕ) (dg : X.I → ℕ) (g : X.I → X.G) : Prop := ∀ v : X.I, Nat.card (IsLocalRing.ResidueField v.1) = p ^ (a * dg v) ∧
  ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap X.F (HE.Cl K)) = v.1 ∧ HE.Fr p (g v).1 w (a * dg v)
def ForallGlobalFunctionField (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p], Prop) : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K → P p l K
def FrobeniusElementsExist₃ : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → (∃ dg g, AreDegreesAndFrobeniusElements p X a dg g) ∧ (∀ dg g, AreDegreesAndFrobeniusElements p X a dg g → Adm dg) ∧
  ∀ U : Set (HE.GK K), IsOpen U → (∃ g ∈ U, g ∈ X.G) → ∃ g ∈ U, g ∈ X.G ∧ ∃ w n, Gd X.F X.S w ∧ HE.Fr p g w n
variable [Fact l.Prime]
def Rp (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : Prop :=
  (∀ i k, Continuous fun g => (W g).val i k) ∧ (∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (W g).val i k ∈ L) ∧
  ∀ g : X.G, g.1 ∈ GeometricProLKernelSet p l X → W g = 1
def IsLSeriesOfRepresentation (X : Cv K) (a : ℕ) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (Λ : PowerSeries (EllAdicAlgClosure l)) : Prop :=
  ∀ dg g, AreDegreesAndFrobeniusElements p X a dg g → HasLogDerivativePowerSums Λ fun n => ∑ᶠ v ∈ {v : X.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * (W (g v) ^ (n / dg v)).val.trace
def PP (X : Cv K) (a : ℕ) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (P : Polynomial (EllAdicAlgClosure l)) : Prop :=
  ∃ (Λ : PowerSeries (EllAdicAlgClosure l)) (ε : Multiset (EllAdicAlgClosure l)), IsLSeriesOfRepresentation p l X a W Λ ∧ Λ * (ε.map fun e => 1 - PowerSeries.C ((p : EllAdicAlgClosure l) ^ a * e) * PowerSeries.X).prod = P ∧
    ∀ e ∈ ε, ∀ w (g : X.G) (n : ℕ), Gd X.F X.S w → HE.Fr p g.1 w (a * n) → (W g).val.charpoly.IsRoot (e ^ n)
def DivisibilityAlongTwoMaps : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Z X Y : Cv K) (a : ℕ) C' C, Z.IsAdmissibleCurve p a → X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l Z X C' → Cor p l X Y C →
  ∀ (m : Type) [Fintype m] [DecidableEq m] (WZ : Z.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (WX : X.G →* _) (WY : Y.G →* _), Rp p l Y WY →
    (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → WX g = WY g') → (∀ (g : Z.G) (g' : X.G), (g.1, g'.1) ∈ C' → WZ g = WX g') →
    ∃ PZ PX PY, PP p l Z a WZ PZ ∧ PP p l X a WX PX ∧ PP p l Y a WY PY ∧ PY ∣ PX ∧ PX ∣ PZ
def CorrespondenceConstructions : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => (∀ Z X : Cv K, FiniteDimensional K Z.F → X.F ≤ Z.F → (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) →
    ∃ C, Cor p l Z X C ∧ ∀ g ∈ Z.G, (g, g) ∈ C) ∧ ∀ (X Y : Cv K) C, FiniteDimensional K X.F → X.S.Finite → Cor p l X Y C →
  (∀ (m : Type) [Fintype m] [DecidableEq m] (W : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l Y W →
    ∃ V : X.G →* _, Rp p l X V ∧ ∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → V g = W g') ∧
  ∀ Y' : Cv K, FiniteDimensional K Y'.F → Y.F ≤ Y'.F → GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' → ∃ (X' : Cv K) (C' : _), FiniteDimensional K X'.F ∧ X.F ≤ X'.F ∧ X'.S.Finite ∧
    Cor p l X' Y' C' ∧ (∀ q ∈ C, q.2 ∈ Y'.G → q ∈ C') ∧ (∀ g ∈ X'.G, ∃ g' ∈ Y'.G, (g, g') ∈ C) ∧
    ∀ w, w ≠ ⊤ → ¬ Gd X'.F X'.S w → ∃ i ∈ X'.G, HE.InertAt i w ∧ (i, (1 : HE.GK K)) ∉ C'
def H6 : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  (∀ w i, w ≠ ⊤ → i ∈ X.G → HE.InertAt i w → (i, (1 : HE.GK K)) ∉ C → ∃ w', w' ≠ ⊤ ∧ ¬ Gd Y.F Y.S w' ∧ ∀ g ∈ X.G, HE.act g w = w →
    ∃ g', (g, g') ∈ C ∧ HE.act g' w' = w') ∧ (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard ∧
  ∀ w', w' ≠ ⊤ → ¬ Gd Y.F Y.S w' → ∃ w i i' h, w ≠ ⊤ ∧ h ∈ Y.G ∧ HE.InertAt i w ∧ HE.InertAt i' (HE.act h w') ∧ (i, i') ∈ C ∧ i' ∉ GeometricProLKernelSet p l Y
def H7 : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ) dg g, X.IsAdmissibleCurve p a → AreDegreesAndFrobeniusElements p X a dg g → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (π T₀ : O)
  (ω : X.G →* Oˣ) (N : ℕ), (∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0) → IsOpen (ω.ker : Set X.G) → 1 ≤ N → (∀ h, ω h ^ N = 1) → T₀ ^ N = 1 →
  (∀ w, w ≠ ⊤ → (Gd X.F X.S w ↔ ∀ i : X.G, HE.InertAt i.1 w → ω i = 1)) → (∀ j : ℕ, Nat.Coprime j N → Rst π (EulerProductSeries dg fun v => (ω (g v) : O) ^ j)) →
  ¬ IsAdicZeroOfSeries π (EulerProductSeries dg fun v => (ω (g v) : O)) T₀
def CharactersGeometricallyFinite : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (χ : X.G →* Matrix.GeneralLinearGroup Unit (EllAdicAlgClosure l)), FiniteDimensional K X.F → X.S.Finite →
  Rp p l X χ → ∃ e : ℕ, ∀ g : X.G, g.1 ∈ HE.barPart (K := K) p ⊤ → χ g ^ l ^ e = 1
def MoreConstantsStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ (∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a₀ = c) ∧
  ∀ a : ℕ, 1 ≤ a → a₀ ∣ a → ∃ X' : Cv K, X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧ (∀ w, Gd X'.F X'.S w ↔ Gd X.F X.S w) ∧ GeometricProLKernelSet p l X' = GeometricProLKernelSet p l X ∧
    (X.S.Finite → (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard → X'.IsAdmissibleCurve p a)
def CuspCoinvariantsGiveZero : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ), Y.IsAdmissibleCurve p a → ∀ (m : Type) [Fintype m] [DecidableEq m]
  (W : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (w : ValuationSubring (HE.Cl K)) (g : Y.G) (v : m → EllAdicAlgClosure l) (α : EllAdicAlgClosure l), Rp p l Y W → ¬ Gd Y.F Y.S w →
  HE.Fr p g.1 w a → v ≠ 0 → (∀ i : Y.G, HE.InertAt i.1 w → Matrix.vecMul v (W i).val = v) → Matrix.vecMul v (W g).val = α • v →
  ∃ (Λ : PowerSeries (EllAdicAlgClosure l)) (ε : Multiset (EllAdicAlgClosure l)) (P : Polynomial (EllAdicAlgClosure l)), IsLSeriesOfRepresentation p l Y a W Λ ∧ (∀ e ∈ ε, (W g).val.charpoly.IsRoot e) ∧
    Λ * (ε.map fun e => 1 - PowerSeries.C ((p : EllAdicAlgClosure l) ^ a * e) * PowerSeries.X).prod = (1 - PowerSeries.C α * PowerSeries.X) * (P : PowerSeries (EllAdicAlgClosure l))
def CuspRamifiedFiniteCharacter : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (T : Finset Y.G), Y.IsAdmissibleCurve p a → (∀ i ∈ T, i.1 ∉ GeometricProLKernelSet p l Y ∧ ∃ w, HE.InertAt i.1 w ∧ w ≠ ⊤) →
  ∃ (a' e : ℕ) (f : HE.Cl K), 1 ≤ a' ∧ l ^ e ∣ p ^ a' - 1 ∧ f ≠ 0 ∧ f ^ l ^ e ∈ SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a' ∧ (∀ g ∈ GeometricProLKernelSet p l Y, g f = f) ∧ ∀ i ∈ T, i.1 f ≠ f
def SymmetricPowerMatrixExists : Prop := ∀ (s : ℕ) (k : Fin s → ℕ), ∃ M : Matrix (∀ i, Fin (k i + 1)) (∀ i, Fin (k i + 1)) (MvPolynomial (Fin s × Fin 2 × Fin 2) ℤ),
  ∀ (R : Type) [CommRing R], let ev := fun B : Fin s → Matrix (Fin 2) (Fin 2) R => M.map (MvPolynomial.aeval fun q => B q.1 q.2.1 q.2.2)
    ev 1 = 1 ∧ (∀ B B', ev (B * B') = ev B * ev B') ∧ (IsDomain R → ∀ B (α β : Fin s → R), (∀ i, (B i).trace = α i + β i ∧ (B i).det = α i * β i) →
      (ev B).charpoly = ∏ j : (∀ i, Fin (k i + 1)), (Polynomial.X - Polynomial.C (∏ i, α i ^ (k i - j i) * β i ^ (j i : ℕ)))) ∧
    (∀ B (I : Ideal R), (∀ i u, B i u 1 ∈ I) → ∀ j j', ev B j j' ∈ I ^ ∑ i, (j' i : ℕ)) ∧
    ∀ B, (∀ i, B i 0 1 = 0) → ∀ j', ev B 0 j' = if j' = 0 then ∏ i, B i 0 0 ^ k i else 0
def IsNonconstantExceptionalUnit (Y : Cv K) (y : HE.Cl K) : Prop := y ∈ Y.F ∧ y ∉ HE.kSet (K := K) p ∧ ∀ w, Gd Y.F Y.S w → w.valuation y = 1 ∧ w.valuation (y - 1) = 1
def Rx (Y : Cv K) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N x₁ x₂ : ℕ) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop := Rp p l Y ρ ∧
  ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 →
    (ρ g).val.trace = -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, θ (z ^ x₁ * ((z - 1) / (z - y₀)) ^ x₂) ^ ((p ^ n - 1) / N) ∧
    (ρ g).val.det = (p : EllAdicAlgClosure l) ^ n * θ (y₀ ^ x₁ / y₀ ^ x₂) ^ ((p ^ n - 1) / N)
def R1 : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) y (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ →
  l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ → ∃ ρ, Rx p l Y y θ (l ^ b) x₁ x₂ ρ


end AffineCurveCorrespondences
end G
end PadicSections

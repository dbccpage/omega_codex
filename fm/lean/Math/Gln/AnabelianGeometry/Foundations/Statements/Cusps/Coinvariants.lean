import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.Statements.Cusps.DiagonalRescaling

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums StableImageTrace Pointwise

def ForallPsiSemilinearData (P : ∀ (R : Type) [CommRing R] (p f : ℕ) (Y : Finset R) [NeZero (p ^ f)] (_ : PsiSemilinearData.Dat (A0 R Y) (p ^ f)), Prop) : Prop := ∀ (R : Type) [CommRing R] (p f κ : ℕ)
  (Y : Finset R) [NeZero (p ^ f)] (D : PsiSemilinearData.Dat (A0 R Y) (p ^ f)), p.Prime → 1 ≤ f → (p : R) ^ κ = 0 → (∀ c ∈ Y, c ^ p ^ f = c) → D.y = yA R Y →
  D.si (yA R Y) = yA R Y ^ p ^ f → (∀ r : R, D.si (algebraMap (Polynomial R) _ (Polynomial.C r)) = algebraMap (Polynomial R) _ (Polynomial.C r)) → P R p f Y D
def TorsionRingFrobeniusExistence : Prop := ∀ (R : Type) [CommRing R] (p f κ : ℕ) (Y : Finset R), p.Prime → 1 ≤ f → (p : R) ^ κ = 0 → (∀ c ∈ Y, c ^ p ^ f = c) →
  ∃ D : PsiSemilinearData.Dat (A0 R Y) (p ^ f), D.y = yA R Y ∧ D.si (yA R Y) = yA R Y ^ p ^ f ∧
    ∀ r : R, D.si (algebraMap (Polynomial R) _ (Polynomial.C r)) = algebraMap (Polynomial R) _ (Polynomial.C r)
def PsiPoleFiltrationBound : Prop := ForallPsiSemilinearData fun R _ p f Y _ D => ∀ N, ∀ x ∈ PoleOrderFiltrationStep R Y N, PsiSemilinearData.psi D x ∈ ⨆ i : ℕ, (p : R) ^ i • PoleOrderFiltrationStep R Y (N / p ^ f + 1 + i)
def PoleFiltrationMultiplicative : Prop := ∀ (R : Type) [CommRing R] (Y : Finset R), (∀ N N', ∀ x ∈ PoleOrderFiltrationStep R Y N, ∀ z ∈ PoleOrderFiltrationStep R Y N', x * z ∈ PoleOrderFiltrationStep R Y (N + N')) ∧
  ∃ e : Module.Basis ℕ R (A0 R Y), ∀ N, PoleOrderFiltrationStep R Y N = Submodule.span R (e '' Set.Iic (N * (Y.card + 2)))
def HasWeightedEntryDivisibility {R J : Type} [CommRing R] (π : R) (wt : J → ℕ) (Q d D : ℕ) {N : ℕ} (M : Matrix (J × Fin N) (J × Fin N) R) : Prop :=
  ∀ u v, ∃ c : ℕ, π ^ c ∣ M u v ∧ wt u.1 ≤ c ∧ Q * ((u.2 : ℕ) / d) ≤ (v.2 : ℕ) / d + D * (c + 1)
def WeightedMatrixBound : Prop := ∀ e Q d D r s : ℕ, 2 ≤ Q → 1 ≤ d → ∃ i₁ : ℕ, ∀ (R J : Type) [CommRing R] [Fintype J] [DecidableEq J] (π : R) (wt : J → ℕ) (N : ℕ)
  (M : Matrix (J × Fin N) (J × Fin N) R), (∀ t, {j | wt j ≤ t}.ncard ≤ r * (t + 1) ^ s) → HasWeightedEntryDivisibility π wt Q d D M → ∀ n, π ^ (e * (n - i₁)) ∣ M.charpolyRev.coeff n
open Classical in
def WeightedMatrixPsiLemma : Prop := ForallPsiSemilinearData fun R _ p f Y _ _ => ∀ (π : R) (κ C : ℕ) (J : Type) [Fintype J] (wt : J → ℕ) (B : Matrix J J (A0 R Y)), π ∣ (p : R) → π ^ κ = 0 →
  (∀ j j', B j j' ∈ ⨆ c : ℕ, ⨆ _ : wt j' ≤ c, π ^ c • PoleOrderFiltrationStep R Y (C * (c + 2))) → ∃ (N : ℕ) (M : Matrix (J × Fin N) (J × Fin N) R),
    HasWeightedEntryDivisibility π wt (p ^ f) (Y.card + 2) (2 * C + p ^ f + 1) M ∧ ∀ (n : ℕ) (μ : Finset R) (ev : R → (A0 R Y →+* R)), 1 ≤ n → Y ⊆ μ → μ.card = p ^ (f * n) - 1 →
      (∀ z ∈ μ, z ^ (p ^ (f * n) - 1) = 1 ∧ z ^ p ^ f ∈ μ) → (∀ z ∈ μ, ∀ z' ∈ μ, z ≠ z' → IsUnit (z - z')) →
      (∀ i : ℕ, ∑ z ∈ μ, z ^ i = if (p ^ (f * n) - 1) ∣ i then ((p ^ (f * n) - 1 : ℕ) : R) else 0) →
      (∀ z ∈ μ \ Y, ev z (yA R Y) = z ∧ ∀ r : R, ev z (algebraMap (Polynomial R) _ (Polynomial.C r)) = r) →
      ((p ^ (f * n) - 1 : ℕ) : R) * (M ^ n).trace = ∑ z ∈ μ \ Y, (((List.range n).map fun i => B.map (ev (z ^ p ^ (f * i)))).prod).trace
def WeightedMatrixBoundOfRescaling : Prop := DiagonalRescalingModIdealPowers → RescaledExponentLowerBound → WeightedMatrixBound
def WeightedMatrixPsiReduction : Prop := LocalizedRingTraceFormula → TorsionRingFrobeniusExistence → PsiPoleFiltrationBound → PoleFiltrationMultiplicative → WeightedMatrixPsiLemma
def WeightedMatrixFinalReduction : Prop := W1 → LogDerivativeLaws → TorsionRingFrobeniusExistence → PoleFiltrationMultiplicative → WeightedMatrixBound → WeightedMatrixPsiLemma → WittFrameBasisStatement
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def HMd (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (E : Polynomial ℤ) (_ _ r : ℕ) (_ : Cv K) (_ : HE.Cl K) (A : FrobeniusPsiRing) (_ : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
    (_ : Finset (kF (K := K) p)) (_ : Fin r → A.Γ), Prop) : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ E (a C r : ℕ) (Z : Cv K) y A ι Y (m : Fin r → A.Γ), Eis p E → Z.IsAdmissibleCurve p a →
  IsPBasis₂ p Z.F.toSubfield y → IsWittFrame p E Z.F.toSubfield y a A ι → IsFiniteEtaleModel p E a ι y Y C m → (∀ w, Gd Z.F Z.S w ↔ Off p y Y w) → P p K E a C r Z y A ι Y m
def ModelProductsUniformConstant : Prop := HMd fun p _ _ _ _ E a C r _ y A ι Y m => (∃ C' : ℕ, ∀ (n : ℕ) (β : Fin n → Fin r → A.Γ) (t : Fin r), (∀ i u, IsOverconvergentRational p E a ι y Y C (β i u)) →
    ∃ c : Fin r → A.Γ, (∀ u, IsOverconvergentRational p E a ι y Y C' (c u) ∧ A.π ^ n ∣ c u) ∧ (∏ i, (A.π * ∑ u, β i u * m u)) * m t = ∑ u, c u * A.φ (m u)) ∧
  ∀ C', (∀ x x' (n : ℤ), IsOverconvergentRational p E a ι y Y C' x → IsOverconvergentRational p E a ι y Y C' x' → IsOverconvergentRational p E a ι y Y C' (x + n * x')) ∧ ∀ x z, IsOverconvergentRational p E a ι y Y C' x → z ≠ 0 → z ∉ Y → ∃! v, IsWittValueOver p E ι y x z v
def EtaleModelFibre : Prop := HMd fun p _ K _ _ E a _ r Z y A ι Y m => ∀ (C' : ℕ) (J : Type) [Fintype J] [DecidableEq J] (G : Matrix J J A.Γ) (B : Matrix (J × Fin r) (J × Fin r) A.Γ) (Bz : kF (K := K) p → Matrix (J × Fin r) (J × Fin r) (RamifiedWittVector p E (kF (K := K) p)))
  (σ : Z.G → RamifiedWittVector p E (kF (K := K) p)) dg g, (∀ j j' t, G j j' * m t = ∑ u, B (j, t) (j', u) * A.φ (m u)) → (∀ u v, IsOverconvergentRational p E a ι y Y C' (B u v) ∧
    ∀ z, z ≠ 0 → z ∉ Y → IsWittValueOver p E ι y (B u v) z (Bz z u v)) → (∀ (w : ValuationSubring (HE.Cl K)) (Gw : Matrix J J (RamifiedWittVector p E w)) (rs : w →+* kF (K := K) p) (h : Z.G) n, Off p y Y w →
      Gw.map (wm p E w.subtype) = G.map ι → (∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) → HE.Fr p h.1 w (a * n) →
      (((List.range n).map fun i => Gw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).trace = σ h) → AreDegreesAndFrobeniusElements p Z a dg g → ∀ n, 1 ≤ n →
    ∑ᶠ v ∈ {v : Z.I | dg v ∣ n}, (dg v : RamifiedWittVector p E _) * σ (g v ^ (n / dg v)) =
      ∑ᶠ z ∈ {z : kF (K := K) p | z ^ (p ^ (a * n) - 1) = 1 ∧ z ∉ Y}, (((List.range n).map fun i => (Bz z).map (fr p E _ (a * i))).prod).trace
def WittFrameFamilyReduction : Prop := SymmetricPowerMatrixExists → W4 → ModelProductsUniformConstant → EtaleModelFibre → WittFrameFamilyStatement
def RepresentationPairsAtPoint : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X Y : Cv K) C (a a₁ e : ℕ) (V : Fin 2 → (X.G →* G2 l)) (ρ : Fin 2 → (Y.G →* G2 l)) τX τY E Fd em
  (U : Fin 2 → (X.G →* (RamifiedWittVector p E (kF (K := K) p))ˣ)), X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C → Eis p E → IsEmbeddingOverResidueMap p l E a₁ 𝒪 r₀ Fd em → a₁ ∣ a → IsOpenKernelTowerCharacter p l 𝒪 θ X Fd V τX →
  IsOpenKernelTowerCharacter p l 𝒪 θ Y Fd ρ τY → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → τX g = τY g' ∧ ∀ i, V i g = ρ i g') → (od p l 𝒪 X fun i => tr l (V i)).S.Finite →
  (od p l 𝒪 Y fun i => tr l (ρ i)).S.Finite → (∀ i, IsUnitRootCharacter p l 𝒪 E em X (tr l (V i)) (dt l (V i)) (U i) ∧ ∀ g, fr p E (kF (K := K) p) a (U i g : RamifiedWittVector p E (kF (K := K) p)) = (U i g : RamifiedWittVector p E (kF (K := K) p))) → (∀ g, τX g ^ l ^ e = 1) →
  (∀ w, w ≠ ⊤ → ¬ Gd X.F X.S w → ∃ i : X.G, HE.InertAt i.1 w ∧ τX i ≠ 1) → (∃ w g, Gd Y.F Y.S w ∧ g ∈ Y.G ∧ HE.Fr p g w a ∧ 𝒪.valuation (tr l (ρ 0) g) < 1) →
  (∀ w g n, Gd Y.F Y.S w → g ∈ Y.G → HE.Fr p g w n → 𝒪.valuation (tr l (ρ 0) g) = 1 → fr p E _ 1 (em (tr l (ρ 0) g)) = em (tr l (ρ 1) g) ∧
    fr p E _ 1 (em (dt l (ρ 0) g)) = em (dt l (ρ 1) g)) → ∃ (w : _) (N : ℕ), Gd X.F X.S w ∧ 1 ≤ N ∧ (∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧
      (𝒪.valuation (tr l (V 0) g) ≠ 1 ∨ 𝒪.valuation (tr l (V 1) g) ≠ 1)) ∧ ∀ g : X.G, HE.InertAt g.1 w → fr p E (kF (K := K) p) 1 (U 0 g : RamifiedWittVector p E (kF (K := K) p)) ^ N = (U 1 g : RamifiedWittVector p E (kF (K := K) p)) ^ N
def InertiaQuasiUnipotent : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (ρ : Y.G →* G2 l) w t, Y.IsAdmissibleCurve p a → Rp p l Y ρ → IsUniformiserOfSubfield Y.F.toSubfield w t → ∃ e : ℕ, ∀ φ : HE.Cl K, φ ^ l ^ e = t →
  (∀ i : Y.G, HE.InertAt i.1 w → i.1 φ = φ → ρ i = 1) ∨ ∃ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 ∧ (∀ i : Y.G, HE.InertAt i.1 w → i.1 φ = φ → Matrix.vecMul v (ρ i).val = v) ∧
    ∀ (g : Y.G) (n : ℕ), HE.Fr p g.1 w n → ∃ α : EllAdicAlgClosure l, Matrix.vecMul v (ρ g).val = α • v ∧ α ^ 2 * (p : EllAdicAlgClosure l) ^ n = (ρ g).val.det
def CuspCoinvariantsNonUnit : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (Y : Cv K) (a N : ℕ) (ρ : Y.G →* G2 l) τ α w (g : Y.G) (v : Fin 2 → EllAdicAlgClosure l) (x : EllAdicAlgClosure l), Y.IsAdmissibleCurve p a → IsOpenKernelTowerCharacter p l 𝒪 θ Y ⊤ ![ρ] τ →
  (∀ w' h n, Gd Y.F Y.S w' → h ∈ Y.G → HE.Fr p h w' n → 𝒪.valuation (tr l ρ h) = 1 ∧ tr l ρ h ∈ Subring.closure {z : EllAdicAlgClosure l | z ^ N = 1} ∧ (dt l ρ h / (p : EllAdicAlgClosure l) ^ n) ^ N = 1) →
  1 ≤ N → IsUnitRootKummerElement p l 𝒪 r₀ Y a (tr l ρ) α → ¬ Gd Y.F Y.S w → HE.Fr p g.1 w a → v ≠ 0 → (∀ i : Y.G, HE.InertAt i.1 w → τ i = 1 ∧ Matrix.vecMul v (ρ i).val = v) →
  Matrix.vecMul v (ρ g).val = x • v → (∀ w', w' ≠ ⊤ → ¬ Gd Y.F Y.S w' → ∃ i : Y.G, HE.InertAt i.1 w' ∧ i.1 α ≠ ((τ i : kF (K := K) p) : HE.Cl K) * α) →
  IsAlgebraic ℚ x ∧ 𝒪.valuation x < 1
def RepresentationPairsAtPointReduction : Prop := W4 → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → PowersToFiniteLevelCharacters → EulerProductAndPowerSums.H4 → H7 → RepresentationPairsAtPoint
def FrobeniusTwistKummerComparisonReduction : Prop := Nor → TripodSystemKummerElement → R3 → RepresentationFamilyFiniteSet → H6 → CuspRamifiedFiniteCharacter → KummerElementUnitRootCharacter → KummerElementPairStatement → RepresentationPairsAtPoint → LC → FrobeniusTwistKummerComparison
def CuspCoinvariantsReductionFour : Prop := W4 → RepresentationFamilyFiniteSet → CuspCoinvariantsGiveZero → SymmetricPowerMatrixExists → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → H7 → CuspCoinvariantsNonUnit
def NOOf2 : Prop := R1 → TripodSystemKummerElement → CuspRamifiedFiniteCharacter → InertiaQuasiUnipotent → CuspCoinvariantsNonUnit → Nor

end AffineCurveCorrespondences
end G
end PadicSections

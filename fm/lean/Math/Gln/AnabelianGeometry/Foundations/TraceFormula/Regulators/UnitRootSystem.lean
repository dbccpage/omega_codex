import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.ProjectiveLineConjugation
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Naturality

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots Classical

def UrR (p N : ℕ) [Fact p.Prime] (𝒪 : ValuationSubring (EllAdicAlgClosure 2)) (jp : EllAdicAlgClosure 2 ≃+* Qpa p) (Z : Subgroup (G0 p)) (y : Ω0 p)
    (S : Set (Option (k0 p))) (h : G0 p → Qpa p) : Prop :=
  IsContinuousAdditiveCharacter p Z h ∧ ∃ (m : ℕ) (W : Z →* Matrix.GeneralLinearGroup (Fin m) (EllAdicAlgClosure 2)) (Fd : IntermediateField ℚ (EllAdicAlgClosure 2)), FiniteDimensional ℚ Fd ∧
  (∀ i k, Continuous fun g => (W g).val i k) ∧ (∃ L : IntermediateField ℚ_[2] (EllAdicAlgClosure 2), FiniteDimensional ℚ_[2] L ∧ ∀ g i k, (W g).val i k ∈ L) ∧
  (∀ g : Z, g.1 ∈ OrbifoldTripodKernel p N → W g = 1) ∧ ∀ u v (g : Z) n, TakesValueAt p u y v → HE.Fr p g.1 u n →
    (∀ i, (W g).val.charpoly.coeff i ∈ Fd) ∧ (v ∈ S → ∀ e ∈ (W g).val.charpoly.roots, 𝒪.valuation e < 1) ∧
    (v ∉ S → ∃ e ∈ (W g).val.charpoly.roots, 𝒪.valuation e = 1 ∧ Luu p (jp e) (h g.1) ∧
      ∀ e' ∈ (W g).val.charpoly.roots.erase e, e' / p ^ n ∈ 𝒪)

def IntegralCoordinateSpan (p : ℕ) [Fact p.Prime] (Z : Subgroup (G0 p)) (T : Set (G0 p → Qpa p)) : Submodule ℤ_[p] (G0 p → ℤ_[p]) :=
  Submodule.span _ {f | ∃ h ∈ T, ∃ l : Qpa p →ₗ[ℚ_[p]] ℚ_[p], ∀ g ∈ Z, (f g : ℚ_[p]) = l (h g)}

def TwoCharacterFamiliesExist : Prop := HFa fun p _ N 𝒪 jp _ _ _ _ =>
  ∃ y w, TakesValueAt p w y (some 0) ∧ y ∈ OrbifoldTowerField p N ∧ ∀ e₀, ∃ e ≥ e₀, ∃ Z, LiR p Z y (2 ^ e) ∧
    ∃ (S : Fin 2 → Set (Option (k0 p))) (T : Fin 2 → Set (G0 p → Qpa p)), S 0 ∩ S 1 = {some 0} ∧ ∀ s, (S s).Finite ∧
      DnR p Z y w (2 ^ e) (IntegralCoordinateSpan p Z (T s)) ∧ ∀ h ∈ T s, UrR p N 𝒪 jp Z y (S s) h ∧
        ∀ u v, TakesValueAt p u y v → (v ∈ S s ↔ ∃ i ∈ Z, HE.InertAt i u ∧ h i ≠ 0)

def IsolatingCharacterExists : Prop := ∀ (p : ℕ) [Fact p.Prime] Z y w a (S : Fin 2 → Set (Option (k0 p))) (H : Fin 2 → Submodule ℤ_[p] (G0 p → ℤ_[p]))
  (U : Subgroup (G0 p)), LiR p Z y a → TakesValueAt p w y (some 0) → IsOpen (U : Set (G0 p)) → S 0 ∩ S 1 = {some 0} →
  (∀ s, (S s).Finite ∧ DnR p Z y w a (H s) ∧ (∀ h ∈ H s, IsContinuousAdditiveOn₄ p Z h) ∧
    ∀ u v, TakesValueAt p u y v → (v ∈ S s ↔ ∃ h ∈ H s, ∃ i ∈ Z, HE.InertAt i u ∧ h i ≠ 0)) →
  ∃ h₀ ∈ H 0 ⊔ H 1, ∃ e : ℕ, ∀ u v, TakesValueAt p u y v → v ∈ S 0 ∪ S 1 →
    (v = some 0 → ∀ i ∈ Z, HE.InertAt i u → (p : ℤ_[p]) ^ e ∣ h₀ i) ∧
    (v ≠ some 0 → ∃ i ∈ Z ⊓ U, HE.InertAt i u ∧ ¬ (p : ℤ_[p]) ^ e ∣ h₀ i)

def UnitRootDivisionProperty : Prop := HPr fun p _ N => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure 2)) (r₀ : 𝒪 →+* k0 p) (jp : EllAdicAlgClosure 2 ≃+* Qpa p), IsLocalHom r₀ →
  (∀ x, x ∈ 𝒪 ↔ ‖jp x‖ ≤ 1) →
  ∀ Z y a (X Y : Cv (K0 p)) aX aY C (T : Set (G0 p → Qpa p)) (Sh : (G0 p → Qpa p) → Set (Option (k0 p))) (j e : ℕ)
    (tX : X.G →* Multiplicative (ZMod (2 ^ j * p ^ e))) (tY : Y.G →* Multiplicative (ZMod (2 ^ j * p ^ e))),
  LiR p Z y a → X.IsAdmissibleCurve p aX → Y.IsAdmissibleCurve p aY → X.G ≤ Z → Y.G ≤ Z → Cor p 2 X ⟨Y.F, ∅⟩ C →
  (∀ g' ∈ Y.G, ∃ g, (g, g') ∈ C) → (∀ q ∈ C, q.1⁻¹ * q.2 ∈ OrbifoldTripodKernel p N) → T.Finite → (∀ h ∈ T, UrR p N 𝒪 jp Z y (Sh h) h) →
  (∀ u v, TakesValueAt p u y v → (Gd X.F X.S u ↔ ∀ h ∈ T, v ∉ Sh h) ∧ (Gd Y.F Y.S u ↔ ∀ h ∈ T, v ∉ Sh h)) → IsOpen (tY.ker : Set Y.G) →
  (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → tX g ^ p ^ e = tY g' ^ p ^ e) →
  (∃ h₀ ∈ IntegralCoordinateSpan p Z T, (∀ g : X.G, ((tX g).toAdd.cast : ZMod (p ^ e)) = PadicInt.toZModPow e (h₀ g.1)) ∧
    ∀ g : Y.G, ((tY g).toAdd.cast : ZMod (p ^ e)) = PadicInt.toZModPow e (h₀ g.1)) →
  ∀ E (z : ℤ_[p] →+* RamifiedWittVector p E (k0 p)) (ζ : RamifiedWittVector p E (k0 p)), Eis p E → IsPrimitiveRoot ζ (2 ^ j * p ^ e) →
    ∀ h ∈ CharacterCoefficientSpan z (IntegralCoordinateSpan p Z T), LFunctionDivisionAllConstants p E ζ X Y tX tY h

end TowerRegulators
end G
end PadicSections

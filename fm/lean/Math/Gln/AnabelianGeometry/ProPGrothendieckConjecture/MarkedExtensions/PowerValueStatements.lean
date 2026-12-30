import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension WithZero
section
variable (p : ℕ) (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (A : Finset L)
def Kv (f : L) : Prop := ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a ∈ A, a ∈ O) → ∃ a, O.valuation (a ^ p * f) = 1
def FinitelyManyClassesModPowers (S : L → Prop) : Prop := ∃ T : Finset L, ∀ f, S f → ∃ t ∈ T, ∃ a, f = t * a ^ p
variable {I : Type} (v : I → Valuation L (WithZero (Multiplicative ℤ)))
def RiemannRochSpace₂ (D : I →₀ ℤ) : Submodule k L := Submodule.span k {a | ∀ x, v x a ≤ exp (D x)}
def ArePlacesOfCurve : Prop := Nonempty I ∧ (∀ x (c : k), v x (algebraMap k L c) ≤ 1) ∧ (∀ x a, v x a ≤ 1 → ∃ c : k, v x (a - algebraMap k L c) < 1) ∧
  (∀ O : ValuationSubring L, O ≠ ⊤ → (∀ c : k, algebraMap k L c ∈ O) → ∃ x, O = (v x).valuationSubring) ∧
  (∀ a ≠ 0, ∃ D : I →₀ ℤ, (∀ x, v x a = exp (D x)) ∧ D.degree = 0) ∧ ∃ c : ℤ, ∀ D : I →₀ ℤ, D.degree - c ≤ Module.finrank k (RiemannRochSpace₂ k v D)
end
def IsIndexOfSubspacePair {k L : Type} [Field k] [AddCommGroup L] [Module k L] (U V : Submodule k L) (e : ℤ) : Prop :=
  Module.Finite k (U ⊓ V :) ∧ Module.Finite k (L ⧸ (U ⊔ V)) ∧ e = (Module.finrank k (U ⊓ V :) : ℤ) - Module.finrank k (L ⧸ (U ⊔ V))
def SubspaceExtensionStatement : Prop := ∀ (k L : Type) [Field k] [AddCommGroup L] [Module k L] (U U' V : Submodule k L) (a : L) (e : ℤ), a ∉ U → U' = U ⊔ Submodule.span k {a} → (IsIndexOfSubspacePair U V e ↔ IsIndexOfSubspacePair U' V (e + 1))
def ChartOfFinitePlaces : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (t : L), Transcendental k t → FiniteDimensional (IntermediateField.adjoin k {t}) L →
  Algebra.IsSeparable (IntermediateField.adjoin k {t}) L → ∃ (I : Type) (v : I → Valuation L (WithZero (Multiplicative ℤ))) (m : ℕ) (b : Module.Basis (Fin m) (IntermediateField.adjoin k {t}) L),
    (∀ x a, v x a ≤ 1 → ∃ c : k, v x (a - algebraMap k L c) < 1) ∧ (∀ a, (∀ x, v x a ≤ 1) ↔ ∀ i, (b.repr a i : L) ∈ Algebra.adjoin k {t}) ∧ (∀ x, ∀ a ∈ Algebra.adjoin k {t}, v x a ≤ 1) ∧
    (∀ O : ValuationSubring L, O ≠ ⊤ → (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → ∃ x, O = (v x).valuationSubring) ∧
    (∀ a ≠ 0, {x | v x a ≠ 1}.Finite) ∧ (∃ x, v x t < 1) ∧ ∀ (D : I →₀ ℤ) x, ∃ a, v x a = exp (D x) ∧ ∀ y, v y a ≤ exp (D y)
def RiemannInequality₂ : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], (⊤ : IntermediateField k L).FG → Algebra.trdeg k L = 1 →
  ∃ (I : Type) (v : I → Valuation L (WithZero (Multiplicative ℤ))), ArePlacesOfCurve k v
def R2 : Prop := ∀ (k L I : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (v : I → Valuation L (WithZero (Multiplicative ℤ))), ArePlacesOfCurve k v → Infinite I ∧
  (∀ D : I →₀ ℤ, Module.Finite k (RiemannRochSpace₂ k v D) ∧ (∀ a, a ∈ RiemannRochSpace₂ k v D ↔ ∀ x, v x a ≤ exp (D x)) ∧ (D.degree < 0 → RiemannRochSpace₂ k v D = ⊥) ∧
    ∀ x, Module.finrank k (RiemannRochSpace₂ k v (D + .single x 1)) ≤ Module.finrank k (RiemannRochSpace₂ k v D) + 1) ∧
  ∃ N : ℤ, ∀ D : I →₀ ℤ, N ≤ D.degree → ∀ x, ∃ a ∈ RiemannRochSpace₂ k v D, v x a = exp (D x)
def PointsWithoutTangentVector : Prop := ∀ (k B J : Type) [Field k] [CommRing B] [Algebra k B] (σ : Type) [Fintype σ] (P : J → MvPolynomial σ B),
  {z : σ → k | (∀ j, (P j).eval (algebraMap k B ∘ z) = 0) ∧ ∀ ξ : σ → k, (∀ j, ∑ i, ξ i • ((P j).pderiv i).eval (algebraMap k B ∘ z) = 0) → ξ = 0}.Finite
def CurvePowerClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L I : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (v : I → Valuation L (WithZero (Multiplicative ℤ))), (p : k) ≠ 0 → ArePlacesOfCurve k v →
  FinitelyManyClassesModPowers p fun f => ∃ D : I →₀ ℤ, ∀ x, v x f = exp (p * D x)
def PowerValuesAtPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L I : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (v : I → Valuation L (WithZero (Multiplicative ℤ))) (A : Finset L),
  (p : k) ≠ 0 → ArePlacesOfCurve k v → FinitelyManyClassesModPowers p (Kv p k A)
def FixedRootsFiniteExtensions : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M : Type) [Field L] [Field M] [Algebra L M], (p : L) ≠ 0 →
  (Normal L M → ∀ h : M, (∀ s : M ≃ₐ[L] M, s h = h) → (∃ n, p.Coprime n ∧ h ^ n ∈ (algebraMap L M).range) ∧ (h ^ p ∈ (algebraMap L M).range → h ∈ (algebraMap L M).range)) ∧
  (FiniteDimensional L M → FinitelyManyClassesModPowers p fun f : L => ∃ h : M, h ^ p = algebraMap L M f)
def ResiduePowerClasses : Prop := ∀ (p : ℕ) (k L K : Type) [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K] (O : ValuationSubring L) (r : O →+* K) (A : Finset L) (A' : Finset K) (f : O), 0 < p →
  Function.Surjective r → (∀ c : k, ∃ y : O, y = algebraMap k L c ∧ r y = algebraMap k K c) → (∀ a ∈ A, ∃ y : O, y = a ∧ r y ∈ A') → r f ≠ 0 → Kv p k A f → Kv p k A' (r f)
def ValuationRingHomStatement : Prop := ∀ (k L K : Type) [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K] (O : ValuationSubring L) (r : O →+* K), O ≠ ⊤ → Function.Surjective r →
  (∀ c : k, ∃ y : O, y = algebraMap k L c ∧ r y = algebraMap k K c) → (⊤ : IntermediateField k L).FG → Algebra.trdeg k L = 1 → FiniteDimensional k K
def FV : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (A : Finset L), (p : k) ≠ 0 → (⊤ : IntermediateField k L).FG → FinitelyManyClassesModPowers p (Kv p k A)
def UnramifiedCharacters₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (L : IntermediateField k Ω) [Algebra.IsAlgebraic L Ω]
  (A : Finset Ω) (R : Subring Ω), (p : k) ≠ 0 → L.FG → (∀ a ∈ A, a ∈ L) → (∀ z, z ∈ R ↔ IsIntegral (Algebra.adjoin k (A : Set Ω)) z) →
  {l : (Ω ≃ₐ[L] Ω) →* Multiplicative (ZMod p) | IsLocallyConstant l ∧ ∀ m : Ideal R, m.IsMaximal → ∀ s : Ω ≃ₐ[L] Ω, (∀ y z : R, z.1 = s y → z - y ∈ m) → l s = 1}.Finite
def SmallActionsFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (P : Subgroup X.B), X.IsGeometricSubgroup (P.comap X.M.π.toMonoidHom) →
  (∀ V : OpenSubgroup P, ∃ U ≤ V, {l : U →* Multiplicative (ZMod p) | IsLocallyConstant l ∧ ∀ (x : U) e, X.M.π e = x.1.1 → KernelConj X.M e = 1 → l x = 1}.Finite) →
  X.HasFinitelyGeneratedFibreAction (P.comap X.M.π.toMonoidHom)
def OfF : Prop := (SubspaceExtensionStatement → ChartOfFinitePlaces → RiemannInequality₂) ∧ (R2 → PointsWithoutTangentVector → CurvePowerClasses) ∧ (CurvePowerClasses → PowerValuesAtPlaces) ∧ (RiemannInequality₂ → R2 → PowerValuesAtPlaces → FixedRootsFiniteExtensions → ResiduePowerClasses → ValuationRingHomStatement → FV) ∧ (FixedRootsFiniteExtensions → FV → UnramifiedCharacters₃) ∧ (SurfaceGroupAffineActions → SmallActionsFinitelyGenerated) ∧ (UnramifiedCharacters₃ → SmallActionsFinitelyGenerated → GeometricPartFinitelyGenerated)
end ProPGrothendieck.MarkedExtensions₂

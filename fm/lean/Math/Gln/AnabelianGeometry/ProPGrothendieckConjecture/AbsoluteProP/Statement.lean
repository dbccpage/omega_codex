import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Filter Topology
section
variable (p : ℕ) {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E] (j : (Ω ≃ₐ[L] Ω) →* E)
def IsHyperbolicCurveProPGroup : Prop := (∃ C, Cv L C ∧ j.ker = (MaxProPUnramifiedKernel L C p).map (Ge L).subtype) ∧ Continuous j ∧ Function.Surjective j ∧ ∃ x ∈ Ge L, ∃ y ∈ Ge L, j (x * y) ≠ j (y * x)
def Geo (z : E → E) : Prop := ∃ θ : Ω ≃+* Ω, (∀ x, θ x ∈ L ↔ x ∈ L) ∧ ∀ s t : Ω ≃ₐ[L] Ω, (∀ x, θ (s x) = t (θ x)) → z (j s) = j t
def PuncturedLineProPKernel (t : Ω) (f : K[X]) : Subgroup (Ω ≃ₐ[K⟮t⟯] Ω) := (MaxProPUnramifiedKernel K⟮t⟯ {U | U.valuation (aeval (AdjoinSimple.gen K t) f) ≠ 1} p).map (Ge _).subtype
variable (K) in
abbrev RatFuncAlgebraicClosure₃ : Type := AlgebraicClosure (RatFunc K)
variable (K) in
def tt : RatFuncAlgebraicClosure₃ K := algebraMap (RatFunc K) _ RatFunc.X
abbrev GeometricProPGroup (f : K[X]) : Type := (RatFuncAlgebraicClosure₃ K ≃ₐ[K⟮tt K⟯] RatFuncAlgebraicClosure₃ K) ⧸ (PuncturedLineProPKernel p (tt K) f).normalCore
def HasIsomorphicProPGroups (f g : K[X]) : Prop := Nonempty (GeometricProPGroup p f ≃ₜ* GeometricProPGroup p g)
variable (k : Type) [Field k] [Algebra k K]
variable (K) in
def IsCyclotomicDisjointPrimeToP : Prop := ¬ p ∣ Module.finrank k K ∧ ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → (minpoly K ζ).natDegree = (minpoly k ζ).natDegree
variable {k} (S : Finset k) (x : K)
def IsFullPoint : Prop := ∀ (i : k → ℕ) (y : K) (r : k), ∏ a ∈ S, (x - algebraMap k K a) ^ i a = y ^ p * algebraMap k K r → ∀ a ∈ S, p ∣ i a
def cv : K[X] := (X - C x) * ∏ a ∈ S, (X - C (algebraMap k K a))
end
def ForAllPadicFields (T : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → T p K
def ForAllHyperbolicCurves (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [Algebra ℚ_[p] K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group E] [TopologicalSpace E], ((Ω ≃ₐ[L] Ω) →* E) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] j, p ≠ 2 → IsHyperbolicCurveProPGroup p j → T p K Ω E L j
def A1 : Prop := ForAllHyperbolicCurves fun _ _ _ _ E _ _ _ _ L _ _ j => ∃ Z : Set (E ≃ₜ* E), ¬ Z.Countable ∧ (∀ z ∈ Z, ∀ u ∈ Ge L, z (j u) = j u) ∧ Z.Pairwise fun z z' => ¬ Geo j (z ∘ z'.symm)
def GroupDeterminesNeitherField : Prop := ForAllHyperbolicCurves fun _ _ K Ω _ _ _ _ _ L _ _ j => ∃ K₁ K₂ : IntermediateField K Ω, FiniteDimensional K K₁ ∧ FiniteDimensional K K₂ ∧ IsEmpty (K₁ ≃+* K₂) ∧ IsEmpty (↥(L ⊔ K₁) ≃+* ↥(L ⊔ K₂)) ∧
  Nonempty ((fixingSubgroup (Ω ≃ₐ[L] Ω) (K₁ : Set Ω)).map j ≃ₜ* (fixingSubgroup (Ω ≃ₐ[L] Ω) (K₂ : Set Ω)).map j)
def IsomorphicGroupsOfEqualNorms : Prop := ForAllPadicFields fun p _ K _ _ => ∀ (k : Type) [Field k] [Algebra ℚ_[p] k] [Algebra k K] [IsScalarTower ℚ_[p] k K] (S : Finset k) (x : K), IsCyclotomicDisjointPrimeToP p K k → 2 ≤ S.card → IsFullPoint p S x →
  ∀ᶠ x' in 𝓝 x, (∀ a ∈ S, Algebra.norm k (x' - algebraMap k K a) = Algebra.norm k (x - algebraMap k K a)) → HasIsomorphicProPGroups p (cv S x) (cv S x')
def UncountableFourPuncturedLines : Prop := ForAllPadicFields fun p _ K _ _ => IsCyclotomicDisjointPrimeToP p K ℚ_[p] → 3 ≤ Module.finrank ℚ_[p] K → ∃ Z : Set K, ¬ Z.Countable ∧ 0 ∉ Z ∧ 1 ∉ Z ∧ Z.Pairwise fun x x' =>
  HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x')) ∧ IsEmpty (Localization.Away (X * (X - 1) * (X - C x)) ≃+* Localization.Away (X * (X - 1) * (X - C x')))
def MM : Prop := (ForAllPadicFields fun p _ K _ _ => ∀ (f : K[X]) (a b : K), f ≠ 0 → a ≠ b → f.IsRoot a → f.IsRoot b → T2Space (GeometricProPGroup p f) ∧ IsHyperbolicCurveProPGroup p (QuotientGroup.mk' _ : _ →* GeometricProPGroup p f)) ∧
  ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllPadicFields fun p _ K _ _ => p = q → IsCyclotomicDisjointPrimeToP p K ℚ_[p] → 3 ≤ Module.finrank ℚ_[p] K → ∀ (S : Finset ℚ_[p]) (x : K), 2 ≤ S.card → ¬ IsFullPoint p S x
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

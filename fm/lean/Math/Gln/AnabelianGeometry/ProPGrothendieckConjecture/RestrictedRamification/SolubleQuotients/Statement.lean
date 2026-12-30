import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.AbelianFieldStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification₂.M
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification Module
section
variable {K N : Type} [Field K] [Field N] [Algebra K N]
def Sk (k : ℕ) (M : IntermediateField K N) : IntermediateField K N := sSup {F | F ≤ M ∧ FiniteDimensional K F ∧ IsGalois K F ∧ derivedSeries (F ≃ₐ[K] F) k = ⊥}
def IsTrivialOnCyclotomicKernel {A : Type} [Group A] (θ : (N ≃ₐ[K] N) →* A) : Prop := ∀ g : N ≃ₐ[K] N, (∀ n ≠ 0, RaisesRootsOfUnityTo n g 1) → θ g = 1
def IsSurjectiveUnramifiedOutside (m : ℕ) {G : Type} [Group G] [TopologicalSpace G] (π : (N ≃ₐ[K] N) →* G) : Prop := Continuous π ∧ Function.Surjective π ∧ ∀ w : Ideal (𝓞 N), w.IsMaximal → (m : 𝓞 N) ∉ w → w.inertia _ ≤ π.ker
end
def ForallSolubleQuotientData (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N], IntermediateField K N → Prop) : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 → 2 ≤ k → T p m K N (Sk k (NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥))
def BrumerLogarithmIndependence (p : ℕ) [Fact p.Prime] : Prop := ∀ (lg : ℂ_[p] → ℂ_[p]) (n : ℕ) (x c : Fin n → ℂ_[p]), IsPadicLogOnNormOne lg → (∀ i, ‖x i‖ = 1 ∧ IsAlgebraic ℚ (x i) ∧ IsAlgebraic ℚ (c i)) →
  LinearIndependent ℚ (lg ∘ x) → ∑ i, c i * lg (x i) = 0 → c = 0
def TM : Prop := ForallSolubleQuotientData fun p _ _ K _ _ _ _ _ M => ForallSolubleQuotientData fun q _ _ L _ _ _ _ _ M' => q = p → Nonempty ((M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M)) → IsTotallyReal K →
  finrank ℚ K ≤ 2 ∨ BrumerLogarithmIndependence p ∧ IsAbelianGalois ℚ K ∧ IsAbelianGalois ℚ L ∧ IsPrimePow (finrank ℚ K) ∧ (Even (finrank ℚ K) → IsCyclic (K ≃ₐ[ℚ] K) ∧ IsCyclic (L ≃ₐ[ℚ] L)) → Nonempty (K ≃+* L)
def ForallGaloisGroupHoms (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω L M : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Field L] [NumberField L] [Field M] [Algebra L M], ((Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) → Prop) : Prop :=
  ForallSolubleQuotientData fun p _ _ L _ _ _ _ _ M => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)), IsTotallyReal K → IsAbelianGalois ℚ K → T p K Ω L M h
def SignatureAndDegreeBound : Prop := ForallGaloisGroupHoms fun p _ K _ L _ _ _ _ _ _ _ _ _ h => (BrumerLogarithmIndependence p ∨ ∀ g : K ≃ₐ[ℚ] K, g * g = 1) → IsSurjectiveUnramifiedOutside 0 h → IsTotallyReal L ∧ finrank ℚ L ≤ finrank ℚ K
def OddCyclotomicPowerSurjections : Prop := ForallGaloisGroupHoms fun p _ K Ω L M _ _ _ _ _ _ _ _ h => ∀ m u : ℕ, m ≠ 0 → Odd u → IsSurjectiveUnramifiedOutside m h → IsTotallyReal L → IsAbelianGalois ℚ L → IsTrivialOnCyclotomicKernel ((cy p L M ^ u).comp h) → finrank ℚ L ≤ finrank ℚ K ∧
  (finrank ℚ L = finrank ℚ K → Nonempty (K ≃+* L) ∧ ((cy p L M ^ u).comp h = cy p K Ω ^ u ∨ (cy p L M ^ u).comp h = (cy p K Ω ^ u)⁻¹))
def SolubleQuotientQuadraticExample : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForallGaloisGroupHoms fun p _ K _ L M _ _ _ _ _ _ _ _ h => p = q → finrank ℚ K = 2 → finrank ℚ L = 2 → IsSurjectiveUnramifiedOutside q h → IsTrivialOnCyclotomicKernel ((cy p L M).comp h) → IsMulCommutative (M ≃ₐ[L] M)
end ProPGrothendieck.RestrictedRamification₂.M

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.LocalDegreeStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification₂
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter
open scoped Pointwise nonZeroDivisors
def TA : Prop := ForallUnramifiedSubfields fun p _ _ K _ _ _ _ M => ForallUnramifiedSubfields fun q _ _ L _ _ _ _ M' => ∀ [NumberField K] [NumberField L], q = p → Nonempty ((M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M)) →
  Module.finrank ℚ K = 2 ∨ IsAbelianGalois ℚ K ∧ IsAbelianGalois ℚ L ∧ (IsTotallyReal K ∨ Nonempty (maximalRealSubfield K ≃+* maximalRealSubfield L)) → Nonempty (K ≃+* L)
def RestrictedRamificationQuadraticExample : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForallUnramifiedSubfields fun p m _ K _ _ _ _ _ => ∀ [NumberField K], p = q → m = q → Module.finrank ℚ K = 2 → IsAbelianGalois ℚ K → ¬ IsTotallyReal K
def KroneckerWeber : Prop := ∀ (K : Type) [Field K] [NumberField K], IsAbelianGalois ℚ K → ∃ f : ℕ, f ≠ 0 ∧ Nonempty (K →+* CyclotomicField f ℚ)
section
variable (M : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F] {R : Type} [CommRing R]
def RaisesRootsOfUnityTo {F : Type} [Field F] (g : F → F) (t : ℕ) : Prop := ∀ z : F, z ^ M = 1 → g z = z ^ t
def ClassGroupEigenfunctionals (φ : ℕ → R) : Set (Ideal (𝓞 F) → R) := {a | (∀ x, a (Ideal.span {x}) = 0) ∧ (∀ I J, I ≠ ⊥ → J ≠ ⊥ → a (I * J) = a I + a J) ∧ ∀ (g : F ≃ₐ[K] F) t I, RaisesRootsOfUnityTo M g t → a (g • I) = φ t * a I}
variable {M}
def DirichletBernoulliSum (φ : DirichletCharacter ℂ M) : ℂ := ∑ a ∈ Finset.range M, φ a * a
def PrimitiveBernoulliSum (φ : DirichletCharacter ℂ M) : ℂ := DirichletBernoulliSum φ.primitiveCharacter
def vl (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})
def rd (ι : R →+* ℂ) (P : Ideal R) (j : ℕ) (φ : DirichletCharacter ℂ M) (t : ℕ) : R ⧸ P ^ j := Ideal.Quotient.mk _ (Function.invFun ι (φ t))
end
def ForallPrimesOfNumberFields (T : ∀ (_ : ℕ) (E : Type) [Field E] [NumberField E], Ideal (𝓞 E) → Prop) : Prop :=
  ∀ (l : ℕ) (E : Type) [Field E] [NumberField E] (P : Ideal (𝓞 E)), l.Prime → P.IsMaximal → (l : 𝓞 E) ∈ P → (l : 𝓞 E) ∉ P ^ 2 → T l E P
def ForallCyclotomicFields (T : ∀ (_ _ : ℕ) (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (l M : ℕ) (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {M} ℚ F], l.Prime → 2 < M → ¬ l ∣ 2 * M → T l M F
def ForallCyclotomicFieldsAndEmbeddings (T : ∀ (_ : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E], Ideal (𝓞 E) → (𝓞 E →+* ℂ) → Prop) : Prop :=
  ForallCyclotomicFields fun l M F _ _ => ForallPrimesOfNumberFields fun l' E _ _ P => ∀ ι : 𝓞 E →+* ℂ, l' = l → ¬ l ∣ M.totient → (∀ z : ℂ, z ^ M.totient = 1 → z ∈ ι.range) → T M F E P ι
def MazurWilesOddClassGroupOrder : Prop := ForallCyclotomicFieldsAndEmbeddings fun M F _ _ _ _ _ P ι => ∀ (φ : DirichletCharacter ℂ M) b, φ.Odd → ι b = PrimitiveBernoulliSum φ⁻¹ → b ≠ 0 ∧ ∀ᶠ j in atTop, Nat.card (ClassGroupEigenfunctionals M ℚ F (rd ι P j φ)) = Ideal.absNorm P ^ vl P b
end ProPGrothendieck.RestrictedRamification₂

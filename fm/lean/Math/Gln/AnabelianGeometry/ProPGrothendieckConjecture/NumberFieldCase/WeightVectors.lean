import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) [Fact p.Prime] {B N : Type} [Field B] [NumberField B] [Field N] [Algebra B N]
def IsWeightVector₂ (lg : ℂ_[p] → ℂ_[p]) (z : (N ≃ₐ[B] N) →* Multiplicative ℤ_[p]) (a : (B →+* ℂ_[p]) → ℂ_[p]) : Prop := ∃ d, Fd p z d ∧
  ∀ x : 𝓞 B, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → algebraMap ℚ_[p] ℂ_[p] (om d (Ideal.span {x})).toAdd = ∑ τ, a τ * lg (τ x)
def IsCharacterClosedField (M : IntermediateField B N) : Prop := (∃ ζ ∈ M, IsPrimitiveRoot ζ p) ∧ ∀ (U : OpenSubgroup (N ≃ₐ[B] N)) (z : U →* Multiplicative ℤ_[p]),
  Continuous z → M.fixingSubgroup ≤ U → ∀ g : U, g.1 ∈ M.fixingSubgroup → z g = 1
def P3 (M : Type) [Field M] : Prop := ∃ w : Fin 3 → Ideal (𝓞 M), Function.Injective w ∧ ∀ i, (w i).IsMaximal ∧ (p : 𝓞 M) ∈ w i
def IsNormalOverRealSubfield (M : IntermediateField B N) : Prop := ∃ (B₀ : Subfield B) (_ : B₀ →+* ℝ), ∀ σ : N ≃+* N, (∀ a ∈ B₀, σ (algebraMap B N a) = algebraMap B N a) → ∀ m ∈ M, σ m ∈ M
def MaxUnramifiedOutside (S : Set (Ideal (𝓞 B))) (E : IntermediateField B N) : IntermediateField B N := IntermediateField.fixedField
  (⨆ (w : Ideal (𝓞 N)) (_ : w.IsMaximal ∧ w.comap (algebraMap (𝓞 B) (𝓞 N)) ∉ S), w.inertia (N ≃ₐ[B] N) ⊓ E.fixingSubgroup)
def SolublePart (M : IntermediateField B N) : IntermediateField B N := sSup {F | F ≤ M ∧ FiniteDimensional B F ∧ IsGalois B F ∧ Group.IsSolvable (F ≃ₐ[B] F)}
def PPartOver (E M : IntermediateField B N) : IntermediateField B N := sSup {F | E ≤ F ∧ F ≤ M ∧ IsGalois B F ∧ ∃ e, E.relfinrank F = p ^ e}
def ContainsPrimesAboveP (S : Set (Ideal (𝓞 B))) : Prop := ∀ v : Ideal (𝓞 B), v.IsMaximal → (p : 𝓞 B) ∈ v → v ∈ S
variable {p} {K Ω L M : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Field L] [NumberField L] [Field M] [Algebra L M] (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M))
def HasNoNewWeight (lg : ℂ_[p] → ℂ_[p]) : Prop := ∀ (F : IntermediateField K Ω) (E : IntermediateField L M) [NumberField F] [NumberField E]
  (z : (M ≃ₐ[E] M) →* Multiplicative ℤ_[p]) (z' : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]) a a', Continuous z →
  (∀ x, ∃ y, h (rs F x) = rs E y ∧ z' x = z y) → IsWeightVector₂ p lg z a → IsWeightVector₂ p lg z' a' → Set.range a' ⊆ Set.range a
def IsInducedByEmbeddingOn (J : Subgroup (Ω ≃ₐ[K] Ω)) (j : M →+* Ω) : Prop := ∀ x ∈ J, ∀ m, j (h x m) = x (j m)
variable (p) in
def Lc : Prop := ∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)) (j : M →+* Ω), w.IsMaximal ∧
  w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ IsInducedByEmbeddingOn h J j
def HasUniqueInducingEmbedding : Prop := (∃! j, IsInducedByEmbeddingOn h ⊤ j) ∧ ∀ j, IsInducedByEmbeddingOn h ⊤ j → ∀ a : L, j (algebraMap L M a) ∈ Set.range (algebraMap K Ω)
end
def A1 (T : ∀ (p : ℕ) [Fact p.Prime] (L N : Type) [Field L] [NumberField L] [Field N] [Algebra L N], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L N : Type) [Field L] [NumberField L] [Field N] [Algebra L N] [IsAlgClosure L N], p ≠ 2 → T p L N
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω L N : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Field L] [NumberField L] [Field N] [Algebra L N], IntermediateField L N → Prop) : Prop :=
  A1 fun p _ L N _ _ _ _ => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (M : IntermediateField L N), IsGalois L M → IsCharacterClosedField p M → T p K Ω L N M
def HomFromEmbedding : Prop := A2 fun p _ K Ω L _ _ _ _ _ _ _ _ _ M => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → IsNormalOverRealSubfield M ∨ P3 p M → ∀ (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) (lg : ℂ_[p] → ℂ_[p]), Continuous h → IsPadicLogOnNormOne lg → HasNoNewWeight h lg ∨ Lc p h → HasUniqueInducingEmbedding h
def HomFromEmbeddingConverse : Prop := A2 fun p _ K Ω L _ _ _ _ _ _ _ _ _ M => ∀ (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) (lg : ℂ_[p] → ℂ_[p]), Continuous h → IsPadicLogOnNormOne lg → (HasNoNewWeight h lg ↔ Lc p h) ∧ ∀ j, IsInducedByEmbeddingOn h ⊤ j → Lc p h
def GaloisIsomorphismStatement : Prop := A2 fun p _ K Ω L _ _ _ _ _ _ _ _ _ M => ∀ (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) (M' : IntermediateField K Ω) (j : M →+* Ω), IsCharacterClosedField p M' →
  Function.Surjective h → h.ker = M'.fixingSubgroup → IsInducedByEmbeddingOn h ⊤ j → j.fieldRange = M'.toSubfield ∧ (j.comp (algebraMap L M)).fieldRange = (algebraMap K Ω).fieldRange
def WeightsExistUnique : Prop := A1 fun p _ L N _ _ _ _ => ∀ (M : IntermediateField L N) (lg : ℂ_[p] → ℂ_[p]), IsGalois L M → IsPadicLogOnNormOne lg → (∀ z : (M ≃ₐ[L] M) →* Multiplicative ℤ_[p], Continuous z → ∃! a, IsWeightVector₂ p lg z a) ∧
  ∃ z : (N ≃ₐ[L] N) →* Multiplicative ℤ_[p], Continuous z ∧ IsWeightVector₂ p lg z 1
def SinglePlaceOverP : Prop := A1 fun p _ L N _ _ _ _ => ∀ (M : IntermediateField L N) (e : (M ≃ₐ[L] M) →* (M ≃ₐ[L] M)) (w : Ideal (𝓞 M)) (J : Subgroup (M ≃ₐ[L] M)), KummerCharacters₂.LogarithmMatrixZeroBlockBound p → IsGalois L M → IsCharacterClosedField p M → IsNormalOverRealSubfield M ∨ P3 p M →
  (∀ v v' : Ideal (𝓞 L), v.IsMaximal → v'.IsMaximal → (p : 𝓞 L) ∈ v → (p : 𝓞 L) ∈ v' → v = v') → Continuous e → w.IsMaximal → (p : 𝓞 M) ∈ w →
  J.relIndex (w.inertia (M ≃ₐ[L] M)) ≠ 0 → (∀ x ∈ J, e x = x) → ∀ x, e x = x
def NoAbelianNormalTrivialInertiaCentraliser : Prop := A1 fun p _ L N _ _ _ _ => ∀ (M : IntermediateField L N) (J : Subgroup (M ≃ₐ[L] M)), IsGalois L M → IsCharacterClosedField p M → (J.Normal → (∀ x ∈ J, ∀ y ∈ J, x * y = y * x) → J = ⊥) ∧
  ∀ w : Ideal (𝓞 M), w.IsMaximal → (p : 𝓞 M) ∈ w → J.relIndex (w.inertia (M ≃ₐ[L] M)) ≠ 0 → Subgroup.centralizer (J : Set (M ≃ₐ[L] M)) = ⊥
def SolubleExtensionThreePlaces (p : ℕ) [Fact p.Prime] : Prop := ∀ (N : Type) [Field N] [Algebra ℚ N] [IsAlgClosure ℚ N], P3 p (SolublePart (MaxUnramifiedOutside {v | (p : 𝓞 ℚ) ∈ v} (⊥ : IntermediateField ℚ N)))
def RestrictedRamificationStatement : Prop := A1 fun p _ L N _ _ _ _ => ∀ S : Set (Ideal (𝓞 L)), ContainsPrimesAboveP p S →
  (∀ M ∈ ({MaxUnramifiedOutside S ⊥, SolublePart (MaxUnramifiedOutside S ⊥)} : Set (IntermediateField L N)), IsGalois L M ∧ IsCharacterClosedField p M ∧ (Nonempty (L →+* ℝ) → IsNormalOverRealSubfield M) ∧ (SolubleExtensionThreePlaces p → P3 p M)) ∧
  ∀ E : IntermediateField L N, FiniteDimensional L E → IsGalois L E → (∃ ζ ∈ E, IsPrimitiveRoot ζ p) → IsGalois L (PPartOver p E (MaxUnramifiedOutside S E)) ∧ IsCharacterClosedField p (PPartOver p E (MaxUnramifiedOutside S E)) ∧
    ((∀ σ : N ≃+* N, ∀ m ∈ E, σ m ∈ E) → (∀ v ∈ S, ∀ v' : Ideal (𝓞 L), v'.comap (algebraMap ℤ (𝓞 L)) = v.comap (algebraMap ℤ (𝓞 L)) → v' ∈ S) → IsNormalOverRealSubfield (PPartOver p E (MaxUnramifiedOutside S E)))
def RationalRestrictionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : Type) [Field N] [Algebra ℚ N] [IsAlgClosure ℚ N] (M : IntermediateField ℚ N), p ≠ 2 → M = MaxUnramifiedOutside {v | (p : 𝓞 ℚ) ∈ v} ⊥ →
  IsGalois ℚ M ∧ IsCharacterClosedField p M ∧ IsNormalOverRealSubfield M ∧ M ≠ ⊤ ∧ ∃ (h : (N ≃ₐ[ℚ] N) →* (M ≃ₐ[ℚ] M)) (lg : ℂ_[p] → ℂ_[p]), Continuous h ∧ IsPadicLogOnNormOne lg ∧ HasNoNewWeight h lg ∧ Lc p h ∧ ¬ HasNoNewWeight (1 : (N ≃ₐ[ℚ] N) →* (M ≃ₐ[ℚ] M)) lg
end ProPGrothendieck.NumberFieldCase₂

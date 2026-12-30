import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def In (V : ValuationSubring Ω) (g : Ω → Ω) : Prop := ∀ x ∈ V, V.valuation (g x - x) < 1
variable (F) in
def IsInducedByPadicInertia {p : ℕ} [Fact p.Prime] (ι : algebraicClosure F Ω →+* PadicAlgCl p) (s : Ω → Ω) : Prop := ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
  (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) ∧ ∀ x y : algebraicClosure F Ω, (y : Ω) = s x → ι y = σ (ι x)
variable (F) in
def Fr {q : ℕ} [Fact q.Prime] (j : algebraicClosure F Ω →+* PadicAlgCl q) (n : ℕ) (s : Ω → Ω) : Prop := 1 ≤ n ∧
  ∀ x y : algebraicClosure F Ω, (y : Ω) = s x → ‖j y‖ = ‖j x‖ ∧ (‖j x‖ ≤ 1 → ‖j y - j x ^ q ^ n‖ < 1)
end
def IsFinitelyGeneratedField (K : Type) [Field K] : Prop := ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤
def ForallFieldExtensions₂ (T : ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Prop) : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], T F Ω
def AV (T : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], IntermediateField K Ω → Prop) : Prop :=
  ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω), Cv L ∅ → T K Ω L
def PlaceExtensionsConjugate : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ V W : ValuationSubring Ω, (V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω) → ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V) ∧
  ∀ g : Ω ≃ₐ[F] Ω, (∀ x, g x ∈ V ↔ x ∈ V) → ∀ x, V.valuation (g x) = V.valuation x
def KummerResolvents : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => ∀ (H : Subgroup (Ω ≃ₐ[F] Ω)) (κ : H →* Ωˣ), IsLocallyConstant κ → (∀ g h : H, g.1 (κ h) = κ h) → ∃ r ≠ 0, ∀ g : H, g.1 r = κ g * r
def TM : Prop := ∀ (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g σ : Ω ≃+* Ω) (n : ℕ) (r a b : Ω), V.valuation n = 1 → In V g → (∀ x, V.valuation (σ x) = V.valuation x) →
  (a ^ n = 1 → g a = a) ∧ (r ≠ 0 → a ^ n = 1 → b ^ n = 1 → g r = a * r → σ (g (σ.symm r)) = b * r → b = σ a)
def FiniteCharactersSeePrincipalUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (u : ℤ_[p]ˣ), p ≠ 2 → u ^ (p - 1) ≠ 1 → (∀ n ≠ 0, u ^ n ≠ 1) ∧
  ∃ (m : ℕ) (κ : ℤ_[p]ˣ →* Ωˣ), IsLocallyConstant κ ∧ κ ^ p ^ m = 1 ∧ κ u ≠ 1
def InertiaFixedRootValue : Prop := AV fun K Ω _ _ _ L => ∀ V, IsPlaceTrivialOnConstants K V → (∀ (r : Ω) (n : ℕ), n ≠ 0 → r ^ n ∈ L ⊔ algebraicClosure K Ω → (∀ g ∈ Ge L, In V g → g r = r) → ∃ y ∈ L ⊔ algebraicClosure K Ω, V.valuation r = V.valuation y) ∧
  ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∀ W, IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω) → ∃ d ∈ Ge L, ∀ x, d (s x) ∈ W ↔ x ∈ W
def FrobeniusElementsExist₂ : Prop := ForallFieldExtensions₂ fun F Ω _ _ _ => IsFinitelyGeneratedField F → (∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure F Ω →+* PadicAlgCl q), ∃ᶠ s : Ω ≃ₐ[F] Ω in nhds 1, ∃ n, Fr F j n s) ∧
  ∀ T : Finset (algebraicClosure F Ω), ∃ S : Finset ℕ, ∀ (q : ℕ) [Fact q.Prime], q ∉ S → ∃ j : algebraicClosure F Ω →+* PadicAlgCl q, ∀ c ∈ T, ‖j c‖ ≤ 1
def RatNoUnramifiedExtension₂ : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), (∀ (V : ValuationSubring Ω) (g : Ω ≃ₐ[ℚ] Ω), In V g → g ∈ U) → ∀ g, g ∈ U
def DL : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (V : ValuationSubring Ω), V ≠ ⊤ → ∃ (q : ℕ) (_ : Fact q.Prime) (j : algebraicClosure ℚ Ω →+* PadicAlgCl q),
  (∀ x, ‖j x‖ ≤ 1 ↔ x.1 ∈ V) ∧ ∀ g : Ω ≃ₐ[ℚ] Ω, In V g → IsInducedByPadicInertia ℚ j g
def CharacterFiniteOfFiniteOnInertia (F : Type) [Field F] : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous ψ →
  (∀ (ι : algebraicClosure F Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[F] Ω), IsInducedByPadicInertia F ι s → ψ s ^ (p - 1) = 1) → ∀ s, ψ s ^ (p - 1) = 1
def CharacterFinitenessAuxiliary : Prop := CharacterFiniteOfFiniteOnInertia ℚ
def InvariantCharactersOnLineVanish : Prop := AV fun K Ω _ _ _ L => IsFinitelyGeneratedField K → ∀ t : Ω, L = K⟮t⟯ → ∀ (p : ℕ) [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous ψ → ∀ s ∈ Ge L, ψ s ^ (p - 1) = 1
def CharacterVanishingAuxiliary : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] (t : E), IsFinitelyGeneratedField F → Transcendental F t → F⟮t⟯ = ⊤ → CharacterFiniteOfFiniteOnInertia F → CharacterFiniteOfFiniteOnInertia E
def InertiaAuxProperty : Prop := ∀ (K : Type) [Field K] [CharZero K], IsFinitelyGeneratedField K → ∃ F : Subfield K, FiniteDimensional F K ∧ IsFinitelyGeneratedField F ∧ CharacterFiniteOfFiniteOnInertia F
def WeilDivisorMultipleTheorem : Prop := AV fun K Ω _ _ _ L => IsFinitelyGeneratedField K → ∃ T : Finset (algebraicClosure K Ω), ∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ) (s : Ω ≃ₐ[L] Ω), (∀ c ∈ T, ‖j c‖ ≤ 1) → Fr K j n s →
  ∃ f : ℤ[X], f.Monic ∧ (∀ z : ℂ, aeval z f = 0 → ‖z‖ ^ 2 = (q : ℝ) ^ n) ∧ ∀ N : ℕ, ¬ q ∣ N → ∀ x ∈ L ⊔ algebraicClosure K Ω, x ≠ 0 →
    (∀ V, IsPlaceTrivialOnConstants K V → ∃ y ∈ L ⊔ algebraicClosure K Ω, V.valuation x = V.valuation y ^ N) → ∃ y ∈ L ⊔ algebraicClosure K Ω, ∏ i ∈ f.support, (s ^ i) x ^ f.coeff i = y ^ N
def UnramifiedCharacterStatement : Prop := AV fun K Ω _ _ _ L => IsFinitelyGeneratedField K → ∀ C : Set (ValuationSubring L), C.Finite → ∃ T : Finset (algebraicClosure K Ω), ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
  (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ), q ≠ p → (∀ c ∈ T, ‖j c‖ ≤ 1) → Fr K j n s → ∃ f : ℤ[X], (∀ z : ℂ, aeval z f = 0 → ‖z‖ < 1) ∧
    ∀ l : Ge L →* Multiplicative ℤ_[p], Continuous l → MaxProPUnramifiedKernel L C p ≤ l.ker → ∀ x : ℕ → Ge L, (∀ i, (x i).1 = s * (x (i + 1)).1 * s⁻¹) → ∑ i ∈ f.support, f.coeff i * (l (x i)).toAdd = 0
def IsProductOfTwoSmallRoots (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : Prop := ∃ f : ℤ[X], (∀ z : ℂ, aeval z f = 0 → ‖z‖ < 1) ∧ aeval u f = 0
def FunctionFieldAuxiliaryA : Prop := ∀ (p : ℕ) [Fact p.Prime], ¬ IsProductOfTwoSmallRoots p 1 ∧ ∀ u v, IsProductOfTwoSmallRoots p u → IsProductOfTwoSmallRoots p v → IsProductOfTwoSmallRoots p (u * v)
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (B : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] ℤ_[p]) (A : Module.End ℤ_[p] M) (u : ℤ_[p]) (f : ℤ[X]), B ≠ 0 →
  (∀ x y, B (A x) (A y) = u * B x y) → aeval A f = 0 → (∀ z : ℂ, aeval z f = 0 → ‖z‖ < 1) → IsProductOfTwoSmallRoots p u
def CharacterOnSecondHomology : Prop := ForallSurfaceQuotients fun p _ _ Ω _ _ _ _ L _ _ _ a b h => ∃ η : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ, Continuous η ∧ Ge L ≤ η.ker ∧ (∀ s, ActsOnSecondHomologyBy₂ L p a b h s (η s)) ∧ ∃ l m : _ →* Multiplicative ℤ_[p], Continuous l ∧ Continuous m ∧ om p a b l m = 1
def FunctionFieldAuxiliaryB : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ _ a b h => IsFinitelyGeneratedField K → ∃ T : Finset (algebraicClosure K Ω), ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ) (u : ℤ_[p]),
  q ≠ p → (∀ c ∈ T, ‖j c‖ ≤ 1) → Fr K j n s → ActsOnSecondHomologyBy₂ L p a b h s⁻¹ u → IsProductOfTwoSmallRoots p u
def TransferProperty : Prop := ForallFieldExtensions₂ fun K Ω _ _ _ => IsFinitelyGeneratedField K → ∀ (p : ℕ) [Fact p.Prime] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ) (T : Finset (algebraicClosure K Ω)), p ≠ 2 → Continuous η →
  (∀ᶠ s : Ω ≃ₐ[K] Ω in nhds 1, ∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ), q ≠ p → (∀ c ∈ T, ‖j c‖ ≤ 1) → Fr K j n s → IsProductOfTwoSmallRoots p (η s⁻¹)) →
    ∃ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[K] Ω), IsInducedByPadicInertia K ι s ∧ η s ^ (p - 1) ≠ 1
def FunctionFieldAuxiliaryC : Prop := ForallSurfaceQuotients fun p _ K _ _ _ _ _ L _ _ _ a b h => IsFinitelyGeneratedField K → ∃ ι, Lc p ι ∧ InertiaInfiniteOnSecondHomology L p a b h ι
def FunctionFieldImplications : Prop := (PlaceExtensionsConjugate → InertiaFixedRootValue) ∧ (PlaceExtensionsConjugate → RatNoUnramifiedExtension₂) ∧ (PlaceExtensionsConjugate → DL) ∧ (PlaceExtensionsConjugate → KummerResolvents → TM → FiniteCharactersSeePrincipalUnits → FrobeniusElementsExist₂ → RatNoUnramifiedExtension₂ → DL → CharacterFinitenessAuxiliary) ∧ (PlaceExtensionsConjugate → KummerResolvents → TM → FiniteCharactersSeePrincipalUnits → InertiaFixedRootValue → FrobeniusElementsExist₂ → InvariantCharactersOnLineVanish) ∧ (FiniteCharactersSeePrincipalUnits → InvariantCharactersOnLineVanish → CharacterVanishingAuxiliary) ∧ (CharacterFinitenessAuxiliary → CharacterVanishingAuxiliary → InertiaAuxProperty) ∧ (PlaceExtensionsConjugate → KummerResolvents → TM → InertiaFixedRootValue → WeilDivisorMultipleTheorem → UnramifiedCharacterStatement) ∧
  (UnramifiedCharacterStatement → LA → CharacterOnSecondHomology → FunctionFieldAuxiliaryB) ∧ (InertiaAuxProperty → FrobeniusElementsExist₂ → FunctionFieldAuxiliaryA → TransferProperty) ∧ (FiniteCharactersSeePrincipalUnits → CharacterOnSecondHomology → FunctionFieldAuxiliaryB → TransferProperty → FunctionFieldAuxiliaryC)
end FinitelyGeneratedFields
end ProPGrothendieck

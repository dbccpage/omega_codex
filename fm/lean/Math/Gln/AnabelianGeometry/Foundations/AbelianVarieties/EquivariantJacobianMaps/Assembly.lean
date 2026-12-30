import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FWcut

variable {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω]
  {l : ℕ} [Fact l.Prime]

def KummerKernelSubgroupOf (N : Subgroup 𝒯.Pg) (m : ℕ) : Subgroup N :=
  ⨅ (χ : N →* kˣ) (_ : ∃ x', IsKummerClass₂ l 𝒯.ρ' N χ x' ∧ χ ^ l ^ m = 1), χ.ker

instance KummerKernelSubgroupOf_normal (N : Subgroup 𝒯.Pg) (m : ℕ) : (KummerKernelSubgroupOf (l := l) N m).Normal := by
  constructor
  intro a ha g
  simp only [KummerKernelSubgroupOf, Subgroup.mem_iInf, MonoidHom.mem_ker] at ha ⊢
  intro χ hχ
  rw [map_mul, map_mul, ha χ hχ, mul_one, ← map_mul, mul_inv_cancel, map_one]

def KummerCharacterKernel₂ (N : Subgroup 𝒯.Pg) (m : ℕ) : Subgroup 𝒯.Pg :=
  (KummerKernelSubgroupOf (l := l) N m).map N.subtype

abbrev KummerQuotient (N : Subgroup 𝒯.Pg) (m : ℕ) : Type := N ⧸ KummerKernelSubgroupOf (l := l) N m

def IsClassOfCoordinates {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l])
    (x' : B.Pic k (fx k 𝒯.ρ' N)) : Prop :=
  ∃ (X : 𝓕.T₀.M) (D₀ : B.HDiv k (fx k 𝒯.ρ' N)), ZarhinThetaJacobians.cl 𝓕.T₀ X = 𝓕.ι₀ v ∧
    (𝓕.i X : 𝓕.M.C.Dv) = 𝓕.M.md D₀ ∧ x' = QuotientAddGroup.mk D₀

def KummerRadicals {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (m : ℕ) : Set 𝒯.T :=
  {y | y ≠ 0 ∧ ∃ (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z) (j : ℕ) (f : 𝓕.Z),
    (∀ t, ‖((l : ℚ_[l]) ^ m * (𝓕.n : ℚ_[l])) * v t‖ ≤ 1) ∧ ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v ∧
    HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) ∧ y ^ l ^ j = (f : 𝒯.T) ∧ B.IsDivOf k 𝓕.Z f (l ^ j • D)}

def KummerRadicalExtensionField {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (m : ℕ) : IntermediateField k 𝒯.T :=
  IntermediateField.adjoin k ((𝓕.Z : Set 𝒯.T) ∪ KummerRadicals 𝓕 m)

def KummerGaloisGroup {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (m : ℕ) :
    Subgroup (KummerRadicalExtensionField 𝓕 m ≃ₐ[k] KummerRadicalExtensionField 𝓕 m) :=
  ⨅ (x : KummerRadicalExtensionField 𝓕 m) (_ : (x : 𝒯.T) ∈ 𝓕.Z), MulAction.stabilizer _ x

def PadicDotProduct {N : Subgroup 𝒯.Pg} {r : ℕ} (θ : N →* Multiplicative (Fin r → ℤ_[l])) (g : N)
    (v : Fin r → ℚ_[l]) : ℚ_[l] :=
  (fun i => ((Multiplicative.toAdd (θ g) i : ℤ_[l]) : ℚ_[l])) ⬝ᵥ v

def RootOfUnityUnitMap (μ : ℚ_[l] →+ Additive kˣ) (x : ℚ_[l]) : Ωˣ :=
  Units.map (algebraMap k Ω : k →* Ω) (Additive.toMul (μ x))

def IsKummerCharacterData {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) : Prop :=
  (∀ x : ℚ_[l], μ x = 0 ↔ ‖x‖ ≤ 1) ∧
  (∀ (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (x' : B.Pic k (fx k 𝒯.ρ' N)) (χ : N →* kˣ) (g : N),
    IsClassOfCoordinates 𝓕 v x' → IsKummerClass₂ l 𝒯.ρ' N χ x' → χ g = Additive.toMul (μ (PadicDotProduct θ g v))) ∧
  (∀ (m : ℕ) (g : N), (g : 𝒯.Pg) ∈ KummerCharacterKernel₂ (l := l) N m ↔
    ∃ γ : Fin (2 * 𝓕.M.C.g) → ℤ_[l], Multiplicative.toAdd (θ g) = (l : ℤ_[l]) ^ m • γ) ∧
  (∀ (t : Fin (2 * 𝓕.M.C.g) → ℤ_[l]) (m : ℕ), ∃ (g : N) (γ : Fin (2 * 𝓕.M.C.g) → ℤ_[l]),
    Multiplicative.toAdd (θ g) - t = (l : ℤ_[l]) ^ m • γ) ∧
  (∀ m : ℕ, 𝒯.IsTowerPairLevel (KummerCharacterKernel₂ (l := l) N m)) ∧ KummerCharacterKernel₂ (l := l) N 0 = N ∧
  (∀ (m M : ℕ) (hle : fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m) ≤ fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N M))
    (hle₀ : fx k 𝒯.ρ' N ≤ fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))
    (x : B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))),
    x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →
    pu (IntermediateField.inclusion hle) x = 0 →
    ∃ x₀ ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l, x = pu (IntermediateField.inclusion hle₀) x₀) ∧
  (∀ m : ℕ, Finite (KummerQuotient (l := l) N m)) ∧
  (∀ (m : ℕ) (a b : KummerQuotient (l := l) N m), a * b = b * a) ∧
  ∀ m : ℕ, ∃ φm : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →+
      B.Pic k (fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)),
    ∀ x' x, 𝒯.IsKummerRelated l (KummerCharacterKernel₂ (l := l) N m) x'.1 x ↔ φm x' = x

def IsKummerRadicalAction {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) : Prop :=
  (∀ (m : ℕ) (y : 𝒯.T) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z) (j : ℕ) (f : 𝓕.Z),
    (∀ t, ‖((l : ℚ_[l]) ^ m * (𝓕.n : ℚ_[l])) * v t‖ ≤ 1) → ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v →
    HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) → y ≠ 0 → y ^ l ^ j = (f : 𝒯.T) → B.IsDivOf k 𝓕.Z f (l ^ j • D) →
    ∀ g : N, 𝒯.ρ g y = algebraMap k 𝒯.T ((Additive.toMul (μ (PadicDotProduct θ g (𝓕.n • v))) : kˣ) : k) * y) ∧
  (∀ (m : ℕ) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z),
    (∀ t, ‖((l : ℚ_[l]) ^ m * (𝓕.n : ℚ_[l])) * v t‖ ≤ 1) → ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v →
    HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) →
    ∃ (j : ℕ) (f : 𝓕.Z) (y : 𝒯.T), f ≠ 0 ∧ B.IsDivOf k 𝓕.Z f (l ^ j • D) ∧ y ^ l ^ j = (f : 𝒯.T)) ∧
  (∀ m : ℕ, KummerRadicalExtensionField 𝓕 m ≤ fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)) ∧
  (∀ m : ℕ, ∃ s : Finset 𝒯.T, (s : Set 𝒯.T) ⊆ KummerRadicals 𝓕 m ∧
    KummerRadicalExtensionField 𝓕 m = IntermediateField.adjoin k ((𝓕.Z : Set 𝒯.T) ∪ s)) ∧
  (∀ (m : ℕ) (g : N) (x : 𝒯.T), x ∈ KummerRadicalExtensionField 𝓕 m → 𝒯.ρ g x ∈ KummerRadicalExtensionField 𝓕 m) ∧
  (∀ m M : ℕ, m ≤ M → (KummerRadicalExtensionField 𝓕 M : Set 𝒯.T) ∩ Fxd 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m) = KummerRadicalExtensionField 𝓕 m) ∧
  (∀ m : ℕ, Finite (KummerGaloisGroup 𝓕 m) ∧ (∃ a : ℕ, Nat.card (KummerGaloisGroup 𝓕 m) = l ^ a) ∧
    (∀ σ τ : KummerGaloisGroup 𝓕 m, σ * τ = τ * σ) ∧
    (∀ x : KummerRadicalExtensionField 𝓕 m, (∀ σ : KummerGaloisGroup 𝓕 m, (σ : KummerRadicalExtensionField 𝓕 m ≃ₐ[k] KummerRadicalExtensionField 𝓕 m) x = x) →
      (x : 𝒯.T) ∈ 𝓕.Z)) ∧
  (∀ (m : ℕ) (hle : 𝓕.Z ≤ KummerRadicalExtensionField 𝓕 m) (W : B.HPlace k (KummerRadicalExtensionField 𝓕 m)) (V : B.HPlace k 𝓕.Z) (t : 𝓕.Z),
    W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → B.IsUnif V t →
      B.IsUnif W (IntermediateField.inclusion hle t)) ∧
  (∀ (m : ℕ) (ψ : KummerGaloisGroup 𝓕 m →* kˣ), ∃ (y : KummerRadicalExtensionField 𝓕 m), (y : 𝒯.T) ∈ KummerRadicals 𝓕 m ∧
    ∀ σ : KummerGaloisGroup 𝓕 m, (σ : KummerRadicalExtensionField 𝓕 m ≃ₐ[k] KummerRadicalExtensionField 𝓕 m) y = ((ψ σ : kˣ) : k) • y) ∧
  (∀ (m : ℕ) (g : N), (∀ x ∈ KummerRadicalExtensionField 𝓕 m, 𝒯.ρ g x = x) ↔ (g : 𝒯.Pg) ∈ KummerCharacterKernel₂ (l := l) N m) ∧
  (∀ (m M : ℕ) (hle : KummerRadicalExtensionField 𝓕 m ≤ KummerRadicalExtensionField 𝓕 M) (hle₀ : 𝓕.Z ≤ KummerRadicalExtensionField 𝓕 m)
    (x : B.Pic k (KummerRadicalExtensionField 𝓕 m)), pu (IntermediateField.inclusion hle) x = 0 →
    ∃ x₀ : B.Pic k 𝓕.Z, x = pu (IntermediateField.inclusion hle₀) x₀) ∧
  ∀ (m : ℕ) (g : N), ∃ s : B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)),
    IsRestrictedAction 𝒯.ρ' (g : 𝒯.Pg) (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)) s

def AreLevelModelsLinked {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) (m : ℕ)
    (𝓜 : CurveModelData k Ω (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) (𝓩 : CurveModelData k Ω (KummerRadicalExtensionField 𝓕 m))
    (j : 𝓕.M.C.F →ₐ[Ω] 𝓜.C.F) (j' : 𝓕.Zm.C.F →ₐ[Ω] 𝓩.C.F)
    (ρ : KummerQuotient (l := l) N m →* (𝓜.C.F ≃ₐ[Ω] 𝓜.C.F)) (ρ' : KummerGaloisGroup 𝓕 m →* (𝓩.C.F ≃ₐ[Ω] 𝓩.C.F))
    (φ : KummerQuotient (l := l) N m →* KummerGaloisGroup 𝓕 m) : Prop :=
  Function.Injective φ ∧
  (∀ (g : N) (x : KummerRadicalExtensionField 𝓕 m),
    (((φ (QuotientGroup.mk g) : KummerRadicalExtensionField 𝓕 m ≃ₐ[k] KummerRadicalExtensionField 𝓕 m) x : KummerRadicalExtensionField 𝓕 m) : 𝒯.T) =
      𝒯.ρ g x) ∧
  Cov 𝓕.M.C 𝓜.C j ρ ∧ Cov 𝓕.Zm.C 𝓩.C j' ρ' ∧
  (∀ (hle : fx k 𝒯.ρ' N ≤ fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)) (x : fx k 𝒯.ρ' N),
    j (𝓕.M.j x) = 𝓜.j (IntermediateField.inclusion hle x)) ∧
  (∀ (hle : 𝓕.Z ≤ KummerRadicalExtensionField 𝓕 m) (z : 𝓕.Z), j' (𝓕.Zm.j z) = 𝓩.j (IntermediateField.inclusion hle z)) ∧
  (∀ (g : N) (x x₁ : fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)), (x₁ : 𝒯.T') = 𝒯.ρ' g x →
    ρ (QuotientGroup.mk g) (𝓜.j x) = 𝓜.j x₁) ∧
  (∀ (σ : KummerGaloisGroup 𝓕 m) (x : KummerRadicalExtensionField 𝓕 m),
    ρ' σ (𝓩.j x) = 𝓩.j ((σ : KummerRadicalExtensionField 𝓕 m ≃ₐ[k] KummerRadicalExtensionField 𝓕 m) x)) ∧
  (∀ ψ : KummerGaloisGroup 𝓕 m →* Ωˣ, ∃ (v' : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M) (D' : 𝓕.Zm.C.Dv) (X' : 𝓕.T₀.M),
    ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v' ∧ HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A D' ∧ Kx j' ρ' ψ D' ∧
    ZarhinThetaJacobians.cl 𝓕.T₀ X' = 𝓕.ι₀ (𝓕.n • v') ∧ Kx j ρ (ψ.comp φ) (𝓕.i X' : 𝓕.M.C.Dv)) ∧
  ∀ (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (X : 𝓕.T₀.M) (χ : KummerQuotient (l := l) N m →* Ωˣ),
    (∀ t, ‖(l : ℚ_[l]) ^ m * v t‖ ≤ 1) → ZarhinThetaJacobians.cl 𝓕.T₀ X = 𝓕.ι₀ v →
    (∀ g : N, χ (QuotientGroup.mk g) = RootOfUnityUnitMap μ (PadicDotProduct θ g v)) → Kx j ρ χ (𝓕.i X : 𝓕.M.C.Dv)

def HasLevelModels {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) : Prop :=
  ∀ m : ℕ, (∃ 𝓜 : CurveModelData k Ω (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)), 𝓜.ok) ∧
    (∃ 𝓩 : CurveModelData k Ω (KummerRadicalExtensionField 𝓕 m), 𝓩.ok) ∧
    ∀ (𝓜 : CurveModelData k Ω (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) (𝓩 : CurveModelData k Ω (KummerRadicalExtensionField 𝓕 m)), 𝓜.ok → 𝓩.ok →
      ∃ (j : 𝓕.M.C.F →ₐ[Ω] 𝓜.C.F) (j' : 𝓕.Zm.C.F →ₐ[Ω] 𝓩.C.F)
        (ρ : KummerQuotient (l := l) N m →* (𝓜.C.F ≃ₐ[Ω] 𝓜.C.F)) (ρ' : KummerGaloisGroup 𝓕 m →* (𝓩.C.F ≃ₐ[Ω] 𝓩.C.F))
        (φ : KummerQuotient (l := l) N m →* KummerGaloisGroup 𝓕 m), AreLevelModelsLinked 𝓕 μ θ m 𝓜 𝓩 j j' ρ ρ' φ

def IsNonvanishingOnEigenpart {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (m s : ℕ) (χ : KummerQuotient (l := l) N m →* Ωˣ)
    (φm : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →+
      B.Pic k (fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)))
    (act : N → B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)))
    (hZE : KummerRadicalExtensionField 𝓕 m ≤ fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)) [Fintype (KummerQuotient (l := l) N m)]
    (x : B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) : Prop :=
  ∀ x₁ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l,
    (x₁ : B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) =
      ∑ q : KummerQuotient (l := l) N m, rm l s χ q • B.Pic.push (act q.out) x →
    ph (IntermediateField.inclusion hZE) (φm x₁) ≠ 0

def HasAvoidingCharacter {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) : Prop :=
  ∀ τ : Finset (Fin (2 * 𝓕.M.C.g) → ℤ_[l]), 0 ∉ τ →
    ∃ (m : ℕ) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (s : ℕ), 1 ≤ s ∧ s ≤ m ∧ (∀ t, ‖(l : ℚ_[l]) ^ m * v t‖ ≤ 1) ∧
      (∀ t ∈ τ, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) ∧ (∃ X₀ : 𝓕.T₀.M, ZarhinThetaJacobians.cl 𝓕.T₀ X₀ = 𝓕.ι₀ v) ∧
      ∃ χ : KummerQuotient (l := l) N m →* Ωˣ,
        (∀ g : N, χ (QuotientGroup.mk g) = RootOfUnityUnitMap μ (PadicDotProduct θ g v)) ∧ orderOf χ = l ^ s ∧
        ∀ (φm : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →+
            B.Pic k (fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m))),
          (∀ x' x, 𝒯.IsKummerRelated l (KummerCharacterKernel₂ (l := l) N m) x'.1 x ↔ φm x' = x) →
        ∀ act : N → B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)),
          (∀ g : N, IsRestrictedAction 𝒯.ρ' (g : 𝒯.Pg) (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)) (act g)) →
        ∀ (hZE : KummerRadicalExtensionField 𝓕 m ≤ fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)) [Fintype (KummerQuotient (l := l) N m)],
          ∃ x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l,
            IsNonvanishingOnEigenpart 𝓕 m s χ φm act hZE x

def HasLevelMorphism {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N) (μ : ℚ_[l] →+ Additive kˣ)
    (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])) : Prop :=
  ∀ (m : ℕ) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (s : ℕ) (χ : KummerQuotient (l := l) N m →* Ωˣ),
    1 ≤ s → s ≤ m → (∀ t, ‖(l : ℚ_[l]) ^ m * v t‖ ≤ 1) →
    (∀ g : N, χ (QuotientGroup.mk g) = RootOfUnityUnitMap μ (PadicDotProduct θ g v)) → orderOf χ = l ^ s →
  ∀ (𝓜 : CurveModelData k Ω (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) (𝓩 : CurveModelData k Ω (KummerRadicalExtensionField 𝓕 m)), 𝓜.ok → 𝓩.ok →
  ∀ (j : 𝓕.M.C.F →ₐ[Ω] 𝓜.C.F) (j' : 𝓕.Zm.C.F →ₐ[Ω] 𝓩.C.F)
    (ρ : KummerQuotient (l := l) N m →* (𝓜.C.F ≃ₐ[Ω] 𝓜.C.F)) (ρ' : KummerGaloisGroup 𝓕 m →* (𝓩.C.F ≃ₐ[Ω] 𝓩.C.F))
    (φ : KummerQuotient (l := l) N m →* KummerGaloisGroup 𝓕 m), AreLevelModelsLinked 𝓕 μ θ m 𝓜 𝓩 j j' ρ ρ' φ →
  ∀ (φm : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →+
      B.Pic k (fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m))),
    (∀ x' x, 𝒯.IsKummerRelated l (KummerCharacterKernel₂ (l := l) N m) x'.1 x ↔ φm x' = x) →
  ∀ act : N → B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)),
    (∀ g : N, IsRestrictedAction 𝒯.ρ' (g : 𝒯.Pg) (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m)) (act g)) →
  ∀ (hZE : KummerRadicalExtensionField 𝓕 m ≤ fx k 𝒯.ρ (KummerCharacterKernel₂ (l := l) N m)) [Fintype (KummerQuotient (l := l) N m)]
    [Fintype (KummerGaloisGroup 𝓕 m)]
    (x : B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))),
    x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (KummerCharacterKernel₂ (l := l) N m))) l →
    IsNonvanishingOnEigenpart 𝓕 m s χ φm act hZE x →
    ∃ (P : 𝓩.C.CurvePlace₂) (X : 𝓜.C.Dv), 𝓩.C.IsGenericPointOver (k0 k k Ω) P ∧ Cor k 𝓜.C P ρ (ρ'.comp φ) (rm l s χ) X

end FWcut

def KummerCharacterDataExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∃ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])), IsKummerCharacterData 𝓕 μ θ

def KummerRadicalAction : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])),
      IsKummerCharacterData 𝓕 μ θ → IsKummerRadicalAction 𝓕 μ θ

def LevelModelsExist₂ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])),
      IsKummerCharacterData 𝓕 μ θ → IsKummerRadicalAction 𝓕 μ θ → HasLevelModels 𝓕 μ θ

def AvoidingCharacterExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])),
      IsKummerCharacterData 𝓕 μ θ → IsKummerRadicalAction 𝓕 μ θ → HasLevelModels 𝓕 μ θ → HasAvoidingCharacter 𝓕 μ θ

def LevelMorphismExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])),
      IsKummerCharacterData 𝓕 μ θ → IsKummerRadicalAction 𝓕 μ θ → HasLevelMorphism 𝓕 μ θ

theorem equivariantJacobianMapProperty_of_levelMorphismExists (hA : KummerCharacterDataExists) (hB : KummerRadicalAction) (hC : LevelModelsExist₂) (hLA : AvoidingCharacterExists)
    (hLB : LevelMorphismExists) : EquivariantJacobianMapProperty := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN 𝓕 h𝓕 τ hτ
  obtain ⟨μ, θ, hTA⟩ := hA p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕
  have hTB := hB p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hTA
  have hTC := hC p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hTA hTB
  obtain ⟨m, v, s, hs1, hsm, hvm, hτv, ⟨X₀, hX₀⟩, χ, hχ, hord, hrest⟩ := hLA p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hTA hTB hTC τ hτ
  obtain ⟨⟨𝓜, h𝓜⟩, ⟨𝓩, h𝓩⟩, hmod⟩ := hTC m
  obtain ⟨j, j', ρ, ρ', φ, hLk⟩ := hmod 𝓜 𝓩 h𝓜 h𝓩
  have hTA' := hTA
  obtain ⟨-, -, -, -, -, -, -, hfin, hcomm, hφm⟩ := hTA
  have hTB' := hTB
  obtain ⟨-, -, hZE, -, -, -, hGal, -, -, -, -, hact⟩ := hTB
  letI : Fintype (KummerQuotient (l := l) N m) := @Fintype.ofFinite _ (hfin m)
  letI : Fintype (KummerGaloisGroup 𝓕 m) := @Fintype.ofFinite _ (hGal m).1
  obtain ⟨φm, hφm'⟩ := hφm m
  choose act hact' using hact m
  obtain ⟨x, hx, hNz⟩ := hrest φm hφm' act hact' (hZE m)
  obtain ⟨P, X, hP, hCor⟩ := hLB p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hTA' hTB' m v s χ hs1 hsm hvm hχ hord 𝓜 𝓩 h𝓜 h𝓩 j j' ρ ρ' φ hLk
    φm hφm' act hact' (hZE m) x hx hNz
  obtain ⟨hinj, -, hcov, hcov', -, -, -, -, hψ, hKx⟩ := hLk
  obtain ⟨a, ha⟩ := (hGal m).2.1
  refine ⟨KummerQuotient (l := l) N m, KummerGaloisGroup 𝓕 m,
    { (inferInstance : Group (KummerQuotient (l := l) N m)) with mul_comm := hcomm m }, inferInstance,
    { (inferInstance : Group (KummerGaloisGroup 𝓕 m)) with mul_comm := (hGal m).2.2.1 }, inferInstance,
    φ, 𝓜.C, 𝓩.C, j, j', ρ, ρ', χ, s, v, X₀, P, X, hinj, ⟨a, by rw [← Nat.card_eq_fintype_card]; exact ha⟩,
    h𝓜.2.1, h𝓩.2.1, hcov, hcov', hs1, hord, hτv, hX₀, hKx v X₀ χ hvm hX₀ hχ, hψ, hP, hCor⟩

end PadicSections.G.Mv

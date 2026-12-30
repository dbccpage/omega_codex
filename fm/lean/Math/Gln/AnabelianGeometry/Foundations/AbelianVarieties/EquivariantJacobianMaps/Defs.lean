import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Assembly

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Q

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def IsEquivariantJacobianMap (C C' : Cv k Ω) (T T' : ThetaVarietyData k Ω) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)) {G G' : Type} [Group G] [Fintype G] [Group G']
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G') (ε : G → ℤ)
    (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') : Prop :=
  v ∈ ZarhinThetaJacobians.Hom k T T' ∧ v ≠ 0 ∧
  (∀ (g : G) (X X₁ : T.M) (Y Y₁ : T'.M),
    (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
    (i' Y₁ : C'.Dv) = B.HDiv.push (ka (ρ' (φ g))) (i' Y : C'.Dv) →
    v (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' Y → v (ZarhinThetaJacobians.cl T X₁) = ZarhinThetaJacobians.cl T' Y₁) ∧
  ∀ (X : T.M) (Xs : G → T.M), (∀ g, (i (Xs g) : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv)) →
    v (ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g)) = Fintype.card G • v (ZarhinThetaJacobians.cl T X)

def IsEquivariantCurveToJacobianMap (C C' : Cv k Ω) (T : ThetaVarietyData k Ω) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) {G G' : Type} [Group G]
    [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G')
    (ε : G → ℤ) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  Mor k C' T π ∧ π C'.inf = 0 ∧ (∃ V V' : C'.CurvePlace₂, π V ≠ π V') ∧
  (∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
    (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
    π (B.HPlace.push (ka (ρ' (φ g))) V) - π (B.HPlace.push (ka (ρ' (φ g))) V') = ZarhinThetaJacobians.cl T X₁) ∧
  ∀ (V V' : C'.CurvePlace₂) (X : T.M) (Xs : G → T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
    (∀ g, (i (Xs g) : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv)) →
    ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) = Fintype.card G • ZarhinThetaJacobians.cl T X

end Q

def JacobianMapExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (μ : ℚ_[l] →+ Additive kˣ) (θ : N →* Multiplicative (Fin (2 * 𝓕.M.C.g) → ℤ_[l])),
      IsKummerCharacterData 𝓕 μ θ → IsKummerRadicalAction 𝓕 μ θ →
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
  ∀ (T : ThetaVarietyData k Ω) (Φ : 𝓜.C.Frm) (d : 𝓜.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω 𝓜.C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω 𝓜.C.F)), 𝓜.C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k 𝓜.C.g →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : 𝓩.C.Frm) (d' : 𝓩.C.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω 𝓩.C.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω 𝓩.C.F)), 𝓩.C.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' → T'.IsThetaVariety p k 𝓩.C.g →
    ∃ v, IsEquivariantJacobianMap 𝓜.C 𝓩.C T T' i i' ρ ρ' φ (rm l s χ) v

def CurveMapOfJacobianMap : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
  ∀ (G G' : Type) [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G'), (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ ε : G → ℤ,
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' → T'.IsThetaVariety p k C'.g →
  ∀ v, IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v → ∃ π, IsEquivariantCurveToJacobianMap C C' T i ρ ρ' φ ε π

def CurveMapPoints : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
  ∀ (G G' : Type) [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G'), (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ ε : G → ℤ,
  ∀ π, IsEquivariantCurveToJacobianMap C C' T i ρ ρ' φ ε π →
    ∃ (P : C'.CurvePlace₂) (X : C.Dv), C'.IsGenericPointOver (k0 k k Ω) P ∧ Cor k C P ρ (ρ'.comp φ) ε X

theorem levelMorphismExists_of_jacobianMapExists (hJac : Jac) (h1 : JacobianMapExists) (h2 : CurveMapOfJacobianMap) (h3 : CurveMapPoints) :
    LevelMorphismExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN 𝓕 h𝓕 μ θ hA hB m v s χ hs1 hsm hvm hχ hord
    𝓜 𝓩 h𝓜 h𝓩 j j' ρ ρ' φ hLk φm hφm act hact hZE _ _ x hx hNz
  have hp : p.Prime := Fact.out
  obtain ⟨T, ⟨Φ, d, η, i, hJ⟩, hT⟩ := hJac p k k Ω hp hU2 𝓜.C h𝓜.2.1
  obtain ⟨T', ⟨Φ', d', η', i', hJ'⟩, hT'⟩ := hJac p k k Ω hp hU2 𝓩.C h𝓩.2.1
  obtain ⟨w, hw⟩ := h1 p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hA hB m v s χ hs1 hsm hvm hχ hord
    𝓜 𝓩 h𝓜 h𝓩 j j' ρ ρ' φ hLk φm hφm act hact hZE x hx hNz T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT'
  obtain ⟨-, -, hcov, hcov', -⟩ := hLk
  have hAu : ∀ g, ρ g ∈ RationalAutomorphisms k 𝓜.C := hcov.2.2.2.1
  have hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k 𝓩.C := hcov'.2.2.2.1
  obtain ⟨π, hπ⟩ := h2 p k Ω hp hU2 𝓜.C 𝓩.C h𝓜.2.1 h𝓩.2.1 T Φ d η i hJ hT _ _ ρ ρ' φ hAu hAu'
    (rm l s χ) T' Φ' d' η' i' hJ' hT' w hw
  exact h3 p k Ω hp hU2 𝓜.C 𝓩.C h𝓜.2.1 h𝓩.2.1 T Φ d η i hJ hT _ _ ρ ρ' φ hAu hAu' (rm l s χ) π hπ

end PadicSections.G.Mv

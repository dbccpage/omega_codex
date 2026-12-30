import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.DeckTransformation
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithmFrobeniusStatements

open Matrix

namespace PadicSections
namespace B

def IsBicontinuousMulAut {Fg : Type} [Group Fg] [TopologicalSpace Fg] (β : MulAut Fg) : Prop :=
  Continuous (β : Fg → Fg) ∧ Continuous ((β⁻¹ : MulAut Fg) : Fg → Fg)

structure ContinuousAutomorphismCorner (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (ab : Fg → S9T p g) where
  gr : Type
  [addCommGroup₂ : AddCommGroup gr]
  [continuousGradedModule : Module ℤ_[p] gr]
  cor : MulAut Fg → (S9T p g →ₗ[ℤ_[p]] gr)
  ad : S9T p g →ₗ[ℤ_[p]] (S9T p g →ₗ[ℤ_[p]] gr)
  tw : MulAut Fg → (gr →ₗ[ℤ_[p]] gr)
  cor_mul : ∀ β₁ β₂ : MulAut Fg, IsBicontinuousMulAut β₁ → IsBicontinuousMulAut β₂ → (∀ f, ab (β₁ f) = ab f) →
    (∀ f, ab (β₂ f) = ab f) → cor (β₁ * β₂) = cor β₁ + cor β₂
  cor_conj : ∀ t, cor (MulAut.conj t) = ad (ab t)
  ad_inj : Function.Injective ad
  cor_zero : ∀ β : MulAut Fg, IsBicontinuousMulAut β → (∀ f, ab (β f) = ab f) → cor β = 0 →
    ∀ f, f⁻¹ * β f ∈ ClosedLowerCentralThird Fg
  tw_mul : ∀ θ₁ θ₂, IsBicontinuousMulAut θ₁ → IsBicontinuousMulAut θ₂ → tw (θ₁ * θ₂) = tw θ₁ ∘ₗ tw θ₂
  tw_conj : ∀ t, tw (MulAut.conj t) = LinearMap.id
  equiv : ∀ (θ : MulAut Fg) (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsBicontinuousMulAut θ →
    (∀ f, ab (θ f) = M *ᵥ ab f) →
    (∀ β : MulAut Fg, IsBicontinuousMulAut β → (∀ f, ab (β f) = ab f) → ∀ v,
      cor (θ * β * θ⁻¹) (M *ᵥ v) = tw θ (cor β v)) ∧
    ∀ u v, ad (M *ᵥ u) (M *ᵥ v) = tw θ (ad u v)

attribute [instance] ContinuousAutomorphismCorner.addCommGroup₂ ContinuousAutomorphismCorner.continuousGradedModule

def IsContinuousDeckTransformation {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (ab : Fg → S9T p g)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δ : MulAut Fg) : Prop :=
  IsDeckTransformationWithCocycle α ab Dt (q ^ m) δ ∧ IsBicontinuousMulAut δ ∧ δ ^ (q ^ m) = 1

def CornerModuleIdempotentConditionCts {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] {ab : Fg → S9T p g} (Cr : ContinuousAutomorphismCorner p g Fg ab) (α : AbsGaloisGroup k →* MulAut Fg)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (P : Subgroup (AbsGaloisGroup k))
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δ : MulAut Fg) : Prop :=
  ∀ M : Submodule ℤ_[p] (S9T p g →ₗ[ℤ_[p]] Cr.gr),
    (∀ σ ∈ P, ∀ L ∈ M, Cr.tw (α σ) ∘ₗ L ∘ₗ Matrix.toLin' (ρ σ⁻¹) ∈ M) →
    ∀ (L₁ : S9T p g →ₗ[ℤ_[p]] Cr.gr) (u₁ u : S9T p g),
      Cr.tw δ ∘ₗ L₁ ∘ₗ Matrix.toLin' (Dt ^ (q ^ m - 1)) = L₁ → HasNoPrimitiveComponent q m Dt u₁ →
      MemPrimitivePart q m Dt u → L₁ + Cr.ad u₁ + Cr.ad u ∈ M → Cr.ad u ∈ M

def InnerCornersFormSubmoduleCts {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] {ab : Fg → S9T p g} (Cr : ContinuousAutomorphismCorner p g Fg ab) (α' : AbsGaloisGroup k →* MulAut Fg)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Prop :=
  ∀ (a : ℤ_[p]) (γ : AbsGaloisGroup k), ρ γ = 1 →
    ∃ γ', ρ γ' = 1 ∧ Cr.cor (α' γ') = a • Cr.cor (α' γ)

def PrimitiveStableSubmoduleExclusion (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m d : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) : Prop :=
  ∀ W' : Submodule ℚ_[p] (Fin g × Bool → ℚ_[p]), W' ≠ ⊥ →
      (∀ v ∈ W', (fun i => algebraMap ℚ_[p] (PadicAlgCl p) (v i)) ∈ PrimitiveSubmodule q m d w) →
      (∀ γ, ∀ v ∈ W', (ρ γ).map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ v ∈ W', Dt.map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ al : ℤ_[p],
        (∀ v ∈ W', (ρ h).map PadicInt.Coe.ringHom *ᵥ v = (al : ℚ_[p]) • v) ∧ al ^ 2 = χ h) →
      False

def SectionClassesContinuity {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Prop :=
  Continuous ρ ∧ (∀ i, Continuous fun γ => ab (c i γ)) ∧
    ∀ a : ℕ, ∃ U : Subgroup Fg, U.Normal ∧ IsOpen (U : Set Fg) ∧
      ∀ f ∈ U, ∀ idx, (p : ℤ_[p]) ^ a ∣ ab f idx

def KummerConditionOnKernel {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] (S : Finset ℕ) {Fg : Type}
    [Group Fg] [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → S9T p g) (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δ : MulAut Fg) : Prop :=
  ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    ∃ (ε : ℤ_[p]) (κ : ℕ → AbsGaloisGroup k → S9T p g), ε ^ 2 = 1 ∧ (∀ i, Continuous (κ i)) ∧
      (∀ i γ h, κ i (γ * h) = κ i γ + ρ γ *ᵥ κ i h) ∧ (∀ i γ, MemPrimitivePart q m Dt (κ i γ)) ∧
      (∀ i γ, ρ γ = 1 → ∀ ξ : Fg,
        (∀ f, α γ ((δ ^ q ^ (m - 1)) f) = ξ * (δ ^ q ^ (m - 1)) (α γ f) * ξ⁻¹) →
        κ i γ = ε • ((q : ℤ_[p]) • (ab (c (φ i) γ) + ab ξ - Dt ^ q ^ (m - 1) *ᵥ ab (c (φ i) γ)))) ∧
      ¬ (∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i → ∃ t : S9T p g, ∀ γ : AbsGaloisGroup k,
          (∃ M, ρ γ = 1 + (p : ℤ_[p]) • M) → ∀ idx, (p : ℤ_[p]) ^ a ∣ (κ i γ - (ρ γ *ᵥ t - t)) idx)

def DeckCocycleNormKummerRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] [CharZero k] (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → S9T p g) (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    IsContinuousDeckTransformation α ab Dt q m δ → SectionClassesContinuity c ab ρ → NoMapToPrimitivePartModP ρ P Dt q m →
    KummerConditionOnKernel S α c ab ρ Dt q m δ → DeckCocycleKummerRigidity S α c ab ρ Dt q m δ

def InnerPrimitiveModuleStableCts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    IsContinuousDeckTransformation α ab Dt q m δ → CornerModuleIdempotentConditionCts Cr α ρ P Dt q m δ →
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    InnerCornersFormSubmoduleCts Cr α' ρ →
    ∃ Wl : Submodule ℤ_[p] (S9T p g), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
      (∀ u ∈ Wl, L9_ext u ∈ PrimitiveSubmodule q m d w) ∧ (∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) ∧
      (Wl = ⊥ → ∀ γ, ρ γ = 1 → ∀ ξ : Fg, (∀ f, α' γ (δ f) = ξ * δ (α' γ f) * ξ⁻¹) →
        HasNoPrimitiveComponent q m Dt (ab ξ))

def DeckCocyclePrimitivePartCts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] [CharZero k] (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    IsContinuousDeckTransformation α ab Dt q m δ → SectionClassesContinuity c ab ρ → DeckCocycleKummerRigidity S α c ab ρ Dt q m δ → NoMapToPrimitivePartModP ρ P Dt q m →
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    (∀ γ, ρ γ = 1 → ∀ ξ : Fg, (∀ f, α' γ (δ f) = ξ * δ (α' γ f) * ξ⁻¹) →
        HasNoPrimitiveComponent q m Dt (ab ξ)) → False

theorem deckCocyclePrimitivePartCts_of_primitivePart (h : DeckCocyclePrimitivePart) : DeckCocyclePrimitivePartCts := by
  intro p _ g k _ _ S Fg _ _ _ x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ hI hW hDk _ hKu hW1
    c₀ α' φ hL h0
  exact h p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ hI hW hDk.1 hKu hW1 c₀ α' φ hL h0

end B
end PadicSections

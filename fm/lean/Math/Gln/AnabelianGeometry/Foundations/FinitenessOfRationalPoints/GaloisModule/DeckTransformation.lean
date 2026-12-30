import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData

open Matrix

namespace PadicSections
namespace B

abbrev S9T (p : ℕ) [Fact p.Prime] (g : ℕ) := Fin g × Bool → ℤ_[p]

def MemPrimitivePart {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (v : S9T p g) : Prop :=
  ∑ i ∈ Finset.range q, (Dt ^ (i * q ^ (m - 1))) *ᵥ v = 0

def HasNoPrimitiveComponent {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (v : S9T p g) : Prop :=
  (q : ℤ_[p]) • v = ∑ i ∈ Finset.range q, (Dt ^ (i * q ^ (m - 1))) *ᵥ v

def HasNoFixedComponent {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (v : S9T p g) : Prop :=
  ∑ i ∈ Finset.range (q ^ m), (Dt ^ i) *ᵥ v = 0

def ClosedLowerCentralThird (Fg : Type) [Group Fg] [TopologicalSpace Fg] : Set Fg :=
  closure (((⊤ : Subgroup Fg).lowerCentralSeries 2) : Set Fg)

def IsDeckTransformation {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    (α : AbsGaloisGroup k →* MulAut Fg) (ab : Fg → S9T p g)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (n : ℕ) (δ : MulAut Fg) : Prop :=
  (∀ f, ab (δ f) = Dt *ᵥ ab f) ∧ (∀ γ, ∃ ξ : Fg, ∀ f, α γ (δ f) = ξ * δ (α γ f) * ξ⁻¹) ∧
    ∃ d : Fg, ∀ f, (δ ^ n) f = d * f * d⁻¹

structure AutomorphismCorner (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (ab : Fg → S9T p g) where
  gr : Type
  [addCommGroup₂ : AddCommGroup gr]
  [gradedModule₃ : Module ℤ_[p] gr]
  cor : MulAut Fg → (S9T p g →ₗ[ℤ_[p]] gr)
  ad : S9T p g →ₗ[ℤ_[p]] (S9T p g →ₗ[ℤ_[p]] gr)
  tw : MulAut Fg → (gr →ₗ[ℤ_[p]] gr)
  cor_mul : ∀ β₁ β₂ : MulAut Fg, (∀ f, ab (β₁ f) = ab f) → (∀ f, ab (β₂ f) = ab f) →
    cor (β₁ * β₂) = cor β₁ + cor β₂
  cor_conj : ∀ t, cor (MulAut.conj t) = ad (ab t)
  ad_inj : Function.Injective ad
  cor_zero : ∀ β : MulAut Fg, (∀ f, ab (β f) = ab f) → cor β = 0 → ∀ f, f⁻¹ * β f ∈ ClosedLowerCentralThird Fg
  tw_mul : ∀ θ₁ θ₂, tw (θ₁ * θ₂) = tw θ₁ ∘ₗ tw θ₂
  tw_conj : ∀ t, tw (MulAut.conj t) = LinearMap.id
  equiv : ∀ (θ : MulAut Fg) (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ f, ab (θ f) = M *ᵥ ab f) →
    (∀ β : MulAut Fg, (∀ f, ab (β f) = ab f) → ∀ v, cor (θ * β * θ⁻¹) (M *ᵥ v) = tw θ (cor β v)) ∧
    ∀ u v, ad (M *ᵥ u) (M *ᵥ v) = tw θ (ad u v)

attribute [instance] AutomorphismCorner.addCommGroup₂ AutomorphismCorner.gradedModule₃

def IsDeckTransformationWithCocycle {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    (α : AbsGaloisGroup k →* MulAut Fg) (ab : Fg → S9T p g)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (n : ℕ) (δ : MulAut Fg) : Prop :=
  IsDeckTransformation α ab Dt n δ ∧ (∀ z : Fg, (∀ f, z * f = f * z) → z = 1) ∧
    ∃ ξ : AbsGaloisGroup k → Fg, Continuous (fun γ => ab (ξ γ)) ∧
      ∀ γ f, α γ (δ f) = ξ γ * δ (α γ f) * (ξ γ)⁻¹

def IsUnramifiedSectionLimit {k : Type} [Field k] (S : Finset ℕ) {Fg : Type} [Group Fg] [TopologicalSpace Fg]
    (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg) (c₀ : AbsGaloisGroup k → Fg)
    (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ) : Prop :=
  IsCocycle α c₀ ∧ IsConjugatedByCocycle α α' c₀ ∧ StrictMono φ ∧
    (∀ U : Subgroup Fg, U.Normal → IsOpen (U : Set Fg) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) ∧
    (∀ σ ∈ InertiaElementsOver₂ k {r | r ∉ S}, c₀ σ = 1 ∧ α' σ = 1)

def CornerModuleIdempotentCondition {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] {ab : Fg → S9T p g} (Cr : AutomorphismCorner p g Fg ab) (α : AbsGaloisGroup k →* MulAut Fg)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (P : Subgroup (AbsGaloisGroup k))
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δ : MulAut Fg) : Prop :=
  ∀ M : Submodule ℤ_[p] (S9T p g →ₗ[ℤ_[p]] Cr.gr),
    (∀ σ ∈ P, ∀ L ∈ M, Cr.tw (α σ) ∘ₗ L ∘ₗ Matrix.toLin' (ρ σ⁻¹) ∈ M) →
    ∀ (L₁ : S9T p g →ₗ[ℤ_[p]] Cr.gr) (u₁ u : S9T p g),
      Cr.tw δ ∘ₗ L₁ ∘ₗ Matrix.toLin' (Dt ^ (q ^ m - 1)) = L₁ → HasNoPrimitiveComponent q m Dt u₁ →
      MemPrimitivePart q m Dt u → L₁ + Cr.ad u₁ + Cr.ad u ∈ M → Cr.ad u ∈ M

def InnerCornersFormSubmodule {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] {Fg : Type} [Group Fg]
    [TopologicalSpace Fg] {ab : Fg → S9T p g} (Cr : AutomorphismCorner p g Fg ab) (α' : AbsGaloisGroup k →* MulAut Fg)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Prop :=
  ∀ (a : ℤ_[p]) (γ : AbsGaloisGroup k), ρ γ = 1 →
    ∃ γ', ρ γ' = 1 ∧ Cr.cor (α' γ') = a • Cr.cor (α' γ)

noncomputable def ScaledPrimitiveProjection {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (v : S9T p g) : S9T p g :=
  (q : ℤ_[p]) • v - ∑ i ∈ Finset.range q, (Dt ^ (i * q ^ (m - 1))) *ᵥ v

def DeckCocycleKummerRigidity {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k] (S : Finset ℕ) {Fg : Type}
    [Group Fg] [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → S9T p g) (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δ : MulAut Fg) : Prop :=
  ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    (∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i → ∃ t : S9T p g, ∀ γ : AbsGaloisGroup k,
      (∃ M, ρ γ = 1 + (p : ℤ_[p]) • M) → ∀ ξ : Fg, (∀ f, α γ (δ f) = ξ * δ (α γ f) * ξ⁻¹) →
      ∀ idx, (p : ℤ_[p]) ^ a ∣ (ScaledPrimitiveProjection q m Dt (ab (c (φ i) γ) + ab ξ - Dt *ᵥ ab (c (φ i) γ)) -
        ScaledPrimitiveProjection q m Dt (ρ γ *ᵥ t - t)) idx) → False

def NoMapToPrimitivePartModP {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (P : Subgroup (AbsGaloisGroup k))
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) : Prop :=
  ∀ φ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] →+ (Fin g × Bool → ZMod p),
    (∀ X, φ X ∈ Set.range fun v : {v : S9T p g // MemPrimitivePart q m Dt v} =>
      fun i => PadicInt.toZMod ((v : S9T p g) i)) →
    (∀ σ ∈ P, ∀ X, φ (ρ σ * X * ρ σ⁻¹) = (ρ σ).map PadicInt.toZMod *ᵥ φ X) →
    ∀ X, X * Dt = Dt * X → φ X = 0

def StableSubmoduleExclusion (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Prop :=
  ∀ W' : Submodule ℚ_[p] (Fin g × Bool → ℚ_[p]), W' ≠ ⊥ →
      (∀ γ, ∀ v ∈ W', (ρ γ).map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ v ∈ W', Dt.map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ al : ℤ_[p],
        (∀ v ∈ W', (ρ h).map PadicInt.Coe.ringHom *ᵥ v = (al : ℚ_[p]) • v) ∧ al ^ 2 = χ h) →
      False

def InnerPrimitiveModuleStable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg)
    (Cr : AutomorphismCorner p g Fg ab),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    IsDeckTransformationWithCocycle α ab Dt (q ^ m) δ → CornerModuleIdempotentCondition Cr α ρ P Dt q m δ →
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    InnerCornersFormSubmodule Cr α' ρ →
    ∃ Wl : Submodule ℤ_[p] (S9T p g), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
      (∀ u ∈ Wl, L9_ext u ∈ PrimitiveSubmodule q m d w) ∧ (∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) ∧
      (Wl = ⊥ → ∀ γ, ρ γ = 1 → ∀ ξ : Fg, (∀ f, α' γ (δ f) = ξ * δ (α' γ f) * ξ⁻¹) →
        HasNoPrimitiveComponent q m Dt (ab ξ))

def DeckCocyclePrimitivePart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    IsDeckTransformationWithCocycle α ab Dt (q ^ m) δ → DeckCocycleKummerRigidity S α c ab ρ Dt q m δ → NoMapToPrimitivePartModP ρ P Dt q m →
    ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ), IsUnramifiedSectionLimit S α c c₀ α' φ →
    (∀ γ, ρ γ = 1 → ∀ ξ : Fg, (∀ f, α' γ (δ f) = ξ * δ (α' γ f) * ξ⁻¹) →
        HasNoPrimitiveComponent q m Dt (ab ξ)) → False

theorem galOut_of_deckTransformation (h1 : InnerPrimitiveModuleStable) (h2 : DeckCocyclePrimitivePart) (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type)
    [Field k] (S : Finset ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y)
    (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg)
    (Cr : AutomorphismCorner p g Fg ab)
    (hI : W_In p g k S Fg x α Y pt c ab ρ Dt B χ) (hW : WildOut p g k ρ χ q m m0 Dt ζ P d κ w)
    (hNO : StableSubmoduleExclusion p g k ρ χ Dt) (hDk : IsDeckTransformationWithCocycle α ab Dt (q ^ m) δ)
    (hId : CornerModuleIdempotentCondition Cr α ρ P Dt q m δ)
    (hCl : ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ),
      IsUnramifiedSectionLimit S α c c₀ α' φ → InnerCornersFormSubmodule Cr α' ρ)
    (hKu : DeckCocycleKummerRigidity S α c ab ρ Dt q m δ) (hW1 : NoMapToPrimitivePartModP ρ P Dt q m) :
    GalOut p g k S Fg α c ab ρ χ q m d Dt w := by
  refine ⟨hNO, fun c₀ α' φ l1 l2 l3 l4 l5 => ?_⟩
  have hL : IsUnramifiedSectionLimit S α c c₀ α' φ := ⟨l1, l2, l3, l4, l5⟩
  obtain ⟨Wl, hi, hv, hs, h0⟩ := h1 p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ Cr
    hI hW hDk hId c₀ α' φ hL (hCl c₀ α' φ hL)
  refine ⟨Wl, hi, hv, hs, fun hb => ?_⟩
  exact h2 p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ hI hW hDk hKu hW1 c₀ α' φ hL
    (h0 hb)

end B
end PadicSections

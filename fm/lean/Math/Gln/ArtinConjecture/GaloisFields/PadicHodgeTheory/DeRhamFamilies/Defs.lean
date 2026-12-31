import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
set_option autoImplicit false

open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct

namespace ArtinGalois.DeRhamFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Coh
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

def dualExpKernel (f : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f) :
    Submodule (Qp p) (Z1 H ρ) :=
  (Submodule.span (Qp p) {c | KerExpStar H ρ (idem p f τ) c}).comap (Z1 H ρ).subtype

def deRhamInvariants (f : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f) :
    Submodule (Qp p) (BdRScalarExtension p ⊗[Qp p] U) :=
  Submodule.span (Qp p) {x | idem p f τ • x = x ∧ ∀ g ∈ H, deRhamTensorRep ρ g x = x}

def DeRhamAt (f : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f) : Prop :=
  Module.finrank (Qp p) (deRhamInvariants f H ρ τ) = H.index / f * Module.finrank (Qp p) U

def IsDeRham (f : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∀ τ : ZMod f, DeRhamAt f H ρ τ

def Tri {n : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (η : Fin n → Γ p → (Qp p)ˣ) : Prop :=
  ∃ b : Module.Basis (Fin n) (Qp p) U, ∀ g ∈ H,
    (LinearMap.toMatrix b b (ρ g)).BlockTriangular id ∧ ∀ i, LinearMap.toMatrix b b (ρ g) i i = η i g

def ext (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) : Γ p → Module.End (Qp p) (U × Qp p) :=
  fun g => LinearMap.prod ((ρ g).comp (LinearMap.fst _ _ _) + (LinearMap.snd _ _ _).smulRight (c g))
    (LinearMap.snd _ _ _)

def WtOver (f : ℕ) (μ : Γ p → (Qp p)ˣ) (τ : ZMod f) (P : ℤ → Prop) : Prop :=
  ∀ s, Over f s τ → ∃ m : ℤ, P m ∧ wt μ s = m

def WtAll (μ : Γ p → (Qp p)ˣ) (P : ℤ → Prop) : Prop := ∀ s, ∃ m : ℤ, P m ∧ wt μ s = m
end Coh

section Nodes7
def ExpRank : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    0 < f → IsExt f H → IsRep H ρ → Tri H ρ η → (∀ i, Generic H (ofChar (η i))) →
    DeRhamAt f H ρ τ → (∀ i, WtOver f (η i) τ (· ≤ 0)) →
      Module.finrank (Qp p) (Z1 H ρ ⧸ dualExpKernel f H ρ τ) = H.index / f * Module.finrank (Qp p) U

def DeRhamExtensionNegativeWeights : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsExt f H → IsRep H ρ → Tri H ρ η → (∀ i, IsCrys H (ofChar (η i))) →
    (∀ i, Generic H (ofChar (η i))) → (∀ i, WtAll (η i) (· < 0)) →
      ∀ c ∈ Z1 H ρ, IsDeRham f H (ext ρ c) → c ∈ B1 H ρ

def CrystallineExtensionPositiveWeights : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsExt f H → IsRep H ρ → Tri H ρ η → IsCrys H ρ →
    (∀ i, Generic H (ofChar (η i))) → (∀ i, WtAll (η i) (0 < ·)) →
      ∀ c ∈ Z1 H ρ, IsCrys H (ext ρ c)

def DeRhamSuccessiveExtCrystallineChars : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsExt f H → IsRep H ρ → Tri H ρ η → (∀ i, IsCrys H (ofChar (η i))) →
    (∀ i j, Generic H (ofChar (η i / η j))) → IsDeRham f H ρ → IsCrys H ρ

def DeRhamFamilyPropositionA : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.P8_2 q

def DeRhamFamilyPropositionB : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.P9_2 q

def DeRhamFamilyTheorem : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.PadicPeriodTheorem q

def DeRhamFamilyPropositionC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.P8_3 q
end Nodes7

section Sub
open Classical
variable {V : Type} [AddCommGroup V] [Module (Qp p) V]

def restr (W : Submodule (Qp p) V) (ρ : Γ p → Module.End (Qp p) V) : Γ p → Module.End (Qp p) W :=
  fun g => if h : ∀ x ∈ W, ρ g x ∈ W then (ρ g).restrict h else 0

def Stable (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) V) (W : Submodule (Qp p) V) : Prop :=
  ∀ g ∈ H, ∀ x ∈ W, ρ g x ∈ W
end Sub

def FamFibre : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ)
    (χ : Chars p σ), 0 < f → IsRep L.H ρ → Tri L.H ρ η →
    (∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) →
      ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)), ∃ c' : Chars p σ → Γ p → U,
        IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) c' ∧ c - c' χ ∈ B1 L.H (twist ρ (L.μ χ))

section Std
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {f N : ℕ} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {B : Boundary p C} {D : Seed p f N} {ρ : Γ p → Matrix (Fin N) (Fin N) A}

def Grades {U : Type} [AddCommGroup U] [Module (Qp p) U] {σ : Type} [Fintype σ] (H : Subgroup (Γ p))
    (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p]) (ρU : Γ p → Module.End (Qp p) U) (r : ℕ)
    (h : (Chars p σ → Γ p → U) → ZMod f → Fin r → MvPowerSeries σ B.F) (χ : Chars p σ)
    (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ p → U) →ₗ[Qp p] ZMod f → Fin r → Qp p) : Prop :=
  (∀ᶠ n in atTop, IsGraded H (twist ρU (along π (B.θ ℓ n * χ))) n (κ n)) ∧
    ∀ c, IsFamily H π ρU c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
      algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

def rW (W : Submodule (Qp p) (Fin N → A)) (μ : Γ p → (Qp p)ˣ) : Γ p → Module.End (Qp p) W :=
  restr W (twist (ofMatrix ρ) μ)

def Std (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) : Prop :=
  ∀ h : (Chars p t.σ → Γ p → W) → ZMod f → Fin (t.L.H.index / f * Module.finrank (Qp p) W) →
      MvPowerSeries t.σ B.F,
    (∀ c ν i, Bdd (h c ν i)) →
    (∀ χ, ∃ g κ, Grades t.L.H (t.L.π t.L.w₀) t.L.ℓ (rW (ρ := ρ) W t.L.μ₀) _ h χ g κ) →
    ∀ τ, ∀ χ ∈ t.L.X τ, ∀ g κ, Grades t.L.H (t.L.π t.L.w₀) t.L.ℓ (rW (ρ := ρ) W t.L.μ₀) _ h χ g κ →
      ∀ᶠ n in ofType f t.τ₀ τ, ∀ c ∈ Z1 t.L.H (twist (rW (ρ := ρ) W t.L.μ₀) (along (t.L.π t.L.w₀) (B.θ t.L.ℓ n * χ))),
        κ n c t.τ₀ = 0 → t.y τ (B.θ t.L.ℓ n * χ) (fun g => (c g : Fin N → A)) = 0

def Anchored (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) : Prop :=
  ∃ τ, ∃ χ₀ ∈ t.L.X τ, ∀ ξ : Chars p t.σ, IsOfFinOrder ξ →
    ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ (χ₀ * ξ))),
      KerExpStar t.L.H (rW (ρ := ρ) W (t.L.μ (χ₀ * ξ))) (idem p f τ) c →
        t.y τ (χ₀ * ξ) (fun g => (c g : Fin N → A)) = 0
end Std

section P93
def ball {σ : Type} (r : ℝ) : Set (Chars p σ) := {χ | ∀ i, ‖coord χ i‖ ≤ r}

def CosetHolomorphy : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (J : Set (ZMod f)) (χ₀ : Chars p σ) (r : ℝ)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsRep L.H ρ → Tri L.H ρ η →
    (∀ χ ∈ L.coset J χ₀, ∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) → 0 < r → r < 1 →
    (∀ τ ∈ J, ∃ (M : ℕ) (q : Chars p σ → (Γ p → U) →ₗ[Qp p] Fin M → Qp p),
      (∀ χ ∈ L.coset J χ₀ ∩ ball r, ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)),
        (q χ c = 0 ↔ KerExpStar L.H (twist ρ (L.μ χ)) (idem p f τ) c)) ∧
      ∀ c, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) c → ∀ j, ∃ a : MvPowerSeries σ (Qp p), ConvOn r a ∧
        (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, a.coeff m ∈ E) ∧
        ∀ χ ∈ L.coset J χ₀ ∩ ball r, q χ (c χ) j = ev a χ) ∧
    (∀ τ ∈ J, ∃ (m m' : ℕ) (cs : Fin m → Chars p σ → Γ p → U) (hs : Fin m' → Fin m → MvPowerSeries σ (Qp p)),
      (∀ l, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs l)) ∧ (∀ k l, ConvOn r (hs k l)) ∧
      (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ k l m, (hs k l).coeff m ∈ E) ∧
      ∀ χ ∈ L.coset J χ₀ ∩ ball r,
        (∀ k, ImExp L.H (twist ρ (L.μ χ)) (idem p f τ) (∑ l, ev (hs k l) χ • cs l χ)) ∧
        ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)), ImExp L.H (twist ρ (L.μ χ)) (idem p f τ) c →
          ∃ a : Fin m' → Qp p, c - ∑ k, a k • ∑ l, ev (hs k l) χ • cs l χ ∈ B1 L.H (twist ρ (L.μ χ)))
end P93

def Base : Prop := DeRhamFamilyTheorem ∧ DeRhamFamilyPropositionB ∧ DeRhamFamilyPropositionA ∧ @CosetHolomorphy p _ ∧ @FamFibre p _ ∧ @ExpRank p _

section P11
def AnchoredTestIsStandard : Prop := @Base p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Tri t.L.H (rW (ρ := ρ) W 1) η →
    (∀ τ, ∀ χ ∈ t.L.X τ, ∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → Anchored t W → Std t W

def SuccessiveExtDeRhamTwist : Prop := @Base p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → (∀ i, Generic t.L.H (ofChar (η i * t.L.μ χ))) →
      ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)), KerExpStar t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f τ) c →
        t.y τ χ (fun g => (c g : Fin N → A)) = 0

def TestKillsExpImage₂ : Prop := @Base p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) (τ σ' : ZMod f)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W → σ' ≠ τ →
    Tri t.L.H (rW (ρ := ρ) W 1) η →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)),
      ImExp t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f σ') c → t.y τ χ (fun g => (c g : Fin N → A)) = 0
end P11

section P12
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {f N : ℕ} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {B : Boundary p C} {D : Seed p f N}

structure Setting [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) : Prop where
  p7 : 7 ≤ p
  f3 : 3 ≤ f
  rep : IsRep D.H (ofMatrix ρ)
  red : ∀ g ∈ D.H, (ρ g).map r = D.mat g
  enough : Enough r 𝒴

def Good {ρ : Γ p → Matrix (Fin N) (Fin N) A} (𝒴 : Set (Test B D ρ)) (W : Submodule (Qp p) (Fin N → A)) : Prop :=
  Stable D.H (ofMatrix ρ) W ∧ IsDeRham f D.H (rW (ρ := ρ) W 1) ∧ ∀ t ∈ 𝒴, Std t W

def AddsVertex {ρ : Γ p → Matrix (Fin N) (Fin N) A} (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N) : Prop :=
  i ∈ D.up ∧ ∃ v ∉ W, W' = W ⊔ Submodule.span (Qp p) {v} ∧
    ∀ g ∈ D.H, ofMatrix ρ g v - (D.ψ i g : Qp p) • v ∈ W
end P12

def NullClassKilledByDualExp₂ : Prop := @Base p _ → @SuccessiveExtDeRhamTwist p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W : Submodule (Qp p) (Fin N → A))
    (i : Fin N) (τ : ZMod f) (μ : Γ p → (Qp p)ˣ),
    Setting r ρ 𝒴 → Good 𝒴 W → i ∈ D.up → D.IsSpecial i τ μ →
      ∀ b ∈ Z1 D.H (rW (ρ := ρ) W μ), IsNull 𝒴 D.H μ τ (fun g => (b g : Fin N → A)) →
        KerExpStar D.H (rW (ρ := ρ) W μ) (idem p f τ) b

section P122
def StepHyp {f N : ℕ} {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {B : Boundary p C} {D : Seed p f N}
    {A : Type} [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A))
    (i : Fin N) : Prop :=
  Setting r ρ 𝒴 ∧ Good 𝒴 W ∧ AddsVertex (ρ := ρ) (D := D) W W' i

def DeRhamAtBaseEmbedding : Prop := @Base p _ → @SuccessiveExtDeRhamTwist p _ → @NullClassKilledByDualExp₂ p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i)

def DualExpKernelIsNull : Prop := @Base p _ → @AnchoredTestIsStandard p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
      ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))

def EveryTestIsStandard : Prop := @Base p _ → @AnchoredTestIsStandard p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
    (∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))) →
      ∀ t ∈ 𝒴, Std t W'

def DeRhamAtEveryEmbedding : Prop := @Base p _ → @SuccessiveExtDeRhamTwist p _ → @TestKillsExpImage₂ p _ → @NullClassKilledByDualExp₂ p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) → (∀ t ∈ 𝒴, Std t W') →
      IsDeRham f D.H (rW (ρ := ρ) W' 1)
end P122

def DeRhamFamilyPropositionD : Prop := (∀ (q : ℕ) [Fact q.Prime], @DeRhamAtBaseEmbedding q _ ∧ @DualExpKernelIsNull q _ ∧ @EveryTestIsStandard q _ ∧ @DeRhamAtEveryEmbedding q _ ∧ @NullClassKilledByDualExp₂ q _ ∧
    @AnchoredTestIsStandard q _ ∧ @SuccessiveExtDeRhamTwist q _ ∧ @TestKillsExpImage₂ q _ ∧ @DeRhamExtensionNegativeWeights q _ ∧ @CrystallineExtensionPositiveWeights q _ ∧ @DeRhamSuccessiveExtCrystallineChars q _ ∧ @FamFibre q _ ∧ @ExpRank q _ ∧
    @CosetHolomorphy q _) → DeRhamFamilyPropositionA → DeRhamFamilyPropositionB → DeRhamFamilyTheorem → DeRhamFamilyPropositionC

end
end ArtinGalois.DeRhamFamilies

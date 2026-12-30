import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open scoped Classical
open Matrix Module
namespace ArtinAllFields.Cx
open Ch

structure Shape (N₁ N₂ : ℕ) (K R : Type) [Field K] [NumberField K] where
  dom : Set (Mat K N₁ N₂)
  St : CoordSubspace K N₁ × CoordSubspace K N₂ → Mat K N₁ N₂ → Prop
  fac : GeneralLinearOver K N₁ × GeneralLinearOver K N₂ → R

variable {p N N₁ N₂ : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)

def schwartzTensorOn {Y Q : Type} [TopologicalSpace Q] (O : Set Q) (𝒮 : Submodule R (Y → W)) : Submodule R (Y × Q → W) :=
  .span R {h | ∃ f ∈ 𝒮, ∃ U, Kron.IsTest O U ∧ h = fun z => if z.2 ∈ U then f z.1 else 0}

def slices {Y Q : Type} (Z : Set Q) (𝒮 : Submodule R (Y → W)) : Submodule R (Y × Q → W) where
  carrier := {h | ∀ y ∈ Z, (fun a => h (a, y)) ∈ 𝒮}
  zero_mem' _ _ := 𝒮.zero_mem
  add_mem' a b y m := 𝒮.add_mem (a y m) (b y m)
  smul_mem' r _ a y m := 𝒮.smul_mem r (a y m)

def invOn (N : ℕ) (S : Set (Pl K)) : Set (Mat K N N) := {y | ∀ v ∈ S, ev v y.det ≠ 0}

namespace Side
section
variable (σ : Shape N₁ N₂ K R)

structure IsShape : Prop where
  dom : ∀ γ, ∀ y ∈ σ.dom, X.mvMat γ y ∈ σ.dom
  st : ∀ (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) F y, σ.St F y → σ.St (CoordSubspace.move γ.1 F.1, CoordSubspace.move γ.2 F.2) (X.mvMat γ y)
  bot : ∀ y, σ.St (⊥, ⊥) y
  top : ∀ y, σ.St (⊤, ⊤) y
  one : σ.fac 1 = 1
  mul : ∀ γ γ', σ.fac (γ * γ') = σ.fac γ * σ.fac γ'

def site' : Kron.Site (Kx N₁ N₂ K) (Mat K N₁ N₂) R where
  allowed _ := True
  dom := σ.dom
  supp s := {y | ∀ F, Shares s F → σ.St F y}
  sym := Set.range fun γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂ => (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, σ.fac γ)

variable {Γ J B : Type} [Group Γ] [AddCommGroup B] [Module R B] (A : Set (Pos K)) (𝒮 : Submodule R (GA K N₁ → W)) (Ψ : Sys R Γ J B)
  (q : Γ →* GeneralLinearOver K N₂) (π : J → SubspaceFlagVertex K N₂) (k : B → Pt N₁ N₂ K → W) (ℓ : J → Pt N₁ N₂ K → Set (GA K N₁))

@[simps] def shapeCorrespondence : Sys R (GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (FibreVertex₂ K N₁ × SubspaceFlagVertex K N₂) (Pt N₁ N₂ K → W) where
  act γ := Prod.map (γ.1 • ·) (γ.2 • ·)
  ρ γ h z := σ.fac γ • h (X.mv γ⁻¹ z)
  sub _ := schwartzTensorOn σ.dom 𝒮
  null r := vanish R W (X.alive A (r.map forget) ×ˢ (X.site' σ).supp (r.map pairUp))

def shapeCorrespondenceOver : Sys R (GeneralLinearOver K N₁ × Γ) (FibreVertex₂ K N₁ × J) (Pt N₁ N₂ K → W) :=
  ⟨fun γ => Prod.map (γ.1 • ·) (Ψ.act γ.2), fun γ => (X.shapeCorrespondence σ A 𝒮).ρ (γ.1, q γ.2), fun _ => schwartzTensorOn σ.dom 𝒮,
    fun r => (X.shapeCorrespondence σ A 𝒮).null (r.map (Prod.map id π))⟩

def correspondenceSystemOf (Ψ₁ : OrdinaryCoefficientSystem N₁ K R W) : Sys R (GeneralLinearOver K N₁ × Γ) (FibreVertex₂ K N₁ × J) (Pt N₁ N₂ K → W) where
  act γ := Prod.map (γ.1 • ·) (Ψ.act γ.2)
  ρ γ h z := σ.fac (γ.1, q γ.2) • h (X.mv (γ.1, q γ.2)⁻¹ z)
  sub r := schwartzTensorOn σ.dom 𝒮 ⊓ slices ((X.site' σ).supp ((r.map (Prod.map id π)).map pairUp)) (Ψ₁.sub (r.map forget))
  null r := slices ((X.site' σ).supp ((r.map (Prod.map id π)).map pairUp)) (Ψ₁.null (r.map forget))

structure IsOver (Ψ₁ : OrdinaryCoefficientSystem N₁ K R W) : Prop where
  shape : X.IsShape σ
  base : Ψ.Valid
  target : Ψ₁.Valid
  act : ∀ γ j, π (Ψ.act γ j) = q γ • π j
  act₁ : Ψ₁.act = (· • ·)
  ρ₁ : Ψ₁.ρ = fun γ f a => f ((X.emb γ)⁻¹ * a)
  stable : ∀ γ, ∀ f ∈ 𝒮, (fun a => f ((X.emb γ)⁻¹ * a)) ∈ 𝒮

structure IsTransfer' : Prop where
  shape : X.IsShape σ
  base : Ψ.Valid
  valid : (X.sys 𝒮 A).Valid
  act : ∀ γ j, π (Ψ.act γ j) = q γ • π j
  lin : ∀ s, s ≠ [] → LinOn (Ψ.sub s) k
  eqv : ∀ γ₁ γ j, ∀ b ∈ Ψ.sub [j], (X.shapeCorrespondence σ A 𝒮).ρ (γ₁, q γ) (k b) = k (Ψ.ρ γ b)
  lat : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → ℓ j z ∈ X.good ∧ ∀ γ₁ γ, ℓ (Ψ.act γ j) (X.mv (γ₁, q γ) z) = X.latAct γ₁ (ℓ j z)
  fin : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ T : Finset _, ∀ z, k b z ≠ 0 → ∃ γ, s.map (fun j => X.latAct γ (ℓ j z)) ∈ T
  sub : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∀ a, {z | s.map (ℓ · z) = a}.indicator (k b) ∈ schwartzTensorOn σ.dom 𝒮
  bd : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → ∀ F, X.Allows A F z.1 → (σ.St (F, ⊥) z.2 → F = ⊥) ∧ (σ.St (F, ⊤) z.2 → F = ⊤)
  null : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, b ∈ Ψ.null s → ∀ z : Pt N₁ N₂ K,
    (∀ F₂, Shares (s.map π) F₂ → ∃ F₁, X.Allows A F₁ z.1 ∧ σ.St (F₁, F₂) z.2) → k b z = 0
end

variable (S T : Set (Pl K)) (χ : Kˣ →* R) (U₁ U₂ : Subgroup (GA K N)) (Φ : Mat K N N → R) (c : Ker N N K R) (la : (Af K)ˣ → R)

inductive IsPair' : OrdinaryCoefficientSystem N K R W → OrdinaryCoefficientSystem N K R W → Prop
  | sys (π : Submodule R (GA K N → W)) (A : Set (Pos K)) : X.IsSupp T A → IsPair' (X.sys (coef S U₂ π) A) (X.sys (coef S U₁ π) A)
  | rel (π : Submodule R (GA K N → W)) (A₀ A : Set (Pos K)) : X.IsSupp T A₀ → X.IsSupp T A →
    IsPair' (X.rel (coef S U₂ π) A₀ A) (X.rel (coef S U₁ π) A₀ A)

variable (p) in
structure _root_.ArtinAllFields.Cx.IsZData : Prop where
  lev : IsLev p S
  nil : IsNilpotent (p : R)
  lv₁ : IsLevelSubgroup p U₁
  lv₂ : IsLevelSubgroup p U₂
  smooth : IsLocallyConstant Φ
  compact : HasCompactSupport Φ
  inv : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ y, Φ (u₂.val * y * u₁.val) = Φ y
  lambda_isLocallyConstant : IsLocallyConstant la
  lambda_mul_principal : ∀ x u, la (x * princ u) = χ u * la x
  lambda_unramified : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x

variable [Fact p.Prime] [Algebra ℤ_[p] R]

variable (N₁ N₂ R) in
def shape : Shape N₁ N₂ K R := ⟨.univ, X.Stable .univ, fun γ => X.orientationGenerator R (X.emb γ.1) (X.emb γ.2)⟩

variable (N) in
def zetaShape : Shape N N K R := ⟨invOn N S, fun F y => finrank K F.1 = finrank K F.2 ∧ X.Stable T F y,
  fun γ => X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) * χ (γ.1.det / γ.2.det)⟩

structure IsGeneralZetaKernel : Prop extends IsZData p S χ U₁ U₂ Φ la where
  le : T ⊆ S
  ker : (X.site' (X.zetaShape N S T χ)).IsCocycle (dimX K N) c

end ArtinAllFields.Cx.Side

import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Statement

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Module

namespace PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

structure CM (F L : Fld) : Prop where
  tr : TR F
  le : F ≤ L
  fd : FiniteDimensional ℚ L
  two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal L → h ∉ Gal L → g * h ∈ Gal L
  cx : ∀ c, GreenbergWilesCohomology.Conj c → c ∉ Gal L
  unr : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal L

noncomputable def integralCyclotomicChar (E : Cf l) (g : G) : OE E :=
  ⟨eps l g, mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
    rw [eps, norm_algebraMap']; exact PadicInt.norm_le_one _⟩⟩
def Pol (F L : Fld) {A : Type} [CommRing A] (e : G → A) (r : Rep a A) : Prop :=
  ∀ s ∈ Gal F, s ∉ Gal L → ∀ g ∈ Gal L,
    e g ^ (a - 1) * (r (s * g * s⁻¹)).val.trace = (r g⁻¹).val.trace
def UnrOut (F L : Fld) (T : Finset (Ideal Zb)) {q : ℕ} (Q : Fin q → Ideal Zb) {A : Type} [CommRing A]
    (r : Rep a A) : Prop := ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q i) P) →
  ∀ g ∈ Ine P ⊓ Gal L, r g = 1

structure Res (F L : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep a (kl l)) : Prop where
  cm : CM F L
  odd : Odd a
  fd : FiniteDimensional ℚ_[l] E
  reps : GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  split : ∀ P ∈ T, loc F P ≤ Gal L
  ovr : Over E (Gal L) ρb
  pol : Pol F L (fun g => rs E (integralCyclotomicChar E g)) ρb
  unr : UnrOut F L T (Fin.elim0 : Fin 0 → Ideal Zb) ρb
  irr : Irr (Gal L ⊓ Gal (cyc l)) ρb
structure IsAdequateWithEigenvalues (L : Fld) (E : Cf l) (ρb : Rep a (kl l)) : Prop where
  adequate₂ : Adequate (ρb '' (Gal L ⊓ Gal (cyc l) : Subgroup G))
  eig : ∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range
  two : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L

structure TaylorWilesData₂ (E : Cf l) (q : ℕ) where
  P : Fin q → Ideal Zb
  φ : Fin q → G
  α : Fin q → OE E
def TaylorWilesData₂.nil (E : Cf l) : TaylorWilesData₂ E 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
structure TaylorWilesData₂.Ok {E : Cf l} {q : ℕ} (Q : TaylorWilesData₂ E q) (F L : Fld) (T : Finset (Ideal Zb))
    (ρb : Rep a (kl l)) (N : ℕ) : Prop where
  max : ∀ i, (Q.P i).IsMaximal
  out : ∀ i, GreenbergWilesCohomology.Out F T (Q.P i)
  inj : ∀ i j, Same F (Q.P i) (Q.P j) → i = j
  split : ∀ i, loc F (Q.P i) ≤ Gal L ⊓ Gal (cyc (l ^ (N + 2)))
  frob : ∀ i, IsFrob F (Q.P i) (Q.φ i)
  ss : ∀ i, ¬ l ∣ orderOf (ρb (Q.φ i))
  eig : ∀ i, (ρb (Q.φ i)).val.charpoly.IsRoot (rs E (Q.α i))

variable {E : Cf l}
structure IsTaylorWilesCondition (L : Fld) (P : Ideal Zb) (φ : G) (α : OE E) (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R)
    (e : Matrix (Fin a) (Fin a) A.R) (ψ : G → A.R) : Prop where
  idem : e * e = e
  comm : ∀ g ∈ loc L P, (r g).val * e = e * (r g).val
  ine : ∀ g ∈ Ine P ⊓ Gal L, (r g).val = 1 - e + ψ g • e
  red : ∀ i j, (((r φ).val - algebraMap _ _ α) * e) i j ∈ maximalIdeal A.R
  unit : IsUnit (((r φ).val - algebraMap _ _ α) * (1 - e) + e)
def IsTaylorWilesConditionIntegral (L : Fld) (P : Ideal Zb) (φ : G) (α : Ql l) (σ : Rep a (Ol l)) (τ : G) (c : Ql l) : Prop :=
  ∃ (e : Matrix (Fin a) (Fin a) (Ql l)) (ψ : G → Ql l), e * e = e ∧
    (∀ g ∈ loc L P, (gen σ g).val * e = e * (gen σ g).val) ∧
    (∀ g ∈ Ine P ⊓ Gal L, (gen σ g).val = 1 - e + ψ g • e) ∧ ψ τ = c ∧
    ∀ (β : Ql l) (v : Fin a → Ql l), v ≠ 0 → (gen σ φ).val *ᵥ v = β • v →
      (e *ᵥ v = v → ‖β - α‖ < 1) ∧ (e *ᵥ v = 0 → ¬ ‖β - α‖ < 1)

structure PolarisedTaylorWilesLift (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {q : ℕ} (Q : TaylorWilesData₂ E q)
    (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R) : Prop where
  lift : IsLift E (Gal L) ρb (maximalIdeal A.R) r
  pol : Pol F L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r
  unr : UnrOut F L T Q.P r
  tw : ∀ i, ∃ e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ
structure GPt (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {q : ℕ} (Q : Fin q → Ideal Zb)
    (r : Rep a (Ol l)) : Prop where
  lift : r ∈ Lifts (Gal L) ρb
  pol : Pol F L (eps l) (gen r)
  unr : UnrOut F L T Q r
def One (A : CompleteNoetherianLocalAlgebra E) (γ : GL (Fin a) A.R) : Prop := ∀ i j, (γ.val - 1) i j ∈ maximalIdeal A.R
def IsUnivG (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {q : ℕ} (Q : TaylorWilesData₂ E q)
    (R : CompleteNoetherianLocalAlgebra E) (r : Rep a R.R) : Prop := PolarisedTaylorWilesLift F L T ρb Q R r ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep a A.R),
  PolarisedTaylorWilesLift F L T ρb Q A σ → ∃! f : R.R →ₐ[OE E] A.R, ∃ β, One A β ∧
    ∀ g ∈ Gal L, push (f : R.R →+* A.R) r g = cj β σ g
def IsFrm (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {q : ℕ} (Q : TaylorWilesData₂ E q)
    (C : CompleteNoetherianLocalAlgebra E) (r : Rep a C.R) (γ : T → GL (Fin a) C.R) : Prop :=
  PolarisedTaylorWilesLift F L T ρb Q C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep a A.R) (γ' : T → GL (Fin a) A.R),
    PolarisedTaylorWilesLift F L T ρb Q A σ → (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, ∃ β, One A β ∧
      (∀ g ∈ Gal L, push (f : C.R →+* A.R) r g = cj β σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P * β⁻¹
def AreUniversalLocalLifts (L : Fld) {T : Finset (Ideal Zb)} (ρb : Rep a (kl l)) (Rv : T → CompleteNoetherianLocalAlgebra E)
    (ρv : ∀ P, Rep a (Rv P).R) : Prop := ∀ P : T, IsUniv E (loc L P.1) ρb (Rv P) (ρv P)
def Cls (L : Fld) {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E} (ρv : ∀ P, Rep a (Rv P).R) {C : CompleteNoetherianLocalAlgebra E}
    (r : Rep a C.R) (γ : T → GL (Fin a) C.R) (f : ∀ P, (Rv P).R →ₐ[OE E] C.R) : Prop :=
  ∀ P : T, ∀ g ∈ loc L P.1, push (f P : (Rv P).R →+* C.R) (ρv P) g = cj (γ P) r g

structure Ad (E : Cf l) (F L : Fld) (ρb : Rep a (kl l)) : Type 1 where
  k : Type
  [fld : Field k]
  ι : k →+* kl l
  rng : ι.range = (rs E).range
  ρ : Rep a k
  ρ_eq : ∀ g ∈ Gal L, push ι ρ g = ρb g
  e : G → k
  e_eq : ∀ g, ι (e g) = rs E (integralCyclotomicChar E g)
  ad : G → Matrix (Fin a) (Fin a) k ≃ₗ[k] Matrix (Fin a) (Fin a) k
  ad' : G → Matrix (Fin a) (Fin a) k ≃ₗ[k] Matrix (Fin a) (Fin a) k
  B : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k →ₗ[k] k
  B_eq : ∀ X Y, B X Y = (X * Y).trace
  inn : ∀ g ∈ Gal L, ∀ X, ad g X = (ρ g).val * X * (ρ g)⁻¹.val
  out : ∀ s ∈ Gal F, s ∉ Gal L → ∃ A : GL (Fin a) k,
    (∀ g ∈ Gal L, e g ^ (a - 1) • ((ρ (s * g * s⁻¹)).val * A.val * (ρ g).valᵀ) = A.val) ∧
    ∀ X, ad s X = -(A.val * Xᵀ * A⁻¹.val)
  tw : ∀ g ∈ Gal F, ∀ X, ad' g X = e g • ad g X
attribute [instance] Ad.fld
def Proj {k : Type} [Field k] (σ : Matrix (Fin a) (Fin a) k) (α : k) (e : Matrix (Fin a) (Fin a) k) :
    Prop := e * e = e ∧ σ * e = α • e ∧ e * σ = α • e ∧ ∀ v, σ *ᵥ v = α • v → e *ᵥ v = v
def Ad.Prj {F L : Fld} {ρb : Rep a (kl l)} (D : Ad E F L ρb) {q : ℕ} (Q : TaylorWilesData₂ E q)
    (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k) : Prop :=
  ∀ i, ∃ α : D.k, D.ι α = rs E (Q.α i) ∧ Proj (D.ρ (Q.φ i)).val α (e (Q.P i))
open Classical in
noncomputable def TaylorWilesData₂.set {q : ℕ} (Q : TaylorWilesData₂ E q) : Finset (Ideal Zb) := Finset.univ.image Q.P

structure HeckeModule (E : Cf l) (H : Subgroup G) (a : ℕ) (M : Type) [AddCommGroup M] [Module (OE E) M] :
    Type 1 where
  X : Type
  fin : Finite X
  r : X → Rep a (Ol l)
  W : X → Submodule (Ql l) (Ql l ⊗[OE E] M)
  top : ⨆ x, W x = ⊤
  ne : ∀ x, W x ≠ ⊥
  t : G → Module.End (OE E) M
  act : ∀ g ∈ H, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql l) w = (gen (r x) g).val.trace • w
abbrev DiamondGroupRing (E : Cf l) (q N : ℕ) : Type := AddMonoidAlgebra (OE E) (Fin q → ZMod (l ^ N))
noncomputable def aug (E : Cf l) (q N : ℕ) : DiamondGroupRing E q N →ₐ[OE E] OE E := AddMonoidAlgebra.lift _ _ _ 1
noncomputable def diamondGenerator (E : Cf l) (q N d : ℕ) (i : Fin q) : Module.End (OE E) (Fin d → DiamondGroupRing E q N) :=
  (AddMonoidAlgebra.single (Pi.single i 1) 1 : DiamondGroupRing E q N) • LinearMap.id
def maximalIdealExtension (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] : Ideal A :=
  Ideal.span {s | ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧ s = algebraMap _ A o}

structure Sys (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {κ : Type}
    (S : κ → Ideal Zb → Rep a (Ol l) → Prop) {d : ℕ}
    (M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)) : Prop where
  pos : 0 < d
  base : ∀ k x, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) ((M₀ k).r x)
  tw : ∃ N₀, ∀ N, N₀ ≤ N → ∀ (q : ℕ) (Q : TaylorWilesData₂ E q), Q.Ok F L T ρb N →
    ∃ (M : κ → HeckeModule E (Gal L) a (Fin d → DiamondGroupRing E q N)) (τ : Fin q → G),
      (∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L) ∧
      (∀ k x, GPt F L T ρb Q.P ((M k).r x) ∧ (∀ P ∈ T, S k P ((M k).r x)) ∧ ∀ i, ∃ c,
        IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) ((M k).r x) (τ i) c ∧
        ∀ w ∈ (M k).W x, (diamondGenerator E q N d i).baseChange (Ql l) w = c • w) ∧
      (∀ k, ∀ g ∈ Gal L, ∀ m, (fun j => aug E q N ((M k).t g m j)) =
        (M₀ k).t g fun j => aug E q N (m j)) ∧
      ∀ k k', ∀ g ∈ Gal L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ maximalIdealExtension E (DiamondGroupRing E q N)

def Cuts (H : Subgroup G) (ρb : Rep a (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep a R.R)
    (S : Rep a (Ol l) → Prop) (J : Ideal R.R) : Prop :=
  ∀ (σ : Rep a (Ol l)) (γ : GL (Fin a) (Ol l)) (y : Pt R), S σ → σ ∈ Lifts H ρb →
    IsPt H ρ (y : R.R →+* Ql l) (cj γ σ) → y ∈ V R J

end PolarisedDeformation

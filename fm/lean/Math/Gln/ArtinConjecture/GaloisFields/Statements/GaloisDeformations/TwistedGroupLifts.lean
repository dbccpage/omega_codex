import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc
noncomputable section
namespace ArtinGalois.Lift
section alg
variable {n : ℕ} {A : Type} [CommRing A]
def inverseTranspose₆ (X : GL (Fin n) A) : GL (Fin n) A :=
  ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
def th (u : ℤˣ) (X : GL (Fin n) A) : GL (Fin n) A := if u = 1 then X else inverseTranspose₆ X
def IsTwistedGroupHom {Γ : Type} [Group Γ] (η : Γ → ℤˣ) (H : Subgroup Γ) (ρ : Γ → GL (Fin n) A) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * th (η a) (ρ b)
def sg (n : ℕ) (A : Type) [CommRing A] (u : ℤˣ) : Matrix (Fin n) (Fin n) A :=
  Matrix.diagonal fun i => if i.val ≤ n / 2 then 1 else ((u : ℤ) : A)
def eb (n : ℕ) (A : Type) [CommRing A] : Matrix (Fin n) (Fin n) A :=
  Matrix.diagonal fun i => if i.val ≤ n / 2 then 0 else 1
def Cong (J : Ideal A) (X Y : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, X i j - Y i j ∈ J
def IsProj (X : GL (Fin n) A) (e : Matrix (Fin n) (Fin n) A) : Prop :=
  e * e = e ∧ Commute e X.val ∧ Cong (Ring.jacobson A) e (eb n A)
def InvolutionProjectors (H : Subgroup G) (ρ : Rep n A) : Set (Matrix (Fin n) (Fin n) A) :=
  {e | ∃ g ∈ H, ρ g * ρ g = 1 ∧ ρ g ≠ 1 ∧ (2 : A) • e = 1 - (ρ g).val}
def Spans (c : A) (H : Subgroup G) (ρ : Rep n A) : Prop := ∀ X, c • X ∈ Submodule.span A (InvolutionProjectors H ρ)
structure IsCompleteNoetherianLocal₅ (p : ℕ) (A : Type) [CommRing A] : Prop where
  noeth : IsNoetherianRing A
  loc : IsLocalRing A
  isAdicComplete₂ : IsAdicComplete (Ring.jacobson A) A
  fin : Finite (A ⧸ Ring.jacobson A)
  ch : (p : A) ∈ Ring.jacobson A
def AtPt {Γ B : Type} [Group Γ] [CommRing B] (H : Subgroup Γ) (J : Ideal A) (ρ : Γ → GL (Fin n) (A ⧸ J))
    (x : A →+* B) (r : Γ → GL (Fin n) B) : Prop :=
  ∀ g ∈ H, ∀ i j a, Ideal.Quotient.mk J a = (ρ g).val i j → x a = (r g).val i j
def Agree (H : Subgroup G) (J J' 𝔠 : Ideal A) (ρ : Rep n (A ⧸ J)) (ρ' : Rep n (A ⧸ J')) : Prop :=
  ∀ g ∈ H, ∀ i j a a', Ideal.Quotient.mk J a = (ρ g).val i j → Ideal.Quotient.mk J' a' = (ρ' g).val i j → a - a' ∈ 𝔠
end alg

def chi (x : Qb) (g : G) : ℤˣ := if g x = x then 1 else -1
def kF (δ : Qb) (F : Fld) : Fld := F ⊔ IntermediateField.adjoin ℚ {δ}
def compositumField (δ s : Qb) (F : Fld) : Fld := F ⊔ IntermediateField.adjoin ℚ {δ, s}
structure Ok (δ s : Qb) (F : Fld) : Prop where
  tr : TR F
  im : ∃ d : ℚ, 0 < d ∧ δ ^ 2 = -(d : Qb)
  re : ∃ l : ℚ, 0 < l ∧ s ^ 2 = (l : Qb)
  out : s ∉ F
structure IsLift {n : ℕ} {A : Type} [CommRing A] (δ s : Qb) (F : Fld) (ρ : Rep n A) : Prop where
  hom : IsTwistedGroupHom (chi δ) (Gal F) ρ
  cont : Cont (Gal F) (Ring.jacobson A) ρ
  red : ∀ g ∈ Gal F, Cong (Ring.jacobson A) (ρ g).val (sg n A (chi s g))
def UnrOff {n : ℕ} {A : Type} [CommRing A] (δ : Qb) (F : Fld) (S : Ideal Zb → Prop) (ρ : Rep n A) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → ¬ S P → ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1 ∧ g δ = δ

variable {p : ℕ} [Fact p.Prime]
def toPadicIntegralClosure (E : Cf p) : OE E →+* Ol p := Subring.inclusion (T := (Ol p).toSubring) inf_le_right
def toPadicAlgClosure (E : Cf p) : OE E →+* Ql p := (OE E).subtype
def OO (E : Cf p) : Subring (OE E × OE E) :=
  RingHom.eqLocus ((rs E).comp (RingHom.fst _ _)) ((rs E).comp (RingHom.snd _ _))
def p0 (E : Cf p) : OO E →+* OE E := (RingHom.fst _ _).comp (OO E).subtype
def p1 (E : Cf p) : OO E →+* OE E := (RingHom.snd _ _).comp (OO E).subtype
def IsConjugateSelfDual₄ {n : ℕ} (δ : Qb) (F : Fld) (r : Rep n (Ql p)) : Prop :=
  ∀ c ∈ Gal F, c δ ≠ δ → ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal (kF δ F), r (c * g * c⁻¹) = X * inverseTranspose₆ (r g) * X⁻¹
def RedBar {n : ℕ} (δ s : Qb) (F : Fld) (r : Rep n (Ql p)) : Prop :=
  ∀ g ∈ Gal (kF δ F), ∀ i, ‖(r g).val.charpoly.coeff i - (sg n (Ql p) (chi s g)).charpoly.coeff i‖ < 1
def SpansE {n : ℕ} {E : Cf p} (H : Subgroup G) (r : Rep n (OE E)) : Prop :=
  Submodule.span E ((fun e : Matrix (Fin n) (Fin n) (OE E) => e.map fun o => (⟨o, o.2.1⟩ : E)) '' InvolutionProjectors H r) = ⊤

def LemmaB4_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (r : Rep p (Ql p)), 7 ≤ p → Ok δ s F →
  DworkFamily.St.IsRep (kF δ F) r → Irr (Gal (kF δ F)) r → IsConjugateSelfDual₄ δ F r → RedBar δ s F r →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ E : Cf p, E₀ ≤ E → FiniteDimensional ℚ_[p] E →
    ∃ ρ : Rep p (OE E), IsLift δ s F ρ ∧ Iso (Gal (kF δ F)) r (push (toPadicAlgClosure E) ρ)
def ProjFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (A : Type) [CommRing A] (r : Rep p A),
  7 ≤ p → Ok δ s F → IsCompleteNoetherianLocal₅ p A → IsLift δ s F r →
  (∀ g ∈ Gal (kF δ F), g s ≠ s → ∃ e ∈ InvolutionProjectors (Gal (kF δ F)) r, IsProj (r g) e ∧ ∀ e', IsProj (r g) e' → e' = e) ∧
  (∀ e ∈ InvolutionProjectors (Gal (kF δ F)) r, e.trace = ((p / 2 : ℕ) : A) ∧ ∀ e' ∈ InvolutionProjectors (Gal (kF δ F)) r,
    ∃ g ∈ Gal (kF δ F), e' = (r g).val * e * (r g)⁻¹.val) ∧
  ∀ F' F'' : Fld, F ≤ F' → F' ≤ F'' → GalOver F F'' → Ok δ s F'' → InvolutionProjectors (Gal (kF δ F')) r = InvolutionProjectors (Gal (kF δ F)) r
def PropB4_2form : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r : Rep p (OE E))
  (D : Subgroup G), 7 ≤ p → Ok δ s F → FiniteDimensional ℚ_[p] E → IsLift δ s F r → D ≤ Gal (compositumField δ s F) →
  Irr D (push (toPadicAlgClosure E) r) →
  ((fun g => (QuotientGroup.mk (push (toPadicAlgClosure E) r g) : GL (Fin p) (Ql p) ⧸ Subgroup.center _)) '' D).Finite →
  SpansE (Gal (kF δ F)) r
def PropB4_2seed : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r : Rep p (OE E))
  (X : GL (Fin p) (Ql p)) (e : ZMod p ≃ Fin p) (t : G → ZMod p) (H₀ : Subgroup G) (ψ : ZMod p → G → Ql p),
  7 ≤ p → Ok δ s F → FiniteDimensional ℚ_[p] E → IsLift δ s F r → H₀ ≤ Gal (kF δ F) →
  (∀ g ∈ Gal (kF δ F), ∀ a a', a' ≠ ((chi s g : ℤ) : ZMod p) * a + t g →
    (X * push (toPadicAlgClosure E) r g * X⁻¹).val (e a') (e a) = 0) →
  (∀ c, ∃ g ∈ Gal (kF δ F), g s = s ∧ t g = c) →
  (∀ g ∈ H₀, (X * push (toPadicAlgClosure E) r g * X⁻¹).val = Matrix.diagonal fun i => ψ (e.symm i) g) →
  (∀ a ≠ 0, ∃ g ∈ H₀, ψ a g ≠ ψ (-a) g) →
  (∀ a ≠ 0, ∀ a' ≠ 0, a ≠ a' → ∃ g ∈ H₀, ψ a g * ψ (-a') g ≠ ψ a' g * ψ (-a) g) → SpansE (Gal (kF δ F)) r
def B4_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r : Rep p (OO E)), 7 ≤ p → Ok δ s F →
  FiniteDimensional ℚ_[p] E → IsLift δ s F r → SpansE (Gal (kF δ F)) (push (p0 E) r) →
  SpansE (Gal (kF δ F)) (push (p1 E) r) → ∃ ν > 0, Even ν ∧ Spans ((p : OO E) ^ (ν / 2)) (Gal (kF δ F)) r
def LemmaB6_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (A : Type) [CommRing A] (I : Ideal A)
  (r : Rep p A) (ν : ℕ), 7 ≤ p → Ok δ s F → IsCompleteNoetherianLocal₅ p A → IsLift δ s F r → Even ν →
  (∀ X : Matrix (Fin p) (Fin p) A, (∀ i j, X i j ∈ I) → ∃ g ∈ Gal (kF δ F), (r g).val = 1 + X) →
  Spans ((p : A ⧸ I) ^ (ν / 2)) (Gal (kF δ F)) (push (Ideal.Quotient.mk I) r) → Spans ((p : A) ^ ν) (Gal (kF δ F)) r

structure Places (p : ℕ) (δ s : Qb) (F₀ : Fld) (V : Finset (Ideal Zb)) : Prop where
  max : ∀ P ∈ V, P.IsMaximal ∧ (p : Zb) ∈ P
  cov : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ P₀ ∈ V, Same F₀ P₀ P
  inj : ∀ P ∈ V, ∀ P' ∈ V, Same F₀ P P' → P = P'
  spl : ∀ P ∈ V, loc F₀ P ≤ Gal (compositumField δ s F₀)
structure Fam {n : ℕ} {E : Cf p} (k₀ : Fld) (V : Finset (Ideal Zb)) (r₀ r₁ : Rep n (OE E)) (D : CompleteNoetherianLocalAlgebra E)
    (x₀ x₁ : D.R →ₐ[OE E] OE E) (ρl : Ideal Zb → Rep n D.R) : Prop where
  dom : IsDomain D.R
  onto : ∀ a b : OE E, rs E a = rs E b → ∃ d, x₀ d = a ∧ x₁ d = b
  hom : ∀ P ∈ V, IsHom (loc k₀ P) (ρl P) ∧ Cont (loc k₀ P) (Ring.jacobson D.R) (ρl P)
  crys : ∀ P ∈ V, IsCrystallineArtinianQuotients E D.R k₀ P (ρl P)
  at0 : ∀ P ∈ V, ∀ g ∈ loc k₀ P, push (x₀ : D.R →+* OE E) (ρl P) g = r₀ g
  at1 : ∀ P ∈ V, ∀ g ∈ loc k₀ P, push (x₁ : D.R →+* OE E) (ρl P) g = r₁ g
def PropB5_4 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (E : Cf p) (k₀ : Fld) (V : Finset (Ideal Zb)) (r₀ r₁ : Rep n (OE E)),
  FiniteDimensional ℚ_[p] E → (∀ P ∈ V, Loc.IsPadicPlace p k₀ P ∧ Large E k₀ P ∧ Connect k₀ P (push (toPadicIntegralClosure E) r₀) (push (toPadicIntegralClosure E) r₁)) →
  ∃ D x₀ x₁ ρl, Fam k₀ V r₀ r₁ D x₀ x₁ ρl
def LemmaB5_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (D : CompleteNoetherianLocalAlgebra E) (x₀ x₁ : D.R →ₐ[OE E] OE E),
  FiniteDimensional ℚ_[p] E → IsDomain D.R →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (f : D.R →ₐ[OE E] B.R) (y₀ y₁ : B.R →ₐ[OE E] OE E), IsDomain B.R ∧ y₀.comp f = x₀ ∧ y₁.comp f = x₁ ∧
    ∃ j, (IsLocalRing.maximalIdeal D.R ^ j).map f ≤ Ideal.span {(p : B.R)}
def Std {n : ℕ} {D A : Type} [CommRing D] [CommRing A] (δ : Qb) (F₀ F : Fld) (V : Finset (Ideal Zb))
    (ρl : Ideal Zb → Rep n D) (f : D →+* A) (ρ : Rep n A) : Prop :=
  ∀ P ∈ V, ∀ g ∈ Gal (kF δ F₀), ∃ X : GL (Fin n) A, ∀ h ∈ loc (kF δ F) (g • P),
    ρ h = X * push f (ρl P) (g⁻¹ * h * g) * X⁻¹
end ArtinGalois.Lift

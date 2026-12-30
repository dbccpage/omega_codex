import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G V W : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) {𝔲 : Set (Pl K)}

def chi (χ : Kˣ →* A) : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) A :=
  (Module.toModuleEnd ℤ (S := A) A).toMonoidHom.comp (χ.comp (GeneralLinearGroup.det.comp (.snd _ _) / GeneralLinearGroup.det.comp (.fst _ _)))

theorem chi_apply (χ : Kˣ →* A) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (a) : chi χ γ a = χ (γ.2.det / γ.1.det) * a := rfl

def coeffTest (la : (Af K)ˣ → A) (ℓ : A →+ R) (e : V →ₗ[R] W) : Test N K A V W := fun x f a =>
  ((smulAddHom R W).flip (e (f a))).comp (ℓ.comp (.mulLeft (la x)))

@[simp] theorem coeffTest_apply (la : (Af K)ˣ → A) (ℓ : A →+ R) (e : V →ₗ[R] W) (x f) (a : GA K N) (b) : coeffTest la ℓ e x f a b = ℓ (la x * b) • e (f a) := rfl

variable (N G 𝔲) in
structure At where
  loc : GA K N →* G
  inc : G →* GA K N
  cont_loc : Continuous loc
  cont_inc : Continuous inc
  loc_inc : ∀ g, loc (inc g) = g
  inc_loc : ∀ a, inc (loc a) = part 𝔲 a

variable (L : At N G 𝔲)

def At.nat : At N G 𝔲 := ⟨L.loc.comp X.nat, X.nat.comp L.inc, L.cont_loc.comp (continuous_nat X), (continuous_nat X).comp L.cont_inc,
  by simp [X.nat_nat, L.loc_inc], by simp [L.inc_loc, X.nat_part, X.nat_nat]⟩

def At.put (g : G) (y : Mat K N N) : Mat K N N := idem 𝔲 • (L.inc g).val + idem 𝔲ᶜ • y

def At.box (Y : Set (Mat K N N)) (U : Set G) : Set (Mat K N N) := {y | L.put 1 y ∈ Y ∧ ∃ g ∈ U, L.put g y = y}

variable (r : Representation A₀ (G × G) 𝒟) (c : Ker N N K 𝒟)

structure IsPart (χ : Kˣ →* A₀) (ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟) : Prop extends IsCoc S 𝔲 c ρ where
  act : ∀ γ D, χ (γ.1.det / γ.2.det) • ρ γ D = r (L.loc (rat γ.1), L.loc (rat γ.2)) D

structure IsSplit (c₀ : Ker N N K A) (m : Set G → 𝒟 →ₗ[A₀] A) : Prop where
  dist : Kron.IsDist .univ m
  act : ∀ g U D, Kron.IsTest .univ U → m U (r g D) = m ((g.2 * · * g.1⁻¹) ⁻¹' U) D
  box : ∀ s Y U, Kron.IsTest (invOn N S) Y → Kron.IsTest .univ U → c₀ s (L.box Y U) = m U (c s Y)

variable (J : Subgroup G) (σ : G → B)

def IsForm (v : 𝒟 →+ B) : Prop := ∀ g ∈ J, ∀ h ∈ J, ∀ D, σ h * v (r (h, g⁻¹) D) * σ g = v D

variable (R) in
structure Ind where
  V : Rep.{0} R (GA K N)
  smooth : Sh.IsSmoothRep V
  β : B →ₗ[R] Module.End R V
  mul : ∀ b b' w, β (b * b') w = β b (β b' w)
  left : ∀ j ∈ J, ∀ w, β (σ j) w = V.ρ (L.inc j⁻¹) (β 1 w)
  right : ∀ j ∈ J, ∀ w, β (σ j) w = β 1 (V.ρ (L.inc j⁻¹) w)
  away : ∀ g b w, β b (V.ρ (part 𝔲ᶜ g) w) = V.ρ (part 𝔲ᶜ g) (β b w)
  sum : ∀ w, ∑ᶠ q : G ⧸ J, V.ρ (L.inc q.out) (β 1 (V.ρ (L.inc q.out⁻¹) w)) = w

variable (R) in
abbrev IndOp (𝒜 : Set (Pos K)) : Type 1 := ∀ I : Ind R L J σ, Module.End R (Sh.sysOf X S (Sh.idRel N R S) I.V 𝒜).Ch

variable {X S L J σ} {𝒜 : Set (Pos K)} (Z Z' : IndOp R X S L J σ 𝒜)

def IndOp.Nat : Prop := ∀ (I I' : Ind R L J σ) (φ : I.V ⟶ I'.V), (∀ b w, φ.hom (I.β b w) = I'.β b (φ.hom w)) →
  ∀ x, Z I' (Sys.map _ _ id (φ.hom ∘ ·) x) = Sys.map _ _ id (φ.hom ∘ ·) (Z I x)

def IndOp.Htpy : Prop := ∃ h : IndOp R X S L J σ 𝒜, h.Nat ∧ ∀ I, Deg 1 (h I) ∧ ∀ x, Z I x - Z' I x = d (h I x) + h I (d x)

def IndOp.Hecke (H : G → B) : Prop := ∃ h : IndOp R X S L J σ 𝒜, h.Nat ∧ ∀ I, Deg 1 (h I) ∧ ∀ T : I.V ⟶ I.V,
  (∀ w, T.hom (I.β 1 w) = ∑ᶠ q : G ⧸ J, I.V.ρ (L.inc q.out) (I.β (H q.out) w)) → ∀ x, Sys.map _ _ id (T.hom ∘ ·) (Z I x) - Z' I x = d (h I x) + h I (d x)

end ArtinAllFields.EF.Op.TestVectors₂

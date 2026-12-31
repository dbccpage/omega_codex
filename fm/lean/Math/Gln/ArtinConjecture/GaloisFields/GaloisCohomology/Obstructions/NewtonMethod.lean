import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift Filter
noncomputable section
namespace ArtinGalois.Newton
section coh
variable {X : Type} [AddCommGroup X]
def Z1 (H : Subgroup G) (a : G → X → X) (z : G → X) : Prop := ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + a g (z h)
def Z2 (H : Subgroup G) (a : G → X → X) (c : G → G → X) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, ∀ k ∈ H, a g (c h k) + c g (h * k) = c (g * h) k + c g h
def d1 (a : G → X → X) (z : G → X) (g h : G) : X := a g (z h) - z (g * h) + z g
def FactorsThroughGalQuotient {Y : Type} (H : Subgroup G) (N : Fld) (z : G → Y) : Prop := ∀ g ∈ H, ∀ u ∈ H ⊓ Gal N, z (g * u) = z g
def FactorsThroughGalQuotientTwo (H : Subgroup G) (N : Fld) (c : G → G → X) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, ∀ u ∈ H ⊓ Gal N, ∀ u' ∈ H ⊓ Gal N, c (g * u) (h * u') = c g h
def IsLocallyConstantOnSubgroup {Y : Type} (H : Subgroup G) (z : G → Y) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ FactorsThroughGalQuotient H N z
def Lev (F : Fld) (S : Ideal Zb → Prop) (N : Fld) : Prop := FiniteDimensional ℚ N ∧ GalOver F N ∧
  ∀ P : Ideal Zb, P.IsMaximal → ¬ S P → Ine P ⊓ Gal F ≤ Gal N
def C1S {Y : Type} (F : Fld) (S : Ideal Zb → Prop) (z : G → Y) : Prop := ∃ N, Lev F S N ∧ FactorsThroughGalQuotient (Gal F) N z
def Z2S (F : Fld) (S : Ideal Zb → Prop) (a : G → X → X) (c : G → G → X) : Prop :=
  Z2 (Gal F) a c ∧ ∃ N, Lev F S N ∧ FactorsThroughGalQuotientTwo (Gal F) N c
def B2 (H : Subgroup G) (a : G → X → X) (c : G → G → X) : Prop :=
  ∃ z, IsLocallyConstantOnSubgroup H z ∧ ∀ g ∈ H, ∀ h ∈ H, c g h = d1 a z g h
end coh
def epm (p : ℕ) [Fact p.Prime] (m : ℕ) (g : G) : ZMod (p ^ m) :=
  PadicInt.toZModPow m (cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ)
def Z1d (p : ℕ) [Fact p.Prime] (m : ℕ) {X : Type} [AddCommGroup X] (H : Subgroup G) (a : G → X → X)
    (y : G → X →+ ZMod (p ^ m)) : Prop := ∀ g ∈ H, ∀ h ∈ H, ∀ x, y (g * h) x = y g x + epm p m g * y h (a g⁻¹ x)
def B1d (p : ℕ) [Fact p.Prime] (m β : ℕ) {X : Type} [AddCommGroup X] (H : Subgroup G) (a : G → X → X)
    (y : G → X →+ ZMod (p ^ m)) : Prop :=
  ∃ f : X →+ ZMod (p ^ m), ∀ g ∈ H, ∀ x, (β : ZMod (p ^ m)) * y g x = epm p m g * f (a g⁻¹ x) - f x

def TameGen (p : ℕ) (F : Fld) (P : Ideal Zb) (τ : G) : Prop := τ ∈ Ine P ⊓ Gal F ∧
  ∀ (Δ : Type) [Group Δ] (f : G → Δ), IsHom (Ine P ⊓ Gal F) f → IsLocallyConstantOnSubgroup (Ine P ⊓ Gal F) f →
    (∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1) → ∀ g ∈ Ine P ⊓ Gal F, f g ∈ Subgroup.zpowers (f τ)
structure FrobeniusTameData (ι : Type) where
  P : ι → Ideal Zb
  φ : ι → G
  τ : ι → G
structure FrobeniusTameData.Ok {ι : Type} (Q : FrobeniusTameData ι) (p n : ℕ) (F : Fld) : Prop where
  max : ∀ i, (Q.P i).IsMaximal ∧ (p : Zb) ∉ Q.P i
  inj : ∀ i j, Same F (Q.P i) (Q.P j) → i = j
  frob : ∀ i, IsFrob F (Q.P i) (Q.φ i)⁻¹
  tame : ∀ i, TameGen p F (Q.P i) (Q.τ i)
  norm : ∀ i, DworkFamily.St.qN F (Q.P i) ≡ 1 [MOD p ^ n]
def FrobeniusTameData.S {ι : Type} (Q : FrobeniusTameData ι) (p : ℕ) (F : Fld) (P : Ideal Zb) : Prop := (p : Zb) ∈ P ∨ ∃ i, Same F (Q.P i) P
def PlP (p : ℕ) (F : Fld) (V : Finset (Ideal Zb)) : Prop :=
  (∀ P ∈ V, P.IsMaximal ∧ (p : Zb) ∈ P) ∧ ∀ P ∈ V, ∀ P' ∈ V, Same F P P' → P = P'

def PTTame : Prop := ∀ (p : ℕ) [Fact p.Prime] (m β : ℕ) (F : Fld) (X : Type) [AddCommGroup X] [Finite X]
  (a : G → X →+ X) (ι : Type) [Finite ι] (Q : FrobeniusTameData ι) (E : ι → AddSubgroup X), p ≠ 2 → FiniteDimensional ℚ F →
  (∀ x : X, p ^ m • x = 0) → (∀ x, a 1 x = x) → (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) →
  C1S F (fun P => (p : Zb) ∈ P) a → Q.Ok p m F → (∀ i, ∀ x ∈ E i, ∀ g ∈ loc F (Q.P i), a g x = x) →
  (∀ y, Z1d p m (Gal F) (fun g => a g) y → C1S F (fun P => (p : Zb) ∈ P) y → (∀ i, ∀ x ∈ E i, y (Q.φ i) x = 0) →
    B1d p m β (Gal F) (fun g => a g) y) →
  (∀ c, Z2S F (Q.S p F) (fun g => a g) c → (∀ P : Ideal Zb, P.IsMaximal → Q.S p F P → B2 (loc F P) (fun g => a g) c) →
    ∃ z, C1S F (Q.S p F) z ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, β • c g h = d1 (fun g => a g) z g h) ∧
  ∀ (V : Finset (Ideal Zb)) (zp : Ideal Zb → G → X) (zq : ι → G → X), PlP p F V →
    (∀ P ∈ V, Z1 (loc F P) (fun g => a g) (zp P) ∧ IsLocallyConstantOnSubgroup (loc F P) (zp P)) →
    (∀ i, Z1 (loc F (Q.P i)) (fun g => a g) (zq i) ∧ IsLocallyConstantOnSubgroup (loc F (Q.P i)) (zq i)) →
    ∃ z, Z1 (Gal F) (fun g => a g) z ∧ C1S F (Q.S p F) z ∧
      (∀ P ∈ V, ∃ x, ∀ g ∈ loc F P, z g - β • zp P g = a g x - x) ∧ ∀ i, z (Q.τ i) - β • zq i (Q.τ i) ∈ E i

def Refl (p : ℕ) (s : Qb) (F W : Fld) (g : G) : Prop := g ∈ Gal F ∧ g ∈ Gal (W ⊔ cyc p) ∧ g s ≠ s
structure AuxiliaryFieldConditions₂ (p : ℕ) (δ s : Qb) (F W : Fld) : Prop where
  gal : GalOver F W
  k : kF δ F ≤ W
  cyc : ∀ m, Gal (W ⊔ cyc p) ≤ Gal (cyc (p ^ m))
  refl : ∃ g, Refl p s F W g
  mu : ∃ g ∈ Gal W, g s = s ∧ g ∉ Gal (AutomorphyLiftingStatement.cyc p)
section X
variable {n : ℕ} {A : Type} [CommRing A]
def InTrivialisingFieldGroup (p m : ℕ) (δ s : Qb) (F : Fld) (ρ : Rep n A) (g : G) : Prop :=
  g ∈ Gal (compositumField δ s F) ∧ g ∈ Gal (cyc (p ^ m)) ∧ ρ g = 1
def InMaxAbelianExponentGroup (p m : ℕ) (δ s : Qb) (F : Fld) (ρ : Rep n A) (g : G) : Prop := InTrivialisingFieldGroup p m δ s F ρ g ∧
  ∀ χ : G → ZMod (p ^ m), (∀ a b, InTrivialisingFieldGroup p m δ s F ρ a → InTrivialisingFieldGroup p m δ s F ρ b → χ (a * b) = χ a + χ b) →
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ a ∈ Gal N, InTrivialisingFieldGroup p m δ s F ρ a → χ a = 0) →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ a ∈ Ine P, InTrivialisingFieldGroup p m δ s F ρ a → χ a = 0) → χ g = 0
def Full (p m : ℕ) (δ s : Qb) (F W : Fld) (ρ : Rep n A) {ι : Type} (φ : ι → G) : Prop :=
  (∀ i, ∃ g, Refl p s F W g ∧ InMaxAbelianExponentGroup p m δ s F ρ (g⁻¹ * φ i)) ∧ ∀ g, Refl p s F W g → ∃ i, InMaxAbelianExponentGroup p m δ s F ρ (g⁻¹ * φ i)
variable {M : Type} [AddCommGroup M] [Module A M]
def adM (δ : Qb) (ρ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) M) : Matrix (Fin n) (Fin n) M := fun i j =>
  ∑ k, ∑ l, ((ρ g).val i k * (ρ g)⁻¹.val l j) • (if g δ = δ then x k l else -x l k)
def tn (e : Matrix (Fin n) (Fin n) A) (x : M) : Matrix (Fin n) (Fin n) M := fun i j => e i j • x
def IsTameProjectorForm (φ τ : GL (Fin n) A) (d : A) : Prop := ∃ e, IsProj φ e ∧ τ.val = 1 + (d - 1) • e
end X
structure Mod (p : ℕ) [Fact p.Prime] (m ν : ℕ) (δ s : Qb) (F W : Fld) {A : Type} [CommRing A] (ρ : Rep p A) : Prop where
  p7 : 7 ≤ p
  ok : Ok δ s F
  w : AuxiliaryFieldConditions₂ p δ s F W
  ringComplete : IsCompleteNoetherianLocal₅ p A
  pm : (p : A) ^ m = 0
  lift : IsLift δ s F ρ
  unr : UnrOff δ F (fun P => (p : Zb) ∈ P) ρ
  fin : (ρ '' (Gal F : Set G)).Finite
  span : Spans ((p : A) ^ ν) (Gal (kF δ F)) ρ

def LemmaB7_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m ν : ℕ) (δ s : Qb) (F W : Fld) (A : Type) [CommRing A] (ρ : Rep p A)
  (M : Type) [AddCommGroup M] [Module A M] [Finite M] (y : G → Matrix (Fin p) (Fin p) M →+ ZMod (p ^ m)),
  Mod p m ν δ s F W ρ → Z1d p m (Gal F) (adM δ ρ) y → IsLocallyConstantOnSubgroup (Gal F) y →
  (∀ g, Refl p s F W g → ∀ e, IsProj (ρ g) e → ∀ x : M, y g (tn e x) = 0) → B1d p m (p ^ ν) (Gal F) (adM δ ρ) y
def LemmaB7_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m ν : ℕ) (δ s : Qb) (F W : Fld) (A : Type) [CommRing A] (ρ : Rep p A)
  (M : Type) [AddCommGroup M] [Module A M] [Finite M] (ι : Type) [Finite ι] (Q : FrobeniusTameData ι),
  Mod p m ν δ s F W ρ → Q.Ok p 0 F → Full p m δ s F W ρ Q.φ →
  (∀ c : G → G → Matrix (Fin p) (Fin p) M, Z2S F (Q.S p F) (adM δ ρ) c →
    (∀ P : Ideal Zb, P.IsMaximal → Q.S p F P → B2 (loc F P) (adM δ ρ) c) →
    ∃ z, C1S F (Q.S p F) z ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, p ^ ν • c g h = d1 (adM δ ρ) z g h) ∧
  ∀ (V : Finset (Ideal Zb)) (zp : Ideal Zb → G → Matrix (Fin p) (Fin p) M) (zq : ι → G → Matrix (Fin p) (Fin p) M),
    PlP p F V → (∀ P ∈ V, Z1 (loc F P) (adM δ ρ) (zp P) ∧ IsLocallyConstantOnSubgroup (loc F P) (zp P)) →
    (∀ i, Z1 (loc F (Q.P i)) (adM δ ρ) (zq i) ∧ IsLocallyConstantOnSubgroup (loc F (Q.P i)) (zq i)) →
    ∃ z, Z1 (Gal F) (adM δ ρ) z ∧ C1S F (Q.S p F) z ∧
      (∀ P ∈ V, ∃ x, ∀ g ∈ loc F P, z g - p ^ ν • zp P g = adM δ ρ g x - x) ∧
      ∀ i e, IsProj (ρ (Q.φ i)) e → ∃ x : M, z (Q.τ i) - p ^ ν • zq i (Q.τ i) = tn e x
end ArtinGalois.Newton

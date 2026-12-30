import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinAllFields.EF
open IsLocalRing
variable (O σ : Type) [CommRing O]

def serAlg : Subalgebra O (MvPowerSeries σ O) :=
  Algebra.adjoin O {f | ∃ s : Finset σ, ∀ d, MvPowerSeries.coeff d f ≠ 0 → d.support ⊆ s}
def Ser : Type := serAlg O σ
instance : CommRing (Ser O σ) := inferInstanceAs (CommRing (serAlg O σ))
instance : Algebra O (Ser O σ) := inferInstanceAs (Algebra O (serAlg O σ))

namespace Ser
variable {σ} {B : Type} [CommRing B] [Algebra O B]
open Classical in
def X (i : σ) : Ser O σ := ⟨MvPowerSeries.X i, Algebra.subset_adjoin ⟨{i}, fun d h => by
  rw [MvPowerSeries.coeff_X] at h; rw [(ite_ne_right_iff.1 h).1]; exact Finsupp.support_single_subset⟩⟩
def const : Ser O σ →ₐ[O] O :=
  AlgHom.comp (A := serAlg O σ) ⟨MvPowerSeries.constantCoeff, fun _ => rfl⟩ (serAlg O σ).val
open Classical in
def ev (a : σ → B) : Ser O σ →ₐ[O] B :=
  if h : ∃ f : Ser O σ →ₐ[O] B, ∀ i, f (X O i) = a i then h.choose else (Algebra.ofId O B).comp (const O)
def cut (Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop) : Ideal (Ser O σ) :=
  ⨅ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : ArtinSoluble.CA.IsCNL B) (f : Ser O σ →ₐ[O] B) (_ : IsLocalHom f)
    (_ : Φ B fun i => f (X O i)), RingHom.ker f
end Ser
attribute [irreducible] Ser Ser.X Ser.const

class AnalyticLocalRing (B : Type) [CommRing B] [IsLocalRing B] [Algebra O B] : Prop where
  loc : IsLocalHom (algebraMap O B)
  sep : IsHausdorff (maximalIdeal B) B
  ex : ∀ {σ : Type} (a : σ → B), (∀ i, a i ∈ maximalIdeal B) → ∃ f : Ser O σ →ₐ[O] B, ∀ i, f (Ser.X O i) = a i

variable {O σ} {L R U : Type} [CommRing L] [CommRing R] [CommRing U]

def sat (I 𝔭 : Ideal R) : Ideal R := .span {r | ∃ u ∉ 𝔭, u * r ∈ I}
def codim (I 𝔭 : Ideal R) : ℕ∞ := (𝔭.map (Ideal.Quotient.mk I)).height
def RegAt (I 𝔭 : Ideal R) : Prop := ∃ _ : 𝔭.IsPrime, IsRegularLocalRing (Localization.AtPrime 𝔭 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔭)))

def Jacobian (f : L →+* U) (𝔭 : Ideal U) : Prop :=
  ∃ (a c : ℕ) (π : MvPowerSeries (Fin a) L →+* U) (e : Fin c → MvPowerSeries (Fin a) L)
    (d : Fin c → Derivation L (MvPowerSeries (Fin a) L) (MvPowerSeries (Fin a) L)),
    Function.Surjective π ∧ π.comp MvPowerSeries.C = f ∧ (∀ i, π (e i) = 0) ∧
      RingHom.ker π ≤ sat (.span (Set.range e)) (𝔭.comap π) ∧ π (Matrix.of fun i k => d i (e k)).det ∉ 𝔭

section
variable [Algebra O L] [Algebra O U]
structure SmoothAt (f : L →ₐ[O] U) (𝔠 : Ideal L) (I 𝔭 : Ideal U) : Prop where
  cnl : ArtinSoluble.CA.IsCNL (L ⧸ 𝔠)
  prime : 𝔭.IsPrime
  mem : I ≤ 𝔭
  le : 𝔠 ≤ I.comap f
  jac : Jacobian (Ideal.quotientMap I f.toRingHom le) (𝔭.map (Ideal.Quotient.mk I))

def Tan (f : L →ₐ[O] U) (s : Set L) : Submodule U (L →ₗ[O] U) where
  carrier := {d | (∀ a b, d (a * b) = f a * d b + f b * d a) ∧ ∀ a ∈ s, d a = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun _ _ => by simp only [LinearMap.add_apply, a.1, b.1]; ring, fun x h => by simp [a.2 x h, b.2 x h]⟩
  smul_mem' _ _ a := ⟨fun _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul, a.1]; ring, fun x h => by simp [a.2 x h]⟩
end

def IsRat (Y : Ideal R) (Φ : R → R → Prop) : Prop := ∃ a, ∃ b ∉ Y, ∀ a' b', Φ a' b' ↔ a' * b - a * b' ∈ Y
def DefAt (Φ : R → R → Prop) (𝔭 : Ideal R) : Prop := ∃ a, ∃ b ∉ 𝔭, Φ a b
def InCodimOne (Y 𝔷 : Ideal R) (Φ : Ideal R → Prop) : Prop := ∀ 𝔮 : Ideal R, 𝔮.IsPrime → Y ≤ 𝔮 → 𝔮 ≤ 𝔷 → codim Y 𝔮 ≤ 1 → Φ 𝔮

variable (w : R) (I : ℕ → Ideal R)

def FlatAt (𝔭 : Ideal R) : Prop := ∀ m, ∀ r ∈ I 1, ∃ u ∉ 𝔭, ∃ s, u * r - w * s ∈ I m

structure IsRibbon (J : Ideal R) : Prop where
  prime : J.IsPrime
  zero : I 0 = ⊤
  one : I 1 = J
  anti : Antitone I
  mul : ∀ m r, w * r ∈ I (m + 1) ↔ r ∈ I m
  cancel : ∀ m r, ∀ u ∉ J, u * r ∈ I m → r ∈ I m
  flat : FlatAt w I J

abbrev RibbonAt (J : Ideal R) : Prop := IsRibbon w (fun m => sat (I m) J) J

def Jet (m : ℕ) (r a b : R) : Prop := b * r - a * w ^ m ∈ I (m + 1)

def Err (f : R → U) (G : ℕ → Ideal U) (m : ℕ) (r : R) (a b : U) : Prop :=
  ∀ u s, u * r - w * s ∈ I (m + 1) → Jet (f w) G m (f (u * r - w * s)) (a * f u) b

end ArtinAllFields.EF

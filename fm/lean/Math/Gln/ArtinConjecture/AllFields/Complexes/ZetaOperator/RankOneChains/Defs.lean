import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) (S : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ)

variable (p) in
abbrev Ok : Prop := IsChar p S fun _ : Fin 1 => χ

abbrev Pic : Type := GA K 1 ⧸ latOne p S ⊔ X.emb.range

def delta (ℓ a : GA K 1) : R := if ℓ⁻¹ * a ∈ latOne p S then χ⁻¹ (part S (X.cls a)) else 0

def gen (ℓ : GA K 1) (s : List (SubspaceFlagVertex K 1)) : (X.one S χ).Ch := Sys.of _ s (delta X S χ ℓ)

abbrev tr (h : GA K 1) : Module.End R (X.one S χ).Ch := Sys.map _ _ id fun f a => f (a * part Sᶜ h)

abbrev chg (φ : R →+* R') (χ' : (Af K)ˣ →* R'ˣ) : (X.one S χ).Ch →ₛₗ[φ] (X.one S χ').Ch := change φ.toSemilinearMap _ _

variable (R) in
def massAt (c : Pic X S) : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] R :=
  Sys.desc _ fun s f => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, if (x.out : Pic X S) = c then f x.out else 0 else 0

def IsCap (τ : Chr q K) (k : ℕ) (κ : Module.End R (X.one S χ).Ch) : Prop := ∃ χ' : (Af K)ˣ →* (Cyc R q)ˣ,
  (∀ x, (χ' x).val = .single (τ x) (χ x).val) ∧ IsIteratedBockstein R q (chg X S χ' (Cyc.aug R q).toRingHom χ) k κ

structure IsPolar (p : ℕ) (S : Set (Pl K)) (la : (Af K)ˣ → R) : Prop where
  cls : IsClassFn S la
  kills : KillsJ S la
  pro : ∃ k, ∀ x y, la (x * y ^ p ^ k) = la x

end ArtinAllFields.Zeta.RankOneChains

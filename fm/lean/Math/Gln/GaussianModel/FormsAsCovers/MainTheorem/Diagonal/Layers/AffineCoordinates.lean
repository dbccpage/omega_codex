import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Set
open Grand.Variety (ev od tens)
open scoped ENNReal Pointwise

variable {R : Type} [OpField R]

def pow (N : Set R) : ℕ → Set R
  | 0 => 1
  | k + 1 => tens N (pow N k)

structure Degrees (root : ℕ → R →ₒ R) where
  of : ℝ → AddSubgroup R
  one {t : ℝ} : 0 ≤ t → 1 ∈ of t
  mul {s t : ℝ} {f g : R} : f ∈ of s → g ∈ of t → ev f * od g ∈ of (s + t)
  copy (γ : 𝔖) {t : ℝ} {f : R} : f ∈ of t → γ • f ∈ of t
  flow {k : ℕ} {t : ℝ} {f : R} : k ≠ 0 → (root k f ∈ of t ↔ f ∈ of (k * t))

instance {root : ℕ → R →ₒ R} : CoeFun (Degrees root) fun _ => ℝ → AddSubgroup R := ⟨Degrees.of⟩

variable (R) in
structure Room where
  root : ℕ → R →ₒ R
  onto {k : ℕ} : k ≠ 0 → Function.Surjective (root k)
  sec : Degrees root
  mul_sec {s t : ℝ} {f g : R} : f ∈ sec s → g ∈ sec t → f * g ∈ sec (s + t)
  poly : Subring R
  poly_mem {t : ℝ} {f : R} : f ∈ sec t → f ∈ poly
  copy_poly (γ : 𝔖) {f : R} : f ∈ poly → γ • f ∈ poly
  root_poly {k : ℕ} {f : R} : k ≠ 0 → (root k f ∈ poly ↔ f ∈ poly)
  swaps (γ : 𝔖) (Z : Finset R) : ∃ c ∈ sec 0, ∃ c' ∈ sec 0, c * c' = 1 ∧ ∀ z ∈ Z, c * z = γ • z * c
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module R Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass R Λ Amb]
  Γ : ℝ → Submodule Λ Amb
  smul_mem {D t : ℝ} {f : R} {ξ : Amb} : f ∈ sec D → ξ ∈ Γ t → f • ξ ∈ Γ (D + t)
  d : ℕ
  dim : d ≠ 0
  vol : ℝ
  vol_pos : 0 < vol
  len_eq {t : ℝ} : 0 < t → G (Γ t) ⊥ = .ofReal (vol * t ^ d)

attribute [instance] Room.ring Room.group Room.left Room.right Room.comm

namespace Room

variable (M : Room R)

abbrev act (f : R) : M.Amb →ₗ[M.Λ] M.Amb := DistribSMul.toLinearMap M.Λ M.Amb f

def mul (Z : Set R) (t : ℝ) : Submodule M.Λ M.Amb := ⨆ f ∈ Z, (M.Γ t).map (M.act f)

def size (Z : Set R) (t : ℝ) : ℝ := (M.G (M.mul Z t) ⊥).toReal

abbrev len (t : ℝ) : ℝ := M.vol * t ^ M.d

abbrev span (g : Set R) : Submodule M.poly.op R := .span _ g

def ideal (g : Set R) : Submodule M.Λ M.Amb := ⨆ t, M.mul (M.sec t ∩ M.span g) t

def long (m : ℕ) (Z : Set R) : Set R := M.root m '' pow Z m

def IsDen (σ : R) : Prop := ∃ τ ∈ M.poly, τ * σ = 1

structure HasVolume (C D s : ℝ) (X : Set R) (v : ℝ) : Prop where
  tendsto {a : ℕ} : a ≠ 0 → Tendsto (fun m => M.size (pow (M.long m X) a) (a * s)) atTop (𝓝 (a ^ M.d * v))
  layer {B : Set R} {w : ℝ} (a : ℕ) : B.Finite → B ⊆ M.sec D → v < w → (∀ᶠ m in atTop, ∀ᶠ k in atTop, M.size (M.long k (M.long m X ∪ B)) s ≤ w) →
    ∀ᶠ m in atTop, M.size (tens (M.long m X ∪ B) (pow (M.long m X) a)) ((a + 1) * s) ≤ (a + 1) ^ M.d * (v + C * (M.len (D + s) / v) * (w - v) / (a + 1))

structure Rules : Prop where
  generate {a t : ℝ} : 0 ≤ a → 0 < t → M.G (M.Γ (a + t)) (M.mul (M.sec a) t) = 0
  scale {k : ℕ} {Z : Set R} {D : ℝ} (t : ℝ) : k ≠ 0 → Z ⊆ M.sec D → M.size Z (k * t) = k ^ M.d * M.size (M.root k '' Z) t
  small {f : R} {D t : ℝ} : f ∈ M.sec D → 0 ≤ D → 0 < t → M.size {f} t ≤ ‖f‖ * M.len (D + t)
  flat {σ : R} {Z : Set R} {E D t s T r : ℝ} : σ ∈ M.sec E → Z.Finite → Z ⊆ M.sec D → 0 < t → 0 < s → M.G (M.mul {σ} t) (M.mul Z T) < .ofReal r →
    M.len t - r ≤ M.size {z | z ∈ M.sec t ∧ σ * z ∈ M.span Z} s
  solve {Z : Set R} {D t T r : ℝ} : Z.Finite → Z ⊆ M.sec D → 0 < t → M.G (M.Γ t) (M.mul Z T) < .ofReal (r * M.len t) → ∃ τ ∈ M.sec t, τ ∈ M.span Z ∧ 1 - r < ‖τ‖
  volumes : ∃ C > 0, ∀ ⦃X : Set R⦄ ⦃D : ℝ⦄ ⦃s : ℚ⦄, X.Finite → X ⊆ M.sec D → (∃ u ∈ X, IsUnit u) → 0 ≤ D → 0 < s → ∃ v, M.HasVolume C D s X v

structure Contacts where
  tot : Degrees M.root
  tot_le (H : ℝ) : ∃ D, tot H ≤ M.sec D
  complete (f : R) : ∃ c ∈ tot 0, ‖c‖ ≤ 1 - ‖f‖ ∧ IsUnit (f + c)
  Faint : (θ ε : ℝ) → Set R → Prop
  mono {θ θ' ε ε' : ℝ} {N N' : Set R} : Faint θ ε N → θ' ≤ θ → ε ≤ ε' → N' ⊆ N → Faint θ' ε' N'
  union {θ ε ε' : ℝ} {N N' : Set R} : Faint θ ε N → Faint θ ε' N' → Faint θ (ε + ε') (N ∪ N')
  one : Faint 0 0 1
  of_norm (θ : ℝ) {f : R} {H ε : ℝ} : f ∈ tot H → ‖f‖ < ε → Faint θ ε {f}
  moved (J : Site ↪ Site) {θ ε : ℝ} {N : Set R} : Faint θ ε N → Faint θ ε (move J '' N)
  flow {k : ℕ} {θ ε : ℝ} {N : Set R} : k ≠ 0 → (Faint θ ε (M.root k '' N) ↔ Faint (k * θ) ε N)
  tens {θ r ε α β : ℝ} {N N' : Set R} : Faint θ ε N → Faint r α N' → Faint (r - θ) β N' → Faint r (ε * α + β) (tens N N')

namespace Contacts

variable {M} (C : M.Contacts)

structure Rel (H θ ε : ℝ) (g : Set R) : Prop where
  finite : g.Finite
  tot : g ⊆ C.tot H
  faint : C.Faint θ ε g

def Near (H θ ε : ℝ) (Z : Set R) : Prop := ∃ g, C.Rel H θ ε g ∧ Z ⊆ M.span g

def least (H θ t : ℝ) : ℝ≥0∞ := ⨆ ε > 0, ⨅ (g) (_ : C.Rel H (θ - ε) ε g), M.G (M.Γ t) (M.ideal g)

def mult (θ : ℝ) : ℝ≥0∞ := ⨅ H, ⨆ t, C.least H θ t

end Contacts

end Room

end FormsAsCovers.Summit.Diagonal.Layers

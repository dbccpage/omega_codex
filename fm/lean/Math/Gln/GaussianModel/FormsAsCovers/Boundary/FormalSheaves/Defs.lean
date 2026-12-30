import Gln.GaussianModel.FormsAsCovers.Boundary.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.DegreeNorms

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter
variable {P : Type} {n : ℕ} (T : Sheaves P) (τ : P → ℝ)

structure Cones where
  obj : Multiset (P → ℝ) → T.Ob
  Dies : (P → ℝ) → Multiset (P → ℝ) → Prop
  eff {D l} : Dies D l → T.Eff D ∧ ∀ u ∈ l, T.Eff u
  mono {D D' l} : Dies D l → D' ∈ T.Div → D ≤ D' → Dies D' l
  self {u l} : T.Eff u → (∀ v ∈ l, T.Eff v) → Dies (2 • u) (u ::ₘ l)
  cons {D u l} : Dies D l → T.Eff u → Dies (2 • D) (u ::ₘ l)
  inf {D D' l} : Dies D l → Dies D' l → D ⊓ D' ∈ T.Div → Dies (2 • (D ⊓ D')) l
  cone {l u} {R : ℕ} : Dies (R • τ) l → T.Eff u → obj (u ::ₘ l) = T.cone u (obj l)
  add {l u v} {R R' : ℕ} : Dies (R • τ) (u ::ₘ l) → Dies (R' • τ) (v ::ₘ l) →
    T.Ext (T.twist (-v) (obj (u ::ₘ l))) (obj ((u + v) ::ₘ l)) (obj (v ::ₘ l))
  kills {D l} {R : ℕ} : Dies (R • τ) l → Dies D l → T.Kills D (obj l)
  mass {l} {R : ℕ} : Dies (R • τ) l → T.mass (obj l) ≤ T.mass (obj (R • τ ::ₘ l))

variable {T τ} in
def Cones.deg (X : Cones T τ) (χ : T.Ob → ℝ) (ζ : Tests.Poly P) (l : Multiset (P → ℝ)) : ℝ :=
  T.act (MvPolynomial.aeval T.log ζ * (l.map T.todd).prod) χ (X.obj l)

variable [Divisors P] (S : Support P n)

variable (P) in
def allPlaces : Space P where
  Convex := { carrier := {u | IsConvex u}, zero_mem' := .zero, add_mem' := IsConvex.add, smul_mem' c _ h := IsConvex.const_mul h c.2 }
  sup_mem := IsConvex.max

structure Family {ι : Type*} (F : Filter ι) where
  T : ι → Sheaves P
  sheaf (i) : Cones (T i) S.band
  χ (i) : (T i).Ob → ℝ
  rich : Tendsto T F (allPlaces P).rich
  const : ∃ C, ∀ᶠ i in F, (T i).C = C
  band : IsDivisor S.band
  test (i) : (T i).IsTest (fun _ => True) 1 (χ i)
  mass (i) : (T i).mass ((sheaf i).obj {S.band}) ≤ 1
  generic {N} : N ≠ 0 → IsDivisor (fun p => legs (S.chain p) N) ∧
    ∀ᶠ i in F, ∀ D l, (T i).Eff D → (sheaf i).Dies (D + fun p => legs (S.chain p) N) l → (sheaf i).Dies D l
  cells {a} : a ∈ S.cells → ∃ (b Z : P → ℝ) (m : ℕ), IsDivisor b ∧ Small S.chain Z ∧ b ≤ m • a⁺ + Z ∧ ∀ᶠ i in F, (sheaf i).Dies b 0

end FormsAsCovers.Boundary

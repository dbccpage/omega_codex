module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.VectorFields
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.Atlas
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Cech.SerreVanishing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Projective TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def away (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def monomialOf {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem monomialOf_mem_piece (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : monomialOf y β ∈ piece B y m := by
  induction m with
  | zero => simp [monomialOf, piece, Submodule.one_eq_span]
  | succ m ih =>
    rw [monomialOf, Fin.prod_univ_castSucc, piece, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure GradedFamily (g : ℕ) where
  Coordinate : Type
  Covector : Type
  Open : Type
  Form : Type
  Frame : Type
  Member : Type
  [coordinateFintype : Fintype Coordinate]
  [coordinateOrder : LinearOrder Coordinate]
  [covectorFintype : Fintype Covector]
  [openFintype : Fintype Open]
  [formFintype : Fintype Form]
  [frameFintype : Fintype Frame]
  [memberFintype : Fintype Member]
  [memberDecEq : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : Coordinate → K
  coord_ne_zero : ∀ a, coord a ≠ 0
  scale_coord : ∀ a, scale (coord a) = coord a
  origin : Coordinate
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  scale_den : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  covector : Covector → Fin g → K
  volume : K
  minor : (Fin g → Covector) → R
  covectorDegree : ℕ
  volumeDegree : ℕ
  scale_deriv : ∀ j f, scale (deriv j f) = deriv j (scale f)
  scale_covector : ∀ e j, scale (covector e j) = 2 ^ covectorDegree * covector e j
  scale_volume : scale volume = 2 ^ volumeDegree * volume
  parallelism : ∀ k, Parallelism (away K (den k)) Covector g coord
  parallelism_deriv : ∀ k j f, (parallelism k).deriv j f = deriv j f
  parallelism_covector : ∀ k, (parallelism k).covector = covector
  parallelism_volume : ∀ k, (parallelism k).volume = volume
  parallelism_minor : ∀ k E, (parallelism k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (away K (den k)) (chart (away K (den k)) coord c)
  faithful : ∀ k c, (parallelism k).Faithful c
  graded : ∀ k, IsGradedFamily (away K (den k)) coord
  order : ℕ
  vanish : ∀ k (B' : Type) [CommRing B'] [Algebra (away K (den k)) B'] (q m : ℕ), order ≤ m →
    Cech.Vanish
      (Cech.quotientVariable (RingHom.ker (aeval (R := away K (den k)) coord)) (Unit →₀ B'))
      (Cech.quotientDegree (RingHom.ker (aeval (R := away K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (away K (den k)) (piece (away K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (away K (den k)) (piece (away K (den k)) coord order) = rank + 1
  formValue : Form → (Fin (order + 2) → Coordinate) → R
  formDegree : ℕ
  scale_formValue : ∀ l γ,
    scale (algebraMap R K (formValue l γ)) = 2 ^ formDegree * algebraMap R K (formValue l γ)
  form : ∀ k, Form → piece (away K (den k)) coord (order + 2) →ₗ[away K (den k)] away K (den k)
  form_monomial : ∀ k l γ, form k l ⟨monomialOf coord γ, monomialOf_mem_piece _ _ _⟩ = algebraMap R _ (formValue l γ)
  form_split : ∀ k, ∃ s : Form → piece (away K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  bad : ℕ
  independent : ∀ k (A : Type) [Field A] (x : away K (den k) →+* A), (bad : A) ≠ 0 → ∃ β : Fin rank → Fin order → Coordinate,
    LinearIndependent A fun b (l : (Fin g → Covector) × Fin g × Form) => x (form k l.2.2
      ⟨_, (parallelism k).pow_mul_field_mem_piece coord_ne_zero l.1 l.2.1 origin
        (monomialOf_mem_piece _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : away K (den k) →+* A),
    ∃ e : chart (away K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  jacobianDegree : ℕ
  scale_frame : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  scale_jacobian : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ jacobianDegree * algebraMap R K (jacobian f)
  smooth_base : ∀ k, Algebra.FormallySmooth ℤ (away K (den k))
  weakFrame : ∀ k f, Section.WeakFrame ℤ (fun i => algebraMap R (away K (den k)) (frame f i))
    (algebraMap R (away K (den k)) (jacobian f))

attribute [instance] GradedFamily.coordinateFintype GradedFamily.coordinateOrder GradedFamily.covectorFintype
  GradedFamily.openFintype GradedFamily.formFintype GradedFamily.frameFintype GradedFamily.memberFintype
  GradedFamily.memberDecEq

namespace GradedFamily

variable {g : ℕ} (F : GradedFamily R K g)

structure Reduction (k : Type) [Field k] where
  Red : Type
  [redRing : CommRing Red]
  [redDomain : IsDomain Red]
  [redAlgebra : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [graded : GradedAlgebra grade]
  adjoin_red : Algebra.adjoin k (Set.range red) = ⊤
  red_mem : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  bad_ne_zero : (F.bad : k) ≠ 0
  red_den_ne_zero : ∀ i, red (F.den i) ≠ 0
  red_jacobian_ne_zero : ∀ f, red (F.jacobian f) ≠ 0
  hartogs : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (away K (F.den i)) L],
    (∀ r, algebraMap (away K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[away K (F.den i)] (⟨_, div_mem_chart F.coord a c⟩ : chart (away K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[away K (F.den i)] chart (away K (F.den i)) F.coord c)

attribute [instance] Reduction.redRing Reduction.redDomain Reduction.redAlgebra Reduction.graded

def setting {k : Type} [Field k] (ρ : F.Reduction k) : Section.Setting k where
  Base := R
  Red := ρ.Red
  Chart := F.Coordinate
  Func := Fin F.order → F.Coordinate
  Form := (Fin g → F.Covector) × Fin g × F.Form
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  formOrder := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  jacobianDegree := F.jacobianDegree
  jacobian_mem f := ρ.red_mem _ _ (F.scale_jacobian f)
  funcDegree := 0
  formDegree := F.formDegree + F.volumeDegree + (g - 1 : ℤ) * F.covectorDegree
  volumeDegree := -F.volumeDegree

end GradedFamily

def AtlasOfFamily : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : GradedFamily R K g) (k : Type) [Field k] (ρ : F.Reduction k), Nonempty F.Open →
      ∃ 𝒜 : Section.Atlas (F.setting ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.Covers x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular x

end AbcNumberFields.ThetaHeights

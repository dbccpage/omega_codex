import Mathlib
import Gln.GaussianModel.ArthurParameters.Statement.Group

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped AdeleRing
variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))

open Classical in
def adeleAt : v.adicCompletion E →ₙ+* 𝔸[E] where
  toFun x := (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletionIntegers E) v x)
  map_zero' := Prod.ext rfl (Subtype.ext (Pi.single_zero v))
  map_add' x y := Prod.ext (add_zero _).symm (Subtype.ext (Pi.single_add v x y))
  map_mul' x y := Prod.ext (mul_zero _).symm (Subtype.ext (Pi.single_mul v x y))

def matrixAt : GL n (v.adicCompletion E) →* GL n 𝔸[E] := Units.map
  { toFun h := 1 + (h - 1).map (adeleAt v)
    map_one' := by simp
    map_mul' g h := by
      have e : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      simp only [e, Matrix.map_add _ (map_add _), Matrix.map_mul]
      noncomm_ring }

namespace Chevalley
variable {C : Cartan ι} (G : Chevalley C n)

theorem matrixAt_exp {h : GL n (v.adicCompletion E)} {X c} (e : h.1 = exp X c) : (matrixAt v h).1 = exp X (adeleAt v c) := by
  have pow (k : ℕ) : adeleAt v (c ^ (k + 1)) = adeleAt v c ^ (k + 1) := by induction k <;> simp_all [pow_succ]
  have int (x) (m : ℤ) : adeleAt v (x * m) = adeleAt v x * m := by simp only [← zsmul_eq_mul', map_zsmul]
  ext a b
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero n _ ⟨a⟩)
  change (1 : Matrix n n _) a b + adeleAt v (h.1 a b - (1 : Matrix n n _) a b) = _
  simp [e, exp, hm, Finset.sum_range_succ', Matrix.sum_apply, pow, int, -map_mul, add_comm, one_apply]

def place : G.points (v.adicCompletion E) →* G.points 𝔸[E] :=
  ((matrixAt v).comp (Subgroup.subtype _)).codRestrict _ fun x => (show G.points _ ≤ (G.points 𝔸[E]).comap (matrixAt v) from
    (Subgroup.closure_le _).2 fun _ ⟨i, _, h⟩ => Subgroup.subset_closure ⟨i, _, h.imp (matrixAt_exp v) (matrixAt_exp v)⟩) x.2

variable (E) in
def rational : Subgroup (G.points 𝔸[E]) := ((G.points E).map (GeneralLinearGroup.map (algebraMap E 𝔸[E]))).subgroupOf _

variable (E) in
abbrev Space := G.points 𝔸[E] ⧸ G.rational E

instance (priority := high) : MeasurableSpace (G.Space E) := borel _

def integral : Subgroup (G.points (v.adicCompletion E)) :=
  ((G.points (v.adicCompletionIntegers E)).map (GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)))).subgroupOf _

def hecke (x : G.points (v.adicCompletion E)) (f : G.points (v.adicCompletion E) → ℂ) : ℂ :=
  ∑ᶠ y ∈ MulAction.orbit (G.integral v) (QuotientGroup.mk x : _ ⧸ G.integral v), f y.out

def IsPlaneWave (g : ι → ℂˣ) (f : G.points (v.adicCompletion E) → ℂ) : Prop :=
  ∀ (x u μ) (ϖ : (v.adicCompletion E)ˣ), ∀ k ∈ G.integral v, G.IsUnipotent u → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
    x.1 = u * G.cochar μ ϖ * k.1 → f x = ∏ i, (g i / v.asIdeal.absNorm : ℂ) ^ μ i

def InSpectrum (g : ι → ℂˣ) : Prop :=
  ∃ (m : Measure (G.Space E)) (f : _), IsProbabilityMeasure m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m ∧ G.IsPlaneWave v g f ∧
    ∀ S : Finset (G.points (v.adicCompletion E)), ∀ ε > 0, ∃ φ : G.Space E → ℂ,
      Measurable φ ∧ eLpNorm φ 2 m = 1 ∧ (∀ k ∈ G.integral v, ∀ ω, φ (G.place v k • ω) = φ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω => G.hecke v x (fun y => φ (G.place v y⁻¹ • ω)) - G.hecke v x f * φ ω) 2 m < ε

end Chevalley

def HasArthurForm {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H) (q : ℕ) (g : ι → ℂˣ) : Prop :=
  ∃ (s : L ≃ₗ⁅ℂ⁆ L) (u : ι → ℂ) (d : ι → ℤ) (h e f : L),
    (∀ i, ‖u i‖ = 1 ∧ s (b.e i) = u i • b.e i ∧ s (b.f i) = (u i)⁻¹ • b.f i) ∧
    (h ∈ H ∧ ∀ i, ⁅h, b.e i⁆ = d i • b.e i) ∧
    (⁅h, e⁆ = 2 • e ∧ ⁅h, f⁆ = -(2 • f) ∧ ⁅e, f⁆ = h) ∧ (s e = e ∧ s f = f) ∧
    ∀ i, g i = u i * (√q : ℝ) ^ d i

namespace Chevalley
variable {C : Cartan ι} (G : Chevalley C n)

def Arthur : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ), G.InSpectrum v g →
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ →
    HasArthurForm b v.asIdeal.absNorm g

end Chevalley
end ArthurParameters

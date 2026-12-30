import Gln.GaussianModel.Arakelov.Digits.DigitsInRingsCost
import Gln.GaussianModel.Varieties.Jets.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.EtaleCoordinates

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (Idx evalFst)
open Fintype (card)
open scoped Kronecker
variable {k σ σ' I G : Type} [CommRing k] [AddCommGroup G] {X Y : Variety k} {U V W : I → Type}

def ShortDeg (u : I → ℕ) (g : I → G) : Prop := ∀ φ : G →+ ℤ, Short u fun i => (φ (g i)).natAbs

variable (X) in
class Standard where
  {ι σ : Type}
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  [finite : Finite σ]
  block : σ → ι
  degree : X.G ≃+ (ι → ℤ)
  reduce : MvPolynomial σ k →ₐ[k] X.A
  deg_eq (g) : X.deg g = ((spaces k block).deg (degree g)).map reduce.toLinearMap
  irr_eq : X.irr = Ideal.map (R := MvPolynomial σ k) reduce (spaces k block).irr

attribute [instance_reducible, instance] Standard.fintype Standard.dec
attribute [instance] Standard.finite

instance {ι : Type} [Fintype ι] [DecidableEq ι] [Finite σ] (b : σ → ι) : Standard (spaces k b) :=
  ⟨b, .refl _, .id .., fun _ => (Submodule.map_id _).symm, (Ideal.map_id _).symm⟩

instance [e : Standard X] (J : Ideal X.A) [X.Homog J] : Standard (X.cut J) :=
  ⟨e.block, e.degree, (Ideal.Quotient.mkₐ k J).comp e.reduce, fun g => (congrArg _ (e.deg_eq g)).trans (Submodule.map_comp ..).symm,
    (congrArg _ e.irr_eq).trans (Ideal.map_map e.reduce.toRingHom _)⟩

@[instance_reducible] def _root_.GaussianVarieties.Embedded.standard {S} (e : GaussianVarieties.Embedded X S) : Standard X :=
  ⟨(Sigma.fst : S.Var → _), e.degree.symm, e.reduce, fun g => e.degree.apply_symm_apply g ▸ (e.deg_eq _).trans (by simp; rfl),
    e.irr_eq.trans (.trans (prod_congr rfl fun i _ => .trans (congrArg _ (by ext; simp)) (Ideal.map_span ..).symm) (map_prod (Ideal.mapHom e.reduce) ..).symm)⟩

variable (X) in
class Base (d : outParam ℕ) : Prop where
  [domain : IsDomain k]
  [principal : IsPrincipalIdealRing k]
  ground : IsField k ∨ NumberField (FractionRing k)
  [projective : X.Projective]
  [flat : Module.IsTorsionFree k X.A]
  [smooth : X.IsSmooth]
  torsion : X.torsion X.A = ⊥
  dim (z : X.Point) : ∃ (s : X.Form) (y : Fin d → X.A), s.val ∉ z.ideal ∧ s.Coordinates y

variable (X) in
structure Frame (d : ℕ) where
  V : X.G → Idx
  vec (g) : V g → X.A
  cov (g) : V g → X.A →ₗ[k] k
  vec_mem (g p) : vec g p ∈ X.deg g
  sum {g f} : f ∈ X.deg g → ∑ p, cov g p f • vec g p = f
  vec_digits {I : Type} {u : I → ℕ} {g} (p : ∀ i, V (g i)) : ShortDeg u g → Digits u fun i => vec _ (p i)
  cov_digits {I : Type} {u : I → ℕ} {g f} (p : ∀ i, V (g i)) : ShortDeg u g → Digits u f → Digits u fun i => cov _ (p i) (f i)
  card_le {I : Type} {u : I → ℕ} {g} : ShortDeg u g → ∃ C, ∀ i, card (V (g i)) ≤ C * (u i + 1) ^ d

namespace Frame
variable {d : ℕ} (F : Frame X d)

def IsBasis : Prop := ∀ g p q, F.cov g p (F.vec g q) = if p = q then 1 else 0

def push (g g' : X.G) : (X.prod Y).A →+ Matrix (F.V g) (F.V g') Y.A :=
  .mk' (fun f => .of fun p q => evalFst (F.cov g' q) ((X.fst Y).ring (F.vec g p) * f)) fun _ _ => by ext; simp only [mul_add, map_add]; rfl

def gather {g : X.G} (v : F.V g → Y.A) : (X.prod Y).A := ∑ p, (X.fst Y).ring (F.vec g p) * (X.snd Y).ring (v p)

end Frame

variable (X) in
def diagonal : Ideal (X.prod X).A :=
  .span {z | ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, z = (X.fst X).ring a * (X.snd X).ring b - (X.fst X).ring b * (X.snd X).ring a}

variable (X Y) in
abbrev flip : Map (Y.prod X) (X.prod Y) := (Y.snd X).pair (Y.fst X)

@[simps deg val] def box (x : X.System σ) (y : Y.System σ') : (X.prod Y).System (σ × σ') where
  deg := (x.deg, y.deg)
  val j := (X.fst Y).ring (x.val j.1) * (X.snd Y).ring (y.val j.2)
  mem j := (X.prod Y).mul_mem ((X.fst Y).map_mem (x.mem _)) ((X.snd Y).map_mem (y.mem _)) (Prod.ext (add_zero _) (zero_add _))
  irr_le := by
    refine (Ideal.mul_mono ((Ideal.map_mono x.irr_le).trans (Ideal.map_radical_le _)) ((Ideal.map_mono y.irr_le).trans (Ideal.map_radical_le _))).trans ?_
    refine Ideal.mul_le_inf.trans ((Ideal.radical_mul ..).ge.trans (Ideal.radical_mono ?_))
    rw [Ideal.map_span, Ideal.map_span, Ideal.span_mul_span]
    exact Ideal.span_mono (by rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩; exact ⟨(i, j), rfl⟩)

section
variable (x : X.System σ) (u : I → ℕ) [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

variable (X) in
structure Matrices (g : X.G) (f : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  digits : Digits₂ u f
  mem (i v w) : f i v w ∈ X.deg (u i • g)

structure IsSplit (c : ℕ) (g : X.G) (f : ∀ i, Matrix (V i) (W i) X.A) : Prop extends Matrices X u g f where
  out (j) : ∃ h, Matrices X u (c • x.deg - g) h ∧ ∀ i, f i * (h i : Matrix (W i) (V i) X.A) * f i = x.val j ^ (c * u i) • f i

structure IsExact [∀ i, DecidableEq (V i)] (c : ℕ) (g g' : X.G) (f : ∀ i, Matrix (U i) (V i) X.A) (f' : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  left : Matrices X u g f
  right : Matrices X u g' f'
  zero (i) : f i * f' i = 0
  out (j) : ∃ h h', Matrices X u (c • x.deg - g) h ∧ Matrices X u (c • x.deg - g') h' ∧
    ∀ i, (h i : Matrix (V i) (U i) X.A) * f i + f' i * (h' i : Matrix (W i) (V i) X.A) = x.val j ^ (c * u i) • 1
end

variable (X) in
structure Arrow where
  (a b : X.G)
  {V W : ℕ+ → Type}
  [fintypeV (n) : Fintype (V n)]
  [fintypeW (n) : Fintype (W n)]
  mat (n) : Matrix (V n) (W n) X.A

attribute [instance] Arrow.fintypeV Arrow.fintypeW

namespace Arrow

abbrev free (a : X.G) (V : ℕ+ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] : Arrow X := ⟨a, a, fun n => (1 : Matrix (V n) (V n) X.A)⟩

abbrev line (a : X.G) : Arrow X := free a fun _ => Unit

abbrev times (f : Arrow X) (L : ℕ+ → Type) [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] : Arrow X :=
  ⟨f.a, f.b, fun n => f.mat n ⊗ₖ (1 : Matrix (L n) (L n) X.A)⟩

abbrev pull (f : Arrow X) (p : Map Y X) : Arrow Y := ⟨p.deg f.a, p.deg f.b, fun n => (f.mat n).map p.ring⟩

abbrev push (f : Arrow (X.prod Y)) {d} (F : Frame X d) (g : X.G) : Arrow Y :=
  ⟨f.a.2, f.b.2, fun n : ℕ+ => Matrix.comp _ _ _ _ _ ((f.mat n).map (F.push ((n : ℕ) • (g + f.a.1)) ((n : ℕ) • (g + f.b.1))))⟩

structure Fits (f : Arrow X) (x : X.System σ) (T : Set X.G) (c r : ℕ) : Prop where
  left : f.a ∈ T
  right : f.b ∈ T
  split : IsSplit x (↑) c (f.b - f.a) f.mat
  card_le : ∃ C, ∀ n : ℕ+, card (f.V n) + card (f.W n) ≤ C * n ^ r

end Arrow

structure IsCount (x : X.System σ) (T : Set X.G) (c : ℕ) (l : Ultrafilter ℕ+) (ν : ℕ → Arrow X → ℝ) : Prop where
  dvd (q : ℕ+) : ∀ᶠ n : ℕ+ in l, (q : ℕ) ∣ n
  exact {U V W : ℕ+ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] [∀ n, DecidableEq (V n)] {r a b e}
      {f : ∀ n, Matrix (U n) (V n) X.A} {g : ∀ n, Matrix (V n) (W n) X.A} :
    Arrow.Fits ⟨a, b, f⟩ x T c r → Arrow.Fits ⟨b, e, g⟩ x T c r → IsExact x (↑) c (b - a) (e - b) f g → ν r ⟨a, b, f⟩ + ν r ⟨b, e, g⟩ = ν r (.free b V)
  extend {U V V' W : ℕ+ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (V' n)] [∀ n, Fintype (W n)] [∀ n, DecidableEq (V n)]
      [∀ n, DecidableEq (V' n)] {r a b e} {f : ∀ n, Matrix (U n) (V n ⊕ V' n) X.A} {g : ∀ n, Matrix (V n ⊕ V' n) (W n) X.A} :
    Arrow.Fits ⟨a, b, f⟩ x T c r → Arrow.Fits ⟨b, e, g⟩ x T c r → IsExact x (↑) c (b - a) (e - b) f g →
    Arrow.Fits ⟨a, b, (f · |>.toCols₁)⟩ x T c r → Arrow.Fits ⟨b, e, (g · |>.toRows₂)⟩ x T c r →
      ν r ⟨a, b, f⟩ + ν r ⟨b, e, (g · |>.toRows₂)⟩ = ν r ⟨a, b, (f · |>.toCols₁)⟩ + ν r (.free b V')
  times {f : Arrow X} {r s : ℕ} {t : ℝ} (L : ℕ+ → Type) [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] : f.Fits x T c r → (f.times L).Fits x T c (r + s) →
    Tendsto (fun n : ℕ+ => (card (L n) / n ^ s : ℝ)) l (𝓝 t) → ν (r + s) (f.times L) = t * ν r f
  bounded {V W : ℕ × ℕ+ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {a b} {f : ∀ i, Matrix (V i) (W i) X.A} : IsSplit x (·.2) c (b - a) f →
    ∃ C, ∀ m r (t : ℝ), Arrow.Fits ⟨a, b, fun n => f (m, n)⟩ x T c r → (∀ᶠ n : ℕ+ in l, card (V (m, n)) + card (W (m, n)) ≤ t * n ^ r) →
      |ν r ⟨a, b, fun n => f (m, n)⟩| ≤ C * t

structure Kernel (x : X.System σ) where
  ι : Idx
  coef : ι → ℝ
  legs : ι → ℕ
  arrow : ι → Arrow (X.prod X)
  width : ℕ
  fits (b) : (arrow b).Fits (box x x) (.range fun m : ℤ × ℤ => (m.1 • x.deg, m.2 • x.deg)) width (legs b)

def Fixes (x : X.System σ) {d} (F : Frame X d) {ι : Type} [Fintype ι] (coef : ι → ℝ) (legs : ι → ℕ) (f : ι → Arrow (X.prod X)) : Prop :=
  ∀ g, ∀ᶠ m : ℕ in atTop, ∃ (T : Finset X.G) (c : ℕ), (∀ b, ((f b).push F (g + m • x.deg)).Fits x T c (legs b + d)) ∧
    ∀ l ν, IsCount x T c l ν → ∑ b, coef b * ν (legs b + d) ((f b).push F (g + m • x.deg)) = ν 0 (.line (g + m • x.deg))

structure IsTaylor (x : X.System σ) {d} (F : Frame X d) (c t : ℕ) (g e : X.G) {W : ℕ+ → Type} [∀ n, Fintype (W n)]
    (f : ∀ n : ℕ+, Matrix (F.V ((n : ℕ) • g)) (W n) X.A) : Prop where
  zero (n : ℕ+) (v) : F.gather v ∈ diagonal X ^ (t * n) → v ᵥ* f n = 0
  out (j) : ∃ h : ∀ n : ℕ+, Matrix (W n) (F.V ((n : ℕ) • g)) X.A, Matrices X (↑) (c • x.deg - e) h ∧
    ∀ (n : ℕ+) p, F.gather ((x.val j ^ (c * n) • 1 - f n * h n : Matrix (F.V ((n : ℕ) • g)) (F.V ((n : ℕ) • g)) X.A) p) ∈ diagonal X ^ (t * n)

end Arakelov.Digit

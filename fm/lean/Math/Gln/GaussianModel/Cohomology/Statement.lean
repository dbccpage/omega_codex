import Mathlib

noncomputable section
namespace GaussianCohomology.Statement
open Filter Topology Function TensorProduct MvPolynomial
open scoped Classical BigOperators Quaternion

abbrev Sym := Equiv.Perm ℝ

def IsCountablySupportedIn {R : Type} [MulAction Sym R] (S : Set ℝ) (x : R) : Prop := ∃ T ⊆ S, T.Countable ∧ ∀ g : Sym, (∀ s ∈ T, g s = s) → g • x = x

def HasSwaps {R : Type} [Ring R] [Norm R] [MulAction Sym R] (B : Set R) : Prop :=
  ∀ (g : Sym) (T : Set ℝ) (s : Finset R), T.Countable → (∀ t ∈ T, g t = t) →
    ∀ ε > (0 : ℝ), ∃ θ ∈ B, IsUnit θ ∧ IsCountablySupportedIn Tᶜ θ ∧ ∀ x ∈ s, ‖θ * x - g • x * θ‖ < ε

class RealField (R : Type) extends Ring R, Norm R, MulSemiringAction Sym R where
  norm_one : ‖(1 : R)‖ = 1
  eq_zero {x : R} : ‖x‖ = 0 → x = 0
  add_le (x y : R) : ‖x + y‖ ≤ ‖x‖ + ‖y‖
  mul_le (x y : R) : ‖x * y‖ ≤ min ‖x‖ ‖y‖
  norm_add {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → ‖e + f‖ = ‖e‖ + ‖f‖
  regular (x : R) : ∃ y, x * y * x = x
  complete (x : ℕ → R) : (∀ n, ‖x (n + 1) - x n‖ ≤ 2⁻¹ ^ n) → ∃ y, Tendsto (‖x · - y‖) atTop (𝓝 0)
  divisible (n : ℕ) : Nonempty (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ →+* R)
  lies (x : R) : IsCountablySupportedIn .univ x
  tensor {S : Set ℝ} {x y : R} : IsCountablySupportedIn S x → IsCountablySupportedIn Sᶜ y → x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖
  swaps : HasSwaps (.univ : Set R)

variable {k R L : Type} [Field k] [RealField R] [Algebra k R] [RealField L] [Algebra k L]

def IsExtension (φ : R →ₐ[k] L) : Prop := ∀ x, ‖φ x‖ = ‖x‖ ∧ ∀ g : Sym, φ (g • x) = g • φ x

structure Galois (φ : R →ₐ[k] L) where
  extension : IsExtension φ
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [topological : IsTopologicalGroup G]
  [compact : CompactSpace G]
  act : G →* L →ₐ[k] L
  isExtension (g) : IsExtension (act g)
  continuous (x) : Continuous (‖act · x - x‖)
  fixed (x) : x ∈ Set.range φ ↔ ∀ g, act g x = x
  swaps : HasSwaps (.range φ)

attribute [instance] Galois.group Galois.topology

variable (k R) in
def Closed : Prop := ∀ (L : Type) [RealField L] [Algebra k L] (φ : R →ₐ[k] L), Galois φ → Surjective φ

def flagDistSq (p q : ℝ → R) : ℝ := 2 * ∫ s, ∫ t in Set.Iio s, ‖(1 - q t) * p s‖ + ‖(1 - p t) * q s‖

def flag {α : Type} [Fintype α] (H : α → R) (f : α → ℝ) (t : ℝ) : R := ∑ a with t ≤ f a, H a

def width {α : Type} [Fintype α] (ν : ℝ → R) (H : α → R) (f : α → ℝ) : ℝ :=
  (flagDistSq ν (flag H f) + flagDistSq ν (flag H (-f))) / 2 - flagDistSq ν (flag H 0) - ∑ a, ‖H a‖ * f a ^ 2

structure Steady {r : ℕ} (ν : ℝ → R) (H : Equiv.Perm (Fin r) → R) (δ : ℝ) : Prop where
  parts : CompleteOrthogonalIdempotents H
  le {s t} : s ≤ t → ν s * ν t = ν t
  bounded : ∃ b, ν (-b) = 1 ∧ ν b = 0
  norm_le : flagDistSq ν (flag H 0) ≤ 1
  question : ∃ (B : Matrix (Fin r → Bool) (Fin r → Bool) ℤ →+* R) (Q : Rˣ), (∀ m t π, Commute (B m) (ν t) ∧ Commute (B m) (H π)) ∧
    Q = ∑ π, ∑ b, H π * B (.single (b ∘ π) b 1) ∧ flagDistSq ν (fun t => Q * ν t * ↑Q⁻¹) ≤ δ

variable (R) in
def Hard : Prop := ∃ K > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ (r : ℕ) (ν : ℝ → R) (H : _) (s : Fin r → Fin n → Bool), Steady ν H (K ^ 2 / n) ∧
  √n / K ≤ 𝔼 ξ : Fin r → Fin n → Bool, width ν H fun π => (∑ i, ∑ l, if ξ i l = s (π i) l then 1 else -1) / √r

variable (k) in
structure Variety where
  ι : Type
  [finite : Fintype ι]
  ideal : Ideal (MvPolynomial (ι × ℕ) k)

attribute [instance] Variety.finite

namespace Variety
variable (X Y : Variety k)

abbrev MultigradedPolynomial := MvPolynomial (X.ι × ℕ) k
abbrev Degree := X.ι →₀ ℤ

def ring := X.MultigradedPolynomial ⧸ X.ideal deriving CommRing, Algebra k

def reduce : X.MultigradedPolynomial →ₐ[k] X.ring := Ideal.Quotient.mkₐ k X.ideal

def coord (i : X.ι) (j : ℕ) : X.ring := X.reduce (.X (i, j))

def forms (g : X.Degree) : Submodule k X.MultigradedPolynomial := weightedHomogeneousSubmodule k (fun s => .single s.1 1) g

def IsPoint (P : Ideal X.ring) : Prop := ∀ i, ∃ j, X.coord i j ∉ P

structure Smooth : Prop where
  finite : ∀ᶠ j in atTop, ∀ i, X.coord i j = 0
  homogeneous : X.ideal ≤ .span {f ∈ X.ideal | ∃ g, f ∈ X.forms g}
  smooth (P : Ideal X.ring) [P.IsPrime] : X.IsPoint P → Algebra.IsSmoothAt k P

def IsPureDimensional (d : ℕ) : Prop := ∀ P ∈ minimalPrimes X.ring, X.IsPoint P → ringKrullDim (X.ring ⧸ P) = (d + Fintype.card X.ι : ℕ)

variable {X Y} in
def subst (f : X.ι → Y.ι) : X.MultigradedPolynomial →ₐ[k] Y.MultigradedPolynomial := rename (Prod.map f id)

abbrev of {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) : Variety k :=
  ⟨Unit, I.comap (aeval (R := k) fun s => if h : s.2 < n then .X ⟨s.2, h⟩ else 0)⟩

variable (k) in
abbrev point : Variety k := ⟨Empty, ⊥⟩

abbrev prod : Variety k := ⟨X.ι ⊕ Y.ι, X.ideal.map (rename (Prod.map .inl id)) ⊔ Y.ideal.map (rename (Prod.map .inr id))⟩

end Variety

scoped infixr:70 " ⊠ " => Variety.prod

variable {X Y Z : Variety k}

structure Pres (X : Variety k) (R : Type) [RealField R] [Algebra k R] where
  {α β : Type}
  [gens : Fintype α] [rels : Fintype β]
  degree : α → X.Degree
  rel : β → α → R ⊗[k] X.MultigradedPolynomial

attribute [instance] Pres.gens Pres.rels

namespace Pres
variable (M N P : Pres X R)

def reduce : R ⊗[k] X.MultigradedPolynomial →ₗ[R] R ⊗[k] X.ring := X.reduce.toLinearMap.baseChange R

def matrix : Matrix M.β M.α (R ⊗[k] X.ring) := .of fun j i => reduce (M.rel j i)

abbrev module := (M.α → R ⊗[k] X.ring) ⧸ Submodule.span (R ⊗[k] X.ring) (.range M.matrix.row)

def vectors (g : X.Degree) : Set (M.α → R ⊗[k] X.MultigradedPolynomial) := {v | ∀ i, v i ∈ (X.forms (g - M.degree i)).baseChange R}

def part (g : X.Degree) : Set M.module := (fun v => Submodule.Quotient.mk (reduce ∘ v)) '' M.vectors g

def size : ℝ := sInf {d | ∃ (n : ℕ) (e : Fin n → R) (m : Fin n → M.module), Submodule.span R (.range (e • m)) = M.part 0 ∧ ∑ i, ‖e i‖ = d}

def koszul (i : X.ι) (c : Finset ℕ → M.module) (T : Finset ℕ) : M.module :=
  ∑ j ∈ T, (-1) ^ (T.filter (· < j)).card • ((1 : R) ⊗ₜ[k] X.coord i j) • c (T.erase j)

def Regular (g₀ : X.Degree) : Prop := (∀ j, ∃ g, M.rel j ∈ M.vectors g) ∧
  ∀ g ≥ g₀, ∀ i c, (∀ T, c T ∈ M.part (g + .single i T.card)) → M.koszul i c = 0 → c ∈ Set.range (M.koszul i)

def IsSheaf : Prop := ∃ g, M.Regular g

def IsBundle : Prop := M.IsSheaf ∧ ∀ j : X.ι → ℕ, ∃ (n : ℕ) (y : Matrix M.α M.β (R ⊗[k] X.ring)),
  M.matrix * y * M.matrix = ((1 : R) ⊗ₜ[k] ∏ i, X.coord i (j i) ^ n) • M.matrix

def Exact : Prop := ∃ (u : M.module →ₗ[R ⊗[k] X.ring] N.module) (v : N.module →ₗ[R ⊗[k] X.ring] P.module),
  ∀ᶠ g in atTop, Set.BijOn u (M.part g) {m ∈ N.part g | v m = 0} ∧ v '' N.part g = P.part g

def line (g : X.Degree) {n : ℕ} (f : Fin n → X.MultigradedPolynomial) : Pres X R := ⟨fun _ : Unit => -g, fun j _ => 1 ⊗ₜ f j⟩

def map (φ : R →ₐ[k] L) (f : X.ι → Y.ι) : Pres Y L :=
  ⟨fun i => (M.degree i).mapDomain f, fun j i => Algebra.TensorProduct.map φ (Variety.subst f) (M.rel j i)⟩

def HasCoefficientsSupportedOn (S : Set ℝ) : Prop := ∀ j i, M.rel j i ∈ AddSubmonoid.closure {x ⊗ₜ f | (x) (_ : IsCountablySupportedIn S x) (f)}

def tensor : Pres X R := ⟨fun i : M.α × N.α => M.degree i.1 + N.degree i.2,
  Sum.elim (fun (j : M.β × N.α) i => if j.2 = i.2 then M.rel j.1 i.1 else 0) fun (j : M.α × N.β) i => if j.1 = i.1 then N.rel j.2 i.2 else 0⟩

end Pres

section
variable (X : Variety k) (R : Type) [RealField R] [Algebra k R]

def Chain := Pres X R →₀ ℝ deriving AddCommGroup, Module ℝ

variable {X R} in
def Pres.chain (M : Pres X R) : Chain X R := Finsupp.single M 1

def norm : Seminorm ℝ (Chain X R) := sSup {p | ∀ M : Pres X R, (¬M.IsSheaf → p M.chain = 0) ∧ (M.Regular 0 → M.degree ≤ 0 → p M.chain ≤ M.size) ∧
  ∀ N P : Pres X R, M.IsSheaf → N.IsSheaf → P.IsSheaf → M.Exact N P → p (M.chain - N.chain + P.chain) = 0}

instance : SeminormedAddCommGroup (Chain X R) := (norm X R).toSeminormedAddCommGroup
instance : NormedSpace ℝ (Chain X R) := ⟨fun c x => (map_smul_eq_mul (norm X R) c x).le⟩

abbrev A := UniformSpace.Completion (Chain X R)

end

def Pres.cls (M : Pres X R) : A X R := (M.chain : Chain X R)

def χ : A X R →L[ℝ] ℝ := Classical.epsilon fun T => ∀ M : Pres X R, M.Regular 0 → T M.cls = M.size

def change (φ : R →ₐ[k] L) (f : X.ι → Y.ι) : A X R →L[ℝ] A Y L :=
  Classical.epsilon fun T => ∀ M : Pres X R, M.IsBundle → T M.cls = (M.map φ f).cls

def extend (φ : R →ₐ[k] L) : A X R →L[ℝ] A X L := change φ id

def pull (f : X.ι → Y.ι) : A X R →L[ℝ] A Y R := change (.id k R) f

def mul : A X R →L[ℝ] A X R →L[ℝ] A X R :=
  Classical.epsilon fun T => ∀ (M N : Pres X R) S, M.IsBundle → N.IsSheaf → M.HasCoefficientsSupportedOn S → N.HasCoefficientsSupportedOn Sᶜ → T M.cls N.cls = (M.tensor N).cls

def dot (x y : A X R) : ℝ := χ (mul x y)

def push (f : X.ι → Y.ι) (y : A Y R) : A X R := Classical.epsilon fun x => ∀ z, dot x z = dot y (pull f z)

def comp (x : A (X ⊠ Y) R) (y : A (Y ⊠ Z) R) : A (X ⊠ Z) R :=
  push (Y := X ⊠ Y ⊠ Z) (Sum.map id .inr) (mul (pull (Sum.map id .inl) x) (pull Sum.inr y))

def ω : A X R →L[ℝ] A X R :=
  -∑ᶠ j : ℕ, (j + 1 : ℝ)⁻¹ • (1 - mul (Pres.line (∑ i, .single i 1) ![]).cls) ^ (j + 1)

variable (k R) in
structure Motive where
  X : Variety k
  e : A (X ⊠ X) R

variable (R X) in
abbrev motive : Motive k R := ⟨X, push (Y := X) (Sum.elim id id) (Pres.line 0 ![]).cls⟩

abbrev Motive.tensor (M N : Motive k R) : Motive k R := ⟨M.X ⊠ N.X, mul (pull (Sum.map .inl .inl) M.e) (pull (Sum.map .inr .inr) N.e)⟩

def Motive.IsSum (M : Motive k R) {n : ℕ} (N : Fin n → Motive k R) : Prop :=
  ∃ (f : ∀ i, A ((N i).X ⊠ M.X) R) (g : ∀ i, A (M.X ⊠ (N i).X) R),
    (∀ i, comp (f i) (g i) = (N i).e) ∧ (∀ i j, i ≠ j → comp (f i) (g j) = 0) ∧ ∑ i, comp (g i) (f i) = M.e

abbrev curve (W : WeierstrassCurve k) : Variety k := .of (.span {W.toProjective.polynomial})

variable (R) in
abbrev 𝔥 (W : WeierstrassCurve k) : Motive k R :=
  let o : A (curve W) R := (Pres.line 0 ![.X ((), 0), .X ((), 2)]).cls
  ⟨curve W, (motive R (curve W)).e - pull Sum.inl o - pull Sum.inr o⟩

def MotivesAreFinite : Prop := ∀ (k R : Type) [Field k] [Infinite k] [RealField R] [Algebra k R] (W : WeierstrassCurve k) [W.IsElliptic],
  Hard R → Closed k R →
    (∀ X : Variety k, X.Smooth → ∃ (n : ℕ) (N : Fin n → _), (∀ i, N i = motive R (.point k) ∨ N i = 𝔥 R W) ∧ (motive R X).IsSum N) ∧
    (∃ j : ℍ →ₗ[ℝ] A (curve W ⊠ curve W) R, Injective j ∧ j 1 = (𝔥 R W).e ∧ (∀ p q, j (p * q) = comp (j q) (j p)) ∧
      ∀ x, comp (j 1) (comp x (j 1)) ∈ Set.range j) ∧
    ((𝔥 R W).tensor (𝔥 R W)).IsSum fun _ : Fin 4 => motive R (.point k)

def Rigidity : Prop := ∀ (k R : Type) [Field k] [Infinite k] [RealField R] [Algebra k R] (X : Variety k), Hard R → Closed k R → X.Smooth →
  FiniteDimensional ℝ (A X R) ∧ ∀ (L : Type) [RealField L] [Algebra k L] (φ : R →ₐ[k] L), IsExtension φ → Bijective (extend (X := X) φ)

def Descent : Prop := ∀ (k R L : Type) [Field k] [Infinite k] [RealField R] [Algebra k R] [RealField L] [Algebra k L] (φ : R →ₐ[k] L)
  (Γ : Galois φ) (X : Variety k), Hard R → X.Smooth → Injective (extend (X := X) φ) ∧
    ∀ x : A X L, Continuous (fun g => extend (Γ.act g) x) ∧ (x ∈ Set.range (extend φ) ↔ ∀ g, extend (Γ.act g) x = x)

def HodgeRiemann : Prop := ∀ (k R : Type) [Field k] [Infinite k] [RealField R] [Algebra k R] (X : Variety k) (d n : ℕ) (x : A X R),
  Hard R → X.Smooth → X.IsPureDimensional d → (ω ^ (n + 1)) x = 0 →
    (Odd (d - n : ℤ) → dot x ((ω ^ n) x) = 0) ∧ ∀ m : ℤ, d - n = 2 * m → 0 ≤ (-1) ^ m * dot x ((ω ^ n) x)

def Rules : Prop := ∀ (k R : Type) [Field k] [Infinite k] [RealField R] [Algebra k R] (X : Variety k), Hard R → X.Smooth →
  (∀ S : Set ℝ, S.Infinite → Dense {x : A X R | ∃ M N : Pres X R, M.IsBundle ∧ N.IsBundle ∧ M.HasCoefficientsSupportedOn S ∧ N.HasCoefficientsSupportedOn S ∧ x = M.cls - N.cls}) ∧
  (∀ M : Pres X R, M.Regular 0 → χ M.cls = M.size) ∧
  (∀ (M N : Pres X R) S, M.IsBundle → N.IsSheaf → M.HasCoefficientsSupportedOn S → N.HasCoefficientsSupportedOn Sᶜ → (M.tensor N).IsSheaf ∧ mul M.cls N.cls = (M.tensor N).cls) ∧
  (∀ g, IsNilpotent (1 - mul (Pres.line g ![] : Pres X R).cls)) ∧
  (∀ (Y : Variety k) (f : X.ι → Y.ι), Y.Smooth → X.ideal.map (Variety.subst f) ≤ Y.ideal →
    (∀ (y : A Y R) z, dot (push f y) z = dot y (pull f z)) ∧
    ∀ (L : Type) [RealField L] [Algebra k L] (φ : R →ₐ[k] L) (M : Pres X R), IsExtension φ → M.IsBundle →
      (M.map φ f).IsBundle ∧ change φ f M.cls = (M.map φ f).cls) ∧
  ∀ x : A X R, (∀ y, dot x y = 0) → x = 0

def FieldsExist : Prop := ∀ (k : Type) [Field k], (∃ (R : Type) (_ : RealField R) (_ : Algebra k R), Hard R) ∧
  ∀ (R : Type) [RealField R] [Algebra k R], Hard R →
    ∃ (L : Type) (_ : RealField L) (_ : Algebra k L) (φ : R →ₐ[k] L), Nonempty (Galois φ) ∧ Closed k L ∧ Hard L

def Examples : Prop := ∀ (k R : Type) [Field k] [Infinite k] [RealField R] [Algebra k R], Hard R →
  (∀ X Y : Variety k, X.Smooth → Y.Smooth → (X ⊠ Y).Smooth) ∧
  (∀ n, let P : Variety k := .of (n := n + 1) ⊥; P.Smooth ∧ P.IsPureDimensional n ∧ Module.finrank ℝ (A P R) = n + 1 ∧
    ∃ x : A P R, (ω ^ (n + 1)) x = 0 ∧ dot x ((ω ^ n) x) = 1) ∧
  ∀ (W : WeierstrassCurve k) [W.IsElliptic], (curve W).Smooth ∧ (Closed k R → Module.finrank ℝ (A (curve W ⊠ curve W) R) = 8)

end GaussianCohomology.Statement

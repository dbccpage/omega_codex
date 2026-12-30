import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.ProjectiveCoefficients
import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.SchwartzFunctions
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.CellData
import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.Defs
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct
open scoped Classical
namespace ArtinGalois.KernelFactor
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.TSpace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.CyclicTateCohomology (Sp hG)
open ArtinSoluble.Z.K (CMTypeData)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : HermitianSpaceCohomology.Base K p} {N : ℕ}

variable (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) in
def EqualDetSubgroup : Subgroup (GL (Fin (N + 1)) K × LocalGeneralLinearProduct₂ B (N + 1)) := Subgroup.closure
  {g | g.1 ∈ MiddleSpaceCells.GG (B := B) (N := N) Cg ∧ g.2 ∈ BU 𝒰 Cg kk ∧ ∀ w, (g.2 w).1.det = algebraMap K _ g.1.1.det}

structure Cov (C : Type) [Group C] {Cl : Type} [MulAction C Cl] (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N))
    (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) where
  Ct : Type
  [act : MulAction (EqualDetSubgroup 𝒰 Cg kk) Ct]
  π : EqualDetSubgroup 𝒰 Cg kk →* C
  π_det : ∀ g, (ofC (π g) : K) = g.1.1.1.det
  π_surj : Function.Surjective π
  proj : Ct → Cl
  rep : Cl → Ct
  proj_rep : ∀ σ, proj (rep σ) = σ
  proj_smul : ∀ (g : EqualDetSubgroup 𝒰 Cg kk) x, proj (g • x) = π g • proj x
  fibre : ∀ x y, proj x = proj y → ∃! h : EqualDetSubgroup 𝒰 Cg kk, π h = 1 ∧ h • x = y
  face : Ct → Ct → Prop
  face_refl : ∀ x, face x x
  face_trans : ∀ x y z, face x y → face y z → face x z
  face_smul : ∀ (g : EqualDetSubgroup 𝒰 Cg kk) x y, face x y → face (g • x) (g • y)
  face_proj : ∀ x y, face x y → Xc.face (proj x) (proj y)
  face_lift : ∀ τ y, Xc.face τ (proj y) → ∃! x, proj x = τ ∧ face x y
  aug : ∀ σ, Xc.dim σ = 1 → ∑ᶠ τ, Xc.inc σ τ = 0
  dat : Ct → Cell B N
  dat_valid : ∀ x, (dat x).Valid Q₀ good₂
  dat_smul : ∀ (g : EqualDetSubgroup 𝒰 Cg kk) x, (dat (g • x)).lo = (cellDataAction g.1.1 (dat x)).lo ∧ (dat (g • x)).hi = (cellDataAction g.1.1 (dat x)).hi ∧
    (dat (g • x)).E = (dat x).E ∧ ∀ w, (dat (g • x)).b w =
      Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K)) g.1.1 * (dat x).b w * (g.1.2 w)⁻¹
  dat_face : ∀ x y, face x y → (dat y).lo ≤ (dat x).lo ∧ (dat x).hi ≤ (dat y).hi ∧ (dat x).b = (dat y).b
  maj : Ct → Set (RealMajorant B (N + 1))
  majorant_nonempty : ∀ x, (maj x).Nonempty ∧ maj x ⊆ cone
  majorant_smul : ∀ (g : EqualDetSubgroup 𝒰 Cg kk) x, maj (g • x) = majorantAction₂ g.1.1 '' maj x
  majorant_face : ∀ x y, face x y → maj x ⊆ maj y
  thick : {σ | ∀ v ∈ (dat (rep σ)).lo, (∀ m ∈ maj (rep σ), len2 1 m v < 1) → v = 0}.Finite
attribute [instance] Cov.act

section Y
variable (B N) in
def SubdivisionVertex (A : Matrix (Fin N) (Fin N) K) : Type := Fr B N × Finset (RealMajorant B N)
variable (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (A : Matrix (Fin N) (Fin N) K)
variable {𝒰 A} in
def subdivisionVertexAction (g : U B.X A × 𝒰) (v : SubdivisionVertex B N A) : SubdivisionVertex B N A := (actF g.1.1 g.2.1 v.1, v.2.image (majorantAction₂ g.1.1))
def Laws : Prop := (∀ v, subdivisionVertexAction (1 : U B.X A × 𝒰) v = v) ∧ ∀ (g h : U B.X A × 𝒰) v, subdivisionVertexAction (g * h) v = subdivisionVertexAction g (subdivisionVertexAction h v)
instance : MulAction (U B.X A × 𝒰) (SubdivisionVertex B N A) where
  smul g v := if Laws 𝒰 A then subdivisionVertexAction g v else v
  one_smul v := by
    show (if _ then _ else _) = _; split_ifs with h; exacts [h.1 v, rfl]
  mul_smul g h v := by
    show (if _ then _ else _) = (if _ then subdivisionVertexAction g (if _ then _ else _) else (if _ then _ else _)); split_ifs with k; exacts [k.2 g h v, rfl]
def SmallY (s : List (SubdivisionVertex B N A)) : Prop := ∃ a, Valid A a ∧ (∀ v ∈ s, v.1 = a ∧ v.2.Nonempty ∧ ∀ x ∈ v.2, x ∈ cone) ∧
  s.Pairwise fun v v' => v.2 ⊆ v'.2
variable {A} in
def VertexShortVectorSpan (v : SubdivisionVertex B N A) : Submodule K (Fin N → K) := Submodule.span K {y | y ∈ v.1.1 ∧ ∀ x ∈ v.2, len2 A x y < 1}
def straightSimplexSubdivision (a : Fr B N) {d : ℕ} (t : Fin (d + 1) → RealMajorant B N) : VertexList (SubdivisionVertex B N A) →₀ ℤ :=
  ∑ π : Equiv.Perm (Fin (d + 1)), Finsupp.single (List.ofFn fun i => ((a, (Finset.Iic i).image fun j => t (π j)) : SubdivisionVertex B N A))
    (Equiv.Perm.sign π : ℤ)
end Y

section Rect
variable {a b : ℕ}
def matrixOfUncurried (l : Fin b × Fin a → K) : Matrix (Fin b) (Fin a) K := Matrix.of fun i j => l (i, j)
def uncurryMatrix (y : Matrix (Fin b) (Fin a) K) : Fin b × Fin a → K := fun i => y i.1 i.2
variable [Fact p.Prime] {k : Type} [Field k] [NumberField k] [Algebra k K] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {W : ArtinGalois.T.Herm n X} (V : Sp W B.X (Fin b × Fin a))
def IsHomR (A : Matrix (Fin a) (Fin a) K) (A' : Matrix (Fin b) (Fin b) K) : Prop :=
  ∀ x y, hG B.X V.G x y = (matrixOfUncurried x * ((A.map B.X.c)⁻¹ * ((matrixOfUncurried y).map B.X.c)ᵀ * A'.map B.X.c)).trace
def homFromOrthogonalQuotient (A : Matrix (Fin a) (Fin a) K) (X₀ : Submodule K (Fin a → K)) : Submodule k (n → k) :=
  Submodule.span k (V.e '' {l | ∀ y, (∀ x ∈ X₀, h B.X A y x = 0) → matrixOfUncurried l *ᵥ y = 0})
end Rect

variable {C : Type} [Group C] {Cl : Type} [MulAction C Cl] {Xc : EquivariantCellComplex C Cl} {ofC : C → Kˣ} {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)}
  {Cg : Subgroup Kˣ} {kk : B.S → ℕ} {Q₀ : Finset (PlaceOfField K)} {good₂ : PlaceOfField K → ℕ} (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂)

namespace Cov
def X (x : Z.Ct) : Submodule K (Fin (N + 1) → K) := Submodule.span K {v | v ∈ (Z.dat x).lo ∧ ∀ m ∈ Z.maj x, len2 1 m v < 1}
def bd (y : Z.Ct) : Z.Ct →₀ ℤ := ∑ τ ∈ (Xc.fin_faces (Z.proj y)).toFinset,
  Finsupp.single (haveI : Nonempty Z.Ct := ⟨y⟩; Classical.epsilon fun x => Z.proj x = τ ∧ Z.face x y) (Xc.inc (Z.proj y) τ)
def sd : ℕ → Z.Ct → VertexList Z.Ct →₀ ℤ
  | 0, y => Finsupp.single [y] 1
  | e + 1, y => (-1 : ℤ) ^ (e + 1) • (Z.bd y).sum fun x c => c • (sd e x).mapDomain (· ++ [y])
structure IsSysOf {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (F : Sys Xc R M) (ρ : EqualDetSubgroup 𝒰 Cg kk → M →ₗ[R] M) :
    Prop where
  top : ∀ σ, F.stalk σ = ⊤
  res : ∀ τ σ (g : EqualDetSubgroup 𝒰 Cg kk), Z.π g = 1 → Z.face (g • Z.rep τ) (Z.rep σ) → F.res σ τ = ρ g
  tr : ∀ σ (g : EqualDetSubgroup 𝒰 Cg kk), g • Z.rep σ = Z.rep (Z.π g • σ) → F.tr (Z.π g) σ = ρ g
def S (A : Matrix (Fin N) (Fin N) K) : Type := VertexList (SubdivisionVertex B N A) × VertexList C × VertexList Z.Ct
abbrev G (_Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) (A : Matrix (Fin N) (Fin N) K) : Type := (U B.X A × 𝒰) × EqualDetSubgroup 𝒰 Cg kk
instance (A : Matrix (Fin N) (Fin N) K) : MulAction (Z.G A) (Z.S A) where
  smul g s := (g.1 • s.1, Z.π g.2 • s.2.1, g.2 • s.2.2)
  one_smul s := by
    show ((1 : U B.X A × 𝒰) • s.1, Z.π 1 • s.2.1, (1 : EqualDetSubgroup 𝒰 Cg kk) • s.2.2) = s
    rw [map_one, one_smul, one_smul, one_smul]; rfl
  mul_smul g h s := by
    show ((g.1 * h.1) • s.1, Z.π (g.2 * h.2) • s.2.1, (g.2 * h.2) • s.2.2) = _
    rw [map_mul, mul_smul, mul_smul, mul_smul]; rfl
def base (A : Matrix (Fin N) (Fin N) K) : SmoothComplexQuotients.Base (Z.S A) :=
  (listBase (SmallY A)).prod ((listBase fun _ : List C => True).prod (listBase fun s : List Z.Ct => s.Pairwise Z.face))
end Cov

variable [Fact p.Prime] {k₁ k₂ : Type} [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K]
  {X₁ : CMTypeData k₁ p} {X₂ : CMTypeData k₂ p} {n₁ n₂ : Type} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {W₁ : ArtinGalois.T.Herm n₁ X₁} {W₂ : ArtinGalois.T.Herm n₂ X₂} (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1)))
  (A' : Matrix (Fin N) (Fin N) K) (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ)

def u₁ : Z.G 1 →* W₁.U := Classical.epsilon fun u => ∀ g, V₁.Rep (fun y => uncurryMatrix (g.2.1.1.1 * matrixOfUncurried y * g.1.1.1⁻¹.1)) (u g)
def u₂ : Z.G A' →* W₂.U := Classical.epsilon fun u => ∀ g, V₂.Rep (fun y => uncurryMatrix (g.1.1.1.1 * matrixOfUncurried y * g.2.1.1⁻¹.1)) (u g)

def setup₁ : Setup W₁ (Z.S 1) (Z.G 1) R where
  𝔹 := Z.base 1
  u := u₁ Z V₁
  ρ := 1
  l := l
  𝕏 s := (List.head? s.1).elim ⊥ fun v => homFromOrthogonalQuotient V₁ 1 (VertexShortVectorSpan v)
  Off := {s | ∀ v ∈ (s.1 : List _), VertexShortVectorSpan v ≠ ⊥}
def setup₂ : Setup W₂ (Z.S A') (Z.G A') R where
  𝔹 := Z.base A'
  u := u₂ Z V₂ A'
  ρ := 1
  l := l
  𝕏 s := (List.head? s.2.2).elim ⊥ fun x => homFromOrthogonalQuotient V₂ 1 (Z.X x)
  Off := {s | ∀ x ∈ (s.2.2 : List _), Z.X x ≠ ⊥}

structure KerData where
  B₁ : Type
  [a₁ : AddCommGroup B₁]
  [m₁ : Module (O X₁) B₁]
  proj₁ : Module.Projective (O X₁) B₁
  r₁ : Representation (O X₁) (𝒰 × EqualDetSubgroup 𝒰 Cg kk) B₁
  φ₁ : Fr B N → Z.Ct → B₁ →ₗ[O X₁] W₁.ω ⊗[O X₁] R
  equiv₁ : ∀ (g : Z.G 1) a x, Valid 1 a →
    φ₁ (actF g.1.1.1 g.1.2.1 a) (g.2 • x) ∘ₗ r₁ (g.1.2, g.2) = (W₁.geometricActionOnOmega (u₁ Z V₁ g)).rTensor R ∘ₗ φ₁ a x
  face₁ : ∀ a x y, Z.face x y → φ₁ a x = φ₁ a y
  vanishesIsotropicFst : ∀ a x (X₀ : Submodule K (Fin N → K)), Valid 1 a → X₀ ≠ ⊥ → (∀ y ∈ X₀, ∀ z ∈ X₀, h B.X 1 y z = 0) →
    (toXω W₁ l (homFromOrthogonalQuotient V₁ 1 X₀)).rTensor R ∘ₗ φ₁ a x = 0
  B₂ : Type
  [a₂ : AddCommGroup B₂]
  [m₂ : Module (O X₂) B₂]
  proj₂ : Module.Projective (O X₂) B₂
  r₂ : Representation (O X₂) (𝒰 × EqualDetSubgroup 𝒰 Cg kk) B₂
  φ₂ : Fr B N → Z.Ct → B₂ →ₗ[O X₂] W₂.ω ⊗[O X₂] R
  equiv₂ : ∀ (g : Z.G A') a x, Valid A' a →
    φ₂ (actF g.1.1.1 g.1.2.1 a) (g.2 • x) ∘ₗ r₂ (g.1.2, g.2) = (W₂.geometricActionOnOmega (u₂ Z V₂ A' g)).rTensor R ∘ₗ φ₂ a x
  face₂ : ∀ a x y, Z.face x y → φ₂ a x = φ₂ a y
  vanishesIsotropicSnd : ∀ a x (X₀ : Submodule K (Fin (N + 1) → K)), Valid A' a → X₀ ≠ ⊥ → (∀ y ∈ X₀, ∀ z ∈ X₀, h B.X 1 y z = 0) →
    (toXω W₂ l (homFromOrthogonalQuotient V₂ 1 X₀)).rTensor R ∘ₗ φ₂ a x = 0
attribute [instance] KerData.a₁ KerData.m₁ KerData.a₂ KerData.m₂

variable {R} {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)

structure Test where
  i : ℕ
  le : i ≤ dimY B N
  F : CocycleSubmodule₂ 1 ρ i
  c : (Fr B N × (Fin (i + 1) → RealMajorant B N)) →₀ Module.Dual R M
  valid : ∀ τ ∈ c.support, Valid A' τ.1 ∧ ∀ j, τ.2 j ∈ cone
  cycle : ∀ G ∈ BB A' ρ i, (c.sum fun τ f => f (G τ.1 τ.2)) = 0

namespace KerData
variable {Z V₁ V₂ A' l} (D : KerData Z V₁ V₂ A' R l)

def R₁ : Representation (O X₁) (Z.G 1) D.B₁ :=
  D.r₁.comp (((MonoidHom.snd _ _).comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))
def R₂ : Representation (O X₂) (Z.G A') D.B₂ :=
  D.r₂.comp (((MonoidHom.snd _ _).comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))
def sec₁ : (setup₁ Z V₁ R l).LCω D.B₁ := fun s => (toXω W₁ l _).rTensor R ∘ₗ
  ((List.head? s.1).elim 0 fun v => (List.head? s.2.2).elim 0 fun x => D.φ₁ v.1 x)
def sec₂ : (setup₂ Z V₂ A' R l).LCω D.B₂ := fun s => (toXω W₂ l _).rTensor R ∘ₗ
  ((List.head? s.1).elim 0 fun v => (List.head? s.2.2).elim 0 fun x => D.φ₂ v.1 x)

variable (M) in
abbrev Big : Type := ((R ⊗[O X₁] D.B₁) ⊗[R] (R ⊗[O X₂] D.B₂)) ⊗[R] Module.End R M
def Inv : Submodule R (D.Big M) := ⨅ u : 𝒰 × 𝒰, LinearMap.eqLocus (TensorProduct.map
  (TensorProduct.map ((D.r₁ (u.1, 1)).baseChange R) ((D.r₂ (u.2, 1)).baseChange R))
  (LinearMap.mulLeft R (ρ u.2) ∘ₗ LinearMap.mulRight R (ρ u.1⁻¹))) LinearMap.id
def actBig (g : EqualDetSubgroup 𝒰 Cg kk) : D.Big M →ₗ[R] D.Big M :=
  (TensorProduct.map ((D.r₁ (1, g)).baseChange R) ((D.r₂ (1, g)).baseChange R)).rTensor _
def actInv (g : EqualDetSubgroup 𝒰 Cg kk) : D.Inv ρ →ₗ[R] D.Inv ρ :=
  if hg : ∀ x ∈ D.Inv ρ, D.actBig g x ∈ D.Inv ρ then (D.actBig g).restrict hg else 0
def actDual (g : EqualDetSubgroup 𝒰 Cg kk) : Module.Dual R (D.Inv ρ) →ₗ[R] Module.Dual R (D.Inv ρ) := (D.actInv ρ g⁻¹).dualMap

variable {ρ} (ch : Chain B N) (t : Test A' ρ) (β₁ : Z.S 1 → D.B₁ →ₗ[O X₁] R) (β₂ : Z.S A' → D.B₂ →ₗ[O X₂] R)
def slant₁ (c : VertexList C × VertexList Z.Ct) : R ⊗[O X₁] D.B₁ →ₗ[R] M :=
  ch.sum fun σ e => e • (straightSimplexSubdivision 1 σ.1 fun j : Fin (dimY B N - t.i + 1) =>
      σ.2 ⟨t.i + j.val, by have := j.isLt; have := t.le; omega⟩).sum fun y e' =>
    e' • ((β₁ (y, c)).liftBaseChange R).smulRight (t.F.1 σ.1 fun j => σ.2 ⟨j.val, by have := j.isLt; have := t.le; omega⟩)
def slant₂ (c : VertexList C × VertexList Z.Ct) : R ⊗[O X₂] D.B₂ →ₗ[R] Module.Dual R M :=
  t.c.sum fun τ f => (straightSimplexSubdivision A' τ.1 τ.2).sum fun y e' => e' • ((β₂ (y, c)).liftBaseChange R).smulRight f
def evE : (M ⊗[R] Module.Dual R M) ⊗[R] Module.End R M →ₗ[R] R :=
  TensorProduct.lift (TensorProduct.lift (LinearMap.mk₂ R (fun m f => f ∘ₗ LinearMap.applyₗ m)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)))
def kerAt (a : ℕ) (cl : List C) (e : ℕ) (x : Z.Ct) : Module.Dual R (D.Inv ρ) :=
  (Z.sd e x).sum fun s c => c • ∑ a₁ ∈ Finset.range (a + 1), ∑ e₁ ∈ Finset.range (e + 1),
    if dimY B N - t.i + a₁ + e₁ = W₁.index then (-1 : ℤ) ^ ((a - a₁) * e₁) • (evE ∘ₗ (TensorProduct.map
      (D.slant₁ ch t β₁ (cl.take (a₁ + 1), List.take (e₁ + 1) s)) (D.slant₂ t β₂ (cl.drop a₁, List.drop e₁ s))).rTensor _ ∘ₗ
      (D.Inv ρ).subtype) else 0
def ker (F₂ : Sys Xc R (Module.Dual R (D.Inv ρ))) : EquivariantCochain F₂ := fun a g σ =>
  if a + Xc.dim σ + dimY B N = W₁.index + W₂.index then
    D.kerAt ch t β₁ β₂ a (List.ofFn (Fin.partialProd g)) (Xc.dim σ) (Z.rep σ) else 0

def IsTheta : Prop := (setup₁ Z V₁ R l).LTheta D.R₁ 0 D.sec₁ β₁ ∧ (setup₂ Z V₂ A' R l).LTheta D.R₂ 0 D.sec₂ β₂

def RealKer (F₂ : Sys Xc R (Module.Dual R (D.Inv ρ))) {T : Type} (test : T → Test A' ρ) (Ker : T → EquivariantCochain F₂) : Prop :=
  Z.IsSysOf F₂ (D.actDual ρ) ∧ ∃ β₁ β₂, D.IsTheta β₁ β₂ ∧ ∀ τ, Ker τ = D.ker ch (test τ) β₁ β₂ F₂
end KerData

structure KernelStandingHypotheses : Prop where
  odd : p ≠ 2
  level : IsLevel B N 𝒰
  pos : Positive B.X (1 : Matrix (Fin N) (Fin N) K)
  pos' : Positive B.X A'
  hom₁ : IsHomR V₁ 1 1
  hom₂ : IsHomR V₂ 1 A'
  prime : ¬ p ∣ l

end ArtinGalois.KernelFactor

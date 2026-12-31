import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Hypotheses
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} (W : Type) {Γ : Type} [CommRing W] [Algebra ℤ_[p] W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

section Stage
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Cx.Side p K) (S : Set (Cx.Pl K))
  (δ : Fin N → (Cx.Af K)ˣ →* Rˣ) (A : Set (Cx.Pos K))

theorem isDG_ordinaryChains : Ch.IsDifferentialGraded R (X.ord S δ A R).Ch := X.valid_sys.isDifferentialGraded₂

abbrev ordinaryComplex : CyclicPatchedModules.Cx R := (isDG_ordinaryChains X S δ A).cx

def ordinaryZetaOperator (T : Set (Cx.Pl K)) (c : Cx.Ker N N K R) (la : (Cx.Af K)ˣ → R) : ordinaryComplex X S δ A ⟶ ordinaryComplex X S δ A :=
  (isDG_ordinaryChains X S δ A).toHom _ (X.zeta T c la _)

def ordinaryHeckeOperator (v : Cx.Pl K) (k : ℕ) : ordinaryComplex X S δ A ⟶ ordinaryComplex X S δ A := (isDG_ordinaryChains X S δ A).toHom _ (Cx.hecke v k _)

end Stage

variable (F) in
abbrev StageIdeles (i : StageIndex₂) : Type := (Cx.Af (F.StageField i.2))ˣ

variable (S) in
def toH (i : StageIndex₂) : StageIdeles F i →* Qt S.H i.1 := S.stageCharacter (QuotientGroup.mk' _) i.2

variable (S) in
def toCl (i : StageIndex₂) : StageIdeles F i →* Qt S.LevelClassGroup i.1 := S.chrCl (QuotientGroup.mk' _) i.2

variable (S) in
def ideleLimit (x : ∀ i, StageIdeles F i) : S.H := limUnder NatHyperfilter fun j => S.localArtinSymbol fun m => x (j, m)

variable (S) in
def limCl (x : ∀ i, StageIdeles F i) : S.LevelClassGroup := limUnder NatHyperfilter fun j => S.recCl fun m => x (j, m)

def chr (δ : S.Tor N →ₜ* Γ) (i : StageIndex₂) (k : Fin N) : StageIdeles F i →* (StageRing W Γ i.1)ˣ :=
  (StageRing.of W).comp ((Qt.map i.1 (δ.comp (S.emb k))).comp (toH S i))

def chrCl (χ : S.LevelClassGroup →ₜ* Γ) (i : StageIndex₂) : StageIdeles F i →* (StageRing W Γ i.1)ˣ := (StageRing.of W).comp ((Qt.map i.1 χ).comp (toCl S i))

def supp (𝒮 : Set (S.Fam N)) (m : ℕ) : Set (Cx.Pos (F.StageField m)) :=
  {I | ∃ J ∈ 𝒮, ∃ I₀ : Cx.Pos (F.StageField m), (∀ v : S.primes, I₀ (v.1.st m) = (J v).map Fin.valEmbedding) ∧ (F.side m).Spec (S.st m) I₀ I}

abbrev stY (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (i : StageIndex₂) : CyclicPatchedModules.Cx (StageRing W Γ i.1) :=
  ordinaryComplex (F.side i.2) (S.st i.2) (chr W δ i) (supp 𝒮 i.2)

abbrev stT (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (v : F.Prime) (k : ℕ) (i : StageIndex₂) : stY W δ 𝒮 i ⟶ stY W δ 𝒮 i :=
  ordinaryHeckeOperator _ _ _ _ (v.st i.2) k

variable (E) in
def KroneckerClassFamily : Type 1 := ∀ (F : Fld E) (m : ℕ), (F.side m).KroneckerData W

variable {W} (κ : KroneckerClassFamily E W)

structure KroneckerClassFamily.Std where
  e : Z.K.Witt p ≃+* W
  E₀ : Type
  [field : Field E₀]
  [numberField : NumberField E₀]
  ι : E₀ →+* Qb
  X : Z.K.CMTypeData E₀ p
  χ : E₀ˣ →* Z.K.Witt p
  μ : Set (Cx.Af E₀) → Z.K.Witt p
  κ₀ : Kron p 1 X.conn χ
  range : ∀ g, g ∈ E.E ↔ ∀ a, toAbsoluteGalois p g (ι a) = ι a
  quad : Kron.IsQuad X χ
  katz : Kron.IsKatz X μ
  symbol : ∀ (J : Type) [Fintype J] [DecidableEq J], Kron.HasSymbol X.conn μ fun s => κ₀.c J (s.map (·, 0))
  [alg : ∀ (F : Fld E) m, Algebra E₀ (F.StageField m)]
  toQb : ∀ (F : Fld E) m a, F.toAlgebraicClosure m (algebraMap E₀ _ a) = ι a
  side : ∀ (F : Fld E) m, (F.side m).P = Kron.above _ X.conn
  basis : ∀ (F : Fld E) m, Module.Basis (Fin (Cx.deg (F.StageField m))) E₀ (F.StageField m)
  κ' : ∀ (F : Fld E) m, Kron p (Cx.deg (F.StageField m)) (F.side m).P (χ.comp (Units.map (Algebra.norm E₀ (S := F.StageField m))))
  res : ∀ F m, Kron.IsRes (basis F m) κ₀ (κ' F m)
  eq : ∀ F m (J : Type) [Fintype J] [DecidableEq J] s U, (κ F m).c J s U = e ((κ' F m).c J s U)

attribute [instance] KroneckerClassFamily.Std.field KroneckerClassFamily.Std.numberField KroneckerClassFamily.Std.alg

variable {κ} in
theorem KroneckerClassFamily.Std.isStd (s : κ.Std) (F : Fld E) (m : ℕ) : Kron.IsStd s.X (s.κ' F m) :=
  ⟨s.χ, s.μ, _, s.κ₀, s.quad, s.katz, s.side F m, rfl, s.res F m, s.symbol⟩

variable (F) in
def KroneckerClassFamily.ker (R : Type) [CommRing R] [Algebra W R] (N m : ℕ) : Cx.Ker N N (F.StageField m) R :=
  fun s U => algebraMap W R (Zeta.kernel (κ F m) N N s U)

variable (F Γ) in
def KroneckerClassFamily.kr (i : StageIndex₂) : (F.side i.2).KroneckerData (StageRing W Γ i.1) := (Zeta.exists_kernel_eq_map (κ F i.2) (IsScalarTower.toAlgHom ℤ_[p] W (StageRing W Γ i.1))).choose

theorem KroneckerClassFamily.zetaKernel_eq_ker (i : StageIndex₂) : Zeta.kernel (κ.kr F Γ i) N N = κ.ker F _ N i.2 :=
  funext₂ ((Zeta.exists_kernel_eq_map (κ F i.2) (IsScalarTower.toAlgHom ℤ_[p] W (StageRing W Γ i.1))).choose_spec N N)

abbrev stZ (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (T : F.Lev) (la : ∀ i, StageIdeles F i → StageRing W Γ i.1) (i : StageIndex₂) : stY W δ 𝒮 i ⟶ stY W δ 𝒮 i :=
  ordinaryZetaOperator _ _ _ _ (T.st i.2) (κ.ker F _ N i.2) (la i)

variable [IsCoef p W]

structure Approx {T : F.Lev} (l : T.LevelClassGroup → Iwasawa (OO W) Γ) (la : ∀ i, StageIdeles F i → StageRing W Γ i.1) : Prop where
  cls : ∀ i : StageIndex₂, Cx.IsClassFn (T.st i.2) (la i)
  lim : ∀ x : ∀ i, StageIdeles F i, lim W Γ (fun i => la i (x i)) = l (limCl T x)

def approx {T : F.Lev} (l : T.LevelClassGroup → Iwasawa (OO W) Γ) : ∀ i, StageIdeles F i → StageRing W Γ i.1 := if h : ∃ la, Approx l la then h.choose else 0

def real : CyclicPatchedModules.Patched E (OO W) where
  ch {_ _ _ Γ} _ _ _ δ :=
    { Y 𝒮 := pat (lim W Γ) (stY W δ 𝒮)
      Z 𝒮 T l := patchedMap _ (stZ κ δ 𝒮 T (approx l))
      hecke 𝒮 v k := patchedMap _ (stT W δ 𝒮 v k) }
  katz S := lim W S.LevelClassGroup fun i => Zeta.zetaOne (κ.kr _ S.LevelClassGroup i) (S.st i.2) fun x => StageRing.of W (toCl S i x)

end ArtinAllFields.Pat

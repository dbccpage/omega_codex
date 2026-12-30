import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldEmbedding
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Matrix Ch ArtinAllFields.Cx
variable {p N : ℕ} {K R W M G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M] [Group G]
  [MulSemiringAction G K] (X : Side p K) (S : Set (Pl K))

variable (G) in
structure IsGalLev : Prop extends IsLev p S where
  tame : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ ∃ v ∈ S, v ∈ ArtinAllFields.Cx.wild l K
  odd : Odd (Nat.card G)
  side : ∀ σ : G, below (gal K σ) ⁻¹' X.P = X.P
  stable : ∀ σ : G, below (gal K σ) ⁻¹' S = S

variable (G) in
@[simps] def srcSys (𝒮 : Submodule R (GA K N → W)) : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N × G) (GA K N → W) :=
  ⟨fun γ v => (γ • v.1, v.2), fun γ f a => f ((X.emb γ)⁻¹ * a), fun _ => 𝒮, fun _ => ⊥⟩

def galoisActVertex (σ : G) (v : SubspaceFlagVertex K N × G) : SubspaceFlagVertex K N × G := (vertexEmbeddingMap (gal K σ) v.1, σ * v.2)

def galFn {W W' : Type} (σ : G) (m : W → W') (f : GA K N → W) (a : GA K N) : W' := m (f (adelicGeneralLinearMap (gal K σ⁻¹) a))

def ind (τ : Representation R (Fin N → (Af K)ˣ) W) : Submodule R (GA K N → W) where
  carrier := {f | ∀ b t, X.IsTri b t → ∀ a, τ (part S ∘ t) (f (a * part S b)) = f a}
  zero_mem' := by simp
  add_mem' f g b t h a := by simp [f b t h, g b t h]
  smul_mem' r _ f b t h a := by simp [f b t h]

variable (G) in
def latActG : GeneralLinearOver K N →* Equiv.Perm (Set (GA K N) × G) := .mk' (fun γ => (X.latAct γ).prodCongr (.refl G)) fun _ _ => by rw [map_mul]; rfl

structure IsEqFund (f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ) : Prop where
  fund : (tits K N).IsFund (dimX K N - 1) (latActG G X) (Prod.fst ⁻¹' X.good) f
  gal : ∀ (σ : G) a t, f (a.map fun x => (adelicGeneralLinearMap (gal K σ) '' x.1, σ * x.2)) (t.map (vertexEmbeddingMap (gal K σ))) = f a t

variable (N K G R) in
abbrev EqKer : Type := List ((GeneralLinearOver K N × GeneralLinearOver K N) × G) → Set (Mat K N N) → R

variable (N G R) in
def eqSite : Kron.Site ((GeneralLinearOver K N × GeneralLinearOver K N) × G) (Mat K N N) R where
  allowed _ := True
  dom := {y | ∀ v ∈ S, ev v y.det ≠ 0}
  supp _ := .univ
  sym := (Set.range fun γ : GeneralLinearOver K N × GeneralLinearOver K N => (Prod.map (γ * ·) id, X.mvMat γ, 1)) ∪
    Set.range fun σ : G => (Prod.map (Prod.map (generalLinearEmbeddingMap (gal K σ)) (generalLinearEmbeddingMap (gal K σ))) (σ * ·), (·.map (finiteAdeleEmbeddingMap (gal K σ))), 1)

section
variable {E : Type} [Field E] [NumberField E] [Algebra E K] [SMulCommClass G E K] {d : ℕ} (b : Module.Basis (Fin d) E K)

def galoisMatrix (J : Type) [Fintype J] [DecidableEq J] : G →* GL (J × Fin d) E := MonoidHom.toHomUnits <|
  ((compRingEquiv J (Fin d) E).toRingHom.comp ((scalar J).comp (LinearMap.toMatrixAlgEquiv b).toRingHom)).toMonoidHom.comp
    (DistribMulAction.toModuleEnd E K)

def resKer (P : Set (Pl E)) (ek : List (GL ((Fin N × Fin N) × Fin d) E) → Set ((Fin N × Fin N) × Fin d → Af E) → R) : EqKer N K R G := fun s U =>
  ek (s.map fun v => Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep v.1) * galoisMatrix b _ v.2) (Kron.resSet b P {y | of (Function.curry y) ∈ U})
end

variable [Fact p.Prime] [Algebra ℤ_[p] R] (f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ) (e : EqKer N K R G) (la : (Af K)ˣ → R)

def eqPush (r : List (SubspaceFlagVertex K N × SubspaceFlagVertex K N × G)) (h : Pt N N K → W) (a : GA K N) : W :=
  integ (e (r.map fun v => ((v.1.g, v.2.1.g), v.2.2))) fun y => h (a, y)

def eqZetaCo (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) (s : List (SubspaceFlagVertex K N × G)) (φ : GA K N → W) : M :=
  (tits K N).pull (dimX K N - 1) f (fun v z => (X.zetaLattice S (cong p K N) v.1 z, v.2))
    (cup (dimX K N - 1) (fun r => η (r.map Prod.fst)) (eqPush e)) s (X.zetaKernel S (cong p K N) stdTest la φ)

def eqZeta (𝒮 : Submodule R (GA K N → W)) : (srcSys G X 𝒮).Ch →ₗ[R] (X.sys 𝒮 ∅).Ch := (srcSys G X 𝒮).desc (eqZetaCo X S f e la (Sys.of _))

end ArtinAllFields.SphereSpectrum

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.ThetaLift
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.GlobalKudlaAction
open Matrix MeasureTheory NumberField IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction ArtinGalois.GlobalWeilTheta
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp]

def LocalSchwartzSpace (v : HeightOneSpectrum (𝓞 Kp)) (m : ℕ) : Submodule ℂ ((Fin m → Kv v) → ℂ) where
  carrier := {φ | IsLocallyConstant φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨ha.1.comp (fun z => r • z), ha.2.mono (Function.support_const_smul_subset r _)⟩

def ArchimedeanSchwartzSpace (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) : Submodule ℂ ((Fin m → InfiniteAdeleRing Kp) → ℂ) where
  carrier := {φ | IsArchSchwartz φ}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, fun x => by rw [Pi.add_apply, hf, hg]; rfl⟩
  smul_mem' := by
    rintro r _ ⟨f, hf⟩; exact ⟨r • f, fun x => by rw [Pi.smul_apply, hf]; rfl⟩

structure LocOp (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) where
  ArchimedeanOperator₂ : ArchimedeanSchwartzSpace Kp m →ₗ[ℂ] ArchimedeanSchwartzSpace Kp m
  T : (v : HeightOneSpectrum (𝓞 Kp)) → LocalSchwartzSpace v m →ₗ[ℂ] LocalSchwartzSpace v m
  S : Finset (HeightOneSpectrum (𝓞 Kp))
  unr : ∀ v ∉ S, ∀ f : LocalSchwartzSpace v m, f.1 = intInd v → (T v f).1 = intInd v

def LocOp.onFac {m : ℕ} (L : LocOp Kp m) (φ : Fac Kp m) : Fac Kp m where
  S := φ.S ∪ L.S
  loc v := (L.T v ⟨φ.loc v, φ.loc_schwartzBruhat v⟩).1
  loc_schwartzBruhat v := (L.T v ⟨φ.loc v, φ.loc_schwartzBruhat v⟩).2
  loc_unr v hv := L.unr v (fun h => hv (Finset.mem_union_right _ h)) _
    (φ.loc_unr v (fun h => hv (Finset.mem_union_left _ h)))
  inf := (L.ArchimedeanOperator₂ ⟨φ.inf, φ.inf_schwartz⟩).1
  inf_schwartz := (L.ArchimedeanOperator₂ ⟨φ.inf, φ.inf_schwartz⟩).2

def FacExt : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (L : LocOp Kp m),
  ∃ T : AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m, ∀ (φ : Fac Kp m) (h : φ.ev ∈ AdelicSchwartzBruhat Kp m), (T ⟨φ.ev, h⟩).1 = (L.onFac φ).ev


def PsiFac (ψ : AdelicAdditiveCharacter Kp) (ψinf : AddChar (InfiniteAdeleRing Kp) ℂ)
    (ψv : (v : HeightOneSpectrum (𝓞 Kp)) → AddChar (Kv v) ℂ) : Prop :=
  ∀ x : A Kp, ψ.ψ x = ψinf (infiniteAdeleProj x) * ∏ᶠ v, ψv v (pv v x)

def PsiFacEx : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (ψ : AdelicAdditiveCharacter Kp),
  ∃ (ψinf : AddChar (InfiniteAdeleRing Kp) ℂ) (ψv : (v : HeightOneSpectrum (𝓞 Kp)) → AddChar (Kv v) ℂ),
    PsiFac ψ ψinf ψv ∧ Continuous ψinf ∧ ∀ v, Continuous (ψv v)

def ThNe : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ), ∃ φ : AdelicSchwartzBruhat Kp m, AdelicThetaSum φ.1 ≠ 0

section Four
local instance measurableSpace_adelic_vector (m : ℕ) : MeasurableSpace (Fin m → A Kp) := borel _

def AdelicFourierTransform (ψ : AdelicAdditiveCharacter Kp) {m : ℕ} (ν : Measure (Fin m → A Kp)) (φ : (Fin m → A Kp) → ℂ) (y : Fin m → A Kp) : ℂ :=
  ∫ x, φ x * ψ.ψ (∑ i, x i * y i) ∂ν

def PoissonA : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (ψ : AdelicAdditiveCharacter Kp) (ν : Measure (Fin m → A Kp)),
  ν.IsAddHaarMeasure → ∃ C : ℂ, C ≠ 0 ∧ ∀ φ ∈ AdelicSchwartzBruhat Kp m, AdelicFourierTransform ψ ν φ ∈ AdelicSchwartzBruhat Kp m ∧ AdelicThetaSum (AdelicFourierTransform ψ ν φ) = C * AdelicThetaSum φ
end Four

def InP {K : Type} [CommRing K] {c : K ≃+* K} {M : ℕ} (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) : Prop :=
  ((g : GL (Fin M ⊕ Fin M) K) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) K).toBlocks₂₁ = 0

def UnitaryGeneratedBySiegelAndWeyl : Prop := ∀ (K : Type) [Field K] (c : K ≃+* K), (∀ a, c (c a) = a) → ∀ (M : ℕ) (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M),
  g ∈ Subgroup.closure {h : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M | InP h ∨ ((h : GL (Fin M ⊕ Fin M) K) : Matrix _ _ K) = ArtinGalois.UnitaryWeilRepresentation.J M}

def ConstOne : Prop := ∀ (K : Type) [Field K] (c : K ≃+* K) (M : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (R : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M →* (V →ₗ[ℂ] V)) (Θ : V →ₗ[ℂ] ℂ) (cw : ℂ), (∀ a, c (c a) = a) → Θ ≠ 0 →
  (∀ g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M, g ∈ Subgroup.closure
    {h : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M | InP h ∨ ((h : GL (Fin M ⊕ Fin M) K) : Matrix _ _ K) = ArtinGalois.UnitaryWeilRepresentation.J M}) →
  (∀ g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M, InP g → ∀ x, Θ (R g x) = Θ x) →
  (∀ g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M, ((g : GL (Fin M ⊕ Fin M) K) : Matrix _ _ K) = ArtinGalois.UnitaryWeilRepresentation.J M → ∀ x, Θ (R g x) = cw * Θ x) →
  ∀ g x, Θ (R g x) = Θ x

def ofReIm (d : Kp) {M : ℕ} (z : Fin (M + M) → A Kp) : Fin M → AKd d :=
  fun i => ⟨z (Fin.castAdd M i), z (Fin.natAdd M i)⟩

def SchwartzBruhatQuadAdelic (d : Kp) (M : ℕ) : Submodule ℂ ((Fin M → AKd d) → ℂ) :=
  (AdelicSchwartzBruhat Kp (M + M)).comap (LinearMap.funLeft ℂ ℂ (ofReIm d))

def ThS (d : Kp) {M : ℕ} (Φ : (Fin M → AKd d) → ℂ) : ℂ := ∑' x : Fin M → Q Kp d, Φ (fun i => φd d (x i))

def RatDbl : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (m M : ℕ) (Γ : Type) [Group Γ]
  (c : Q Kp d ≃+* Q Kp d) (ω : Γ →* (AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m)) (ι : Γ →* ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M)
  (R : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M →* (SchwartzBruhatQuadAdelic d M →ₗ[ℂ] SchwartzBruhatQuadAdelic d M)) (W : AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m →ₗ[ℂ] SchwartzBruhatQuadAdelic d M) (C : ℂ), C ≠ 0 →
  (∀ γ φ φ', R (ι γ) (W φ φ') = W (ω γ φ) φ') →
  (∀ φ φ', ThS d (W φ φ').1 = C * AdelicThetaSum φ.1 * AdelicThetaSum φ'.1) →
  (∀ g Φ, ThS d (R g Φ).1 = ThS d Φ.1) → (∃ φ : AdelicSchwartzBruhat Kp m, AdelicThetaSum φ.1 ≠ 0) →
  ∀ γ φ, AdelicThetaSum (ω γ φ).1 = AdelicThetaSum φ.1


def localSchrodingerModel {R : Type} [CommRing R] (ψv : AddChar R ℂ) (h : R) {m : ℕ} (y y' : Fin m → R) (φ : (Fin m → R) → ℂ) :
    (Fin m → R) → ℂ :=
  fun l => ψv (∑ i, (l i + h * y i) * y' i) * φ (l + y)

def IsProd {m : ℕ} {G Ginf : Type} [Group G] [Group Ginf] {Gv : HeightOneSpectrum (𝓞 Kp) → Type}
    [∀ v, Group (Gv v)] (loc : ∀ v, G →* Gv v) (locI : G →* Ginf)
    (ωv : ∀ v, Gv v →* (LocalSchwartzSpace v m →ₗ[ℂ] LocalSchwartzSpace v m)) (ωi : Ginf →* (ArchimedeanSchwartzSpace Kp m →ₗ[ℂ] ArchimedeanSchwartzSpace Kp m))
    (ω : G →* (AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m)) : Prop :=
  ∀ (g : G) (φ : Fac Kp m) (h : φ.ev ∈ AdelicSchwartzBruhat Kp m) (x : Fin m → A Kp),
    (ω g ⟨φ.ev, h⟩).1 x = (ωi (locI g) ⟨φ.inf, φ.inf_schwartz⟩).1 (fun i => infiniteAdeleProj (x i)) *
      ∏ᶠ v, (ωv v (loc v g) ⟨φ.loc v, φ.loc_schwartzBruhat v⟩).1 (fun i => pv v (x i))

def GlobProd : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (G Ginf : Type) [Group G] [Group Ginf]
  (Gv : HeightOneSpectrum (𝓞 Kp) → Type) [∀ v, Group (Gv v)] (loc : ∀ v, G →* Gv v) (locI : G →* Ginf)
  (ωv : ∀ v, Gv v →* (LocalSchwartzSpace v m →ₗ[ℂ] LocalSchwartzSpace v m)) (ωi : Ginf →* (ArchimedeanSchwartzSpace Kp m →ₗ[ℂ] ArchimedeanSchwartzSpace Kp m))
  (KO : ∀ v, Subgroup (Gv v)) (S : Finset (HeightOneSpectrum (𝓞 Kp))),
  (∀ v ∉ S, ∀ g ∈ KO v, ∀ f : LocalSchwartzSpace v m, f.1 = intInd v → (ωv v g f).1 = intInd v) →
  (∀ g : G, {v | loc v g ∉ KO v}.Finite) →
  ∃ ω : G →* (AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m), IsProd loc locI ωv ωi ω

def GlobK1 : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (G Ginf : Type) [Group G] [Group Ginf]
  (Gv : HeightOneSpectrum (𝓞 Kp) → Type) [∀ v, Group (Gv v)] (loc : ∀ v, G →* Gv v) (locI : G →* Ginf)
  (ωv : ∀ v, Gv v →* (LocalSchwartzSpace v m →ₗ[ℂ] LocalSchwartzSpace v m)) (ωi : Ginf →* (ArchimedeanSchwartzSpace Kp m →ₗ[ℂ] ArchimedeanSchwartzSpace Kp m))
  (ω : G →* (AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m)) (ψ : AdelicAdditiveCharacter Kp) (ψinf : AddChar (InfiniteAdeleRing Kp) ℂ)
  (ψv : (v : HeightOneSpectrum (𝓞 Kp)) → AddChar (Kv v) ℂ)
  (σ : G → (Fin m → A Kp) × (Fin m → A Kp) → (Fin m → A Kp) × (Fin m → A Kp))
  (σv : ∀ v, Gv v → (Fin m → Kv v) × (Fin m → Kv v) → (Fin m → Kv v) × (Fin m → Kv v))
  (σi : Ginf → (Fin m → InfiniteAdeleRing Kp) × (Fin m → InfiniteAdeleRing Kp) →
    (Fin m → InfiniteAdeleRing Kp) × (Fin m → InfiniteAdeleRing Kp)),
  PsiFac ψ ψinf ψv → IsProd loc locI ωv ωi ω →
  (∀ v g y, σv v (loc v g) (fun i => pv v (y.1 i), fun i => pv v (y.2 i)) =
    (fun i => pv v ((σ g y).1 i), fun i => pv v ((σ g y).2 i))) →
  (∀ g y, σi (locI g) (fun i => infiniteAdeleProj (y.1 i), fun i => infiniteAdeleProj (y.2 i)) =
    (fun i => infiniteAdeleProj ((σ g y).1 i), fun i => infiniteAdeleProj ((σ g y).2 i))) →
  (∀ v g (y : (Fin m → Kv v) × (Fin m → Kv v)) (f f' : LocalSchwartzSpace v m),
    f'.1 = localSchrodingerModel (ψv v) (pv v (algebraMap Kp (A Kp) (1 / 2))) y.1 y.2 f.1 →
    (ωv v g f').1 = localSchrodingerModel (ψv v) (pv v (algebraMap Kp (A Kp) (1 / 2))) (σv v g y).1 (σv v g y).2 (ωv v g f).1) →
  (∀ g (y : (Fin m → InfiniteAdeleRing Kp) × (Fin m → InfiniteAdeleRing Kp)) (f f' : ArchimedeanSchwartzSpace Kp m),
    f'.1 = localSchrodingerModel ψinf (infiniteAdeleProj (algebraMap Kp (A Kp) (1 / 2))) y.1 y.2 f.1 →
    (ωi g f').1 = localSchrodingerModel ψinf (infiniteAdeleProj (algebraMap Kp (A Kp) (1 / 2))) (σi g y).1 (σi g y).2 (ωi g f).1) →
  ∀ g (y : (Fin m → A Kp) × (Fin m → A Kp)) (φ φ' : AdelicSchwartzBruhat Kp m), φ'.1 = adelicSchrodingerModel ψ y.1 y.2 φ.1 →
    (ω g φ').1 = adelicSchrodingerModel ψ (σ g y).1 (σ g y).2 (ω g φ).1

def GlobLocal : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (G Ginf : Type) [Group G] [Group Ginf]
  (Gv : HeightOneSpectrum (𝓞 Kp) → Type) [∀ v, Group (Gv v)] (loc : ∀ v, G →* Gv v) (locI : G →* Ginf)
  (ωv : ∀ v, Gv v →* (LocalSchwartzSpace v m →ₗ[ℂ] LocalSchwartzSpace v m)) (ωi : Ginf →* (ArchimedeanSchwartzSpace Kp m →ₗ[ℂ] ArchimedeanSchwartzSpace Kp m))
  (ω : G →* (AdelicSchwartzBruhat Kp m →ₗ[ℂ] AdelicSchwartzBruhat Kp m)), IsProd loc locI ωv ωi ω →
  ∀ (v : HeightOneSpectrum (𝓞 Kp)) (g : G), locI g = 1 → (∀ w, w ≠ v → loc w g = 1) →
  ∀ (φ φ' : Fac Kp m) (h : φ.ev ∈ AdelicSchwartzBruhat Kp m), φ'.inf = φ.inf → (∀ w, w ≠ v → φ'.loc w = φ.loc w) →
    φ'.loc v = (ωv v (loc v g) ⟨φ.loc v, φ.loc_schwartzBruhat v⟩).1 → (ω g ⟨φ.ev, h⟩).1 = φ'.ev


def ThetaNonzeroOnSchwartzBruhat : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (M : ℕ), (∀ x : Kp, x * x ≠ d) →
  ∃ Φ : SchwartzBruhatQuadAdelic d M, ThS d Φ.1 ≠ 0

def ThP : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (M : ℕ) (c : Q Kp d ≃+* Q Kp d)
  (R : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M →* (SchwartzBruhatQuadAdelic d M →ₗ[ℂ] SchwartzBruhatQuadAdelic d M)), (∀ a, c (c a) = a) →
  (∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) (a : GL (Fin M) (Q Kp d)),
    ((g : GL (Fin M ⊕ Fin M) (Q Kp d)) : Matrix _ _ (Q Kp d)) = fromBlocks a.1 0 0 (ArtinGalois.UnitaryWeilRepresentation.dag c (a⁻¹).1) →
    ∀ (Φ : SchwartzBruhatQuadAdelic d M) (x : Fin M → Q Kp d), (R g Φ).1 (fun i => φd d (x i)) = Φ.1 (fun i => φd d ((x ᵥ* a.1) i))) →
  (∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) (b : Matrix (Fin M) (Fin M) (Q Kp d)), ArtinGalois.UnitaryWeilRepresentation.dag c b = b →
    ((g : GL (Fin M ⊕ Fin M) (Q Kp d)) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) (Q Kp d)) = fromBlocks 1 b 0 1 →
    ∀ (Φ : SchwartzBruhatQuadAdelic d M) (x : Fin M → Q Kp d), (R g Φ).1 (fun i => φd d (x i)) = Φ.1 (fun i => φd d (x i))) →
  ∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M), InP g → ∀ Φ : SchwartzBruhatQuadAdelic d M, ThS d (R g Φ).1 = ThS d Φ.1

@[reducible] def borelQuadAdelic (d : Kp) (M : ℕ) : MeasurableSpace (Fin M → AKd d) := borel _

section FourS
attribute [local instance] borelQuadAdelic

def HermitianAdelicFourierTransform {d : Kp} {M : ℕ} (ν : Measure (Fin M → AKd d)) (ψ : AdelicAdditiveCharacter Kp) (t q : Q Kp d)
    (Φ : (Fin M → AKd d) → ℂ) (x : Fin M → AKd d) : ℂ :=
  ∫ y, Φ y * ψ.ψ (2 * (φd d t * ∑ i, star (y i) * φd d q * x i).re) ∂ν

def ThW : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (M : ℕ) (ν : Measure (Fin M → AKd d))
  (ψ : AdelicAdditiveCharacter Kp) (t q : Q Kp d), (∀ x : Kp, x * x ≠ d) → ν.IsAddHaarMeasure → t ≠ 0 → q ≠ 0 →
  ∃ C : ℂ, C ≠ 0 ∧ ∀ Φ ∈ SchwartzBruhatQuadAdelic d M, HermitianAdelicFourierTransform ν ψ t q Φ ∈ SchwartzBruhatQuadAdelic d M ∧ ThS d (HermitianAdelicFourierTransform ν ψ t q Φ) = C * ThS d Φ

def ThetaWeylInvarianceOfPoisson : Prop := PoissonA → ThW
end FourS


def GlobProdJ : Prop := FacExt → GlobProd

section FourS2
attribute [local instance] borelQuadAdelic

def ThInvS : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (M : ℕ) (c : Q Kp d ≃+* Q Kp d)
  (R : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M →* (SchwartzBruhatQuadAdelic d M →ₗ[ℂ] SchwartzBruhatQuadAdelic d M)) (ν : Measure (Fin M → AKd d)) (ψ : AdelicAdditiveCharacter Kp)
  (t q : Q Kp d) (γ : ℂ), (∀ a, c a = star a) → (∀ x : Kp, x * x ≠ d) → ν.IsAddHaarMeasure → t ≠ 0 → q ≠ 0 →
  (∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) (a : GL (Fin M) (Q Kp d)),
    ((g : GL (Fin M ⊕ Fin M) (Q Kp d)) : Matrix _ _ (Q Kp d)) = fromBlocks a.1 0 0 (ArtinGalois.UnitaryWeilRepresentation.dag c (a⁻¹).1) →
    ∀ (Φ : SchwartzBruhatQuadAdelic d M) (x : Fin M → Q Kp d), (R g Φ).1 (fun i => φd d (x i)) = Φ.1 (fun i => φd d ((x ᵥ* a.1) i))) →
  (∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) (b : Matrix (Fin M) (Fin M) (Q Kp d)), ArtinGalois.UnitaryWeilRepresentation.dag c b = b →
    ((g : GL (Fin M ⊕ Fin M) (Q Kp d)) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) (Q Kp d)) = fromBlocks 1 b 0 1 →
    ∀ (Φ : SchwartzBruhatQuadAdelic d M) (x : Fin M → Q Kp d), (R g Φ).1 (fun i => φd d (x i)) = Φ.1 (fun i => φd d (x i))) →
  (∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M), ((g : GL (Fin M ⊕ Fin M) (Q Kp d)) : Matrix _ _ (Q Kp d)) = ArtinGalois.UnitaryWeilRepresentation.J M →
    ∀ (Φ : SchwartzBruhatQuadAdelic d M) x, (R g Φ).1 x = γ * HermitianAdelicFourierTransform ν ψ t q Φ.1 x) →
  ∀ (g : ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup c M) (Φ : SchwartzBruhatQuadAdelic d M), ThS d (R g Φ).1 = ThS d Φ.1
end FourS2

def ThetaInvarianceOfGenerators : Prop := UnitaryGeneratedBySiegelAndWeyl → ConstOne → ThP → ThW → ThetaNonzeroOnSchwartzBruhat → ThInvS


section See
attribute [local instance] measurableSpace_adelic_vector

def firstHalf₂ {m : ℕ} (z : Fin (m + m) → A Kp) : Fin m → A Kp := fun i => z (Fin.castAdd m i)
def secondHalf₂ {m : ℕ} (z : Fin (m + m) → A Kp) : Fin m → A Kp := fun i => z (Fin.natAdd m i)

def Wig (ψ : AdelicAdditiveCharacter Kp) {m : ℕ} (ν : Measure (Fin m → A Kp)) (L : Matrix (Fin (m + m)) (Fin (m + m)) Kp)
    (φ φ' : (Fin m → A Kp) → ℂ) (z : Fin (m + m) → A Kp) : ℂ :=
  let u := (L.map (algebraMap Kp (A Kp))) *ᵥ z
  ∫ t, φ (firstHalf₂ u + fun i => algebraMap Kp (A Kp) (1 / 2) * t i) * φ' (firstHalf₂ u - fun i => algebraMap Kp (A Kp) (1 / 2) * t i) *
    ψ.ψ (∑ i, t i * secondHalf₂ u i) ∂ν

def SeesawThetaFactorization : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) (ψ : AdelicAdditiveCharacter Kp) (ν : Measure (Fin m → A Kp)),
  ν.IsAddHaarMeasure → ∃ C : ℂ, C ≠ 0 ∧ ∀ (L : Matrix (Fin (m + m)) (Fin (m + m)) Kp), IsUnit L.det →
    ∀ φ ∈ AdelicSchwartzBruhat Kp m, ∀ φ' ∈ AdelicSchwartzBruhat Kp m, Wig ψ ν L φ φ' ∈ AdelicSchwartzBruhat Kp (m + m) ∧ AdelicThetaSum (Wig ψ ν L φ φ') = C * AdelicThetaSum φ * AdelicThetaSum φ'

def SeesawThetaFactorizationOfPoisson : Prop := PoissonA → SeesawThetaFactorization
end See

end ArtinGalois.GlobalKudlaAction

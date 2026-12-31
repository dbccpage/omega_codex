import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.SiegelSets
import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.KudlaSplitting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.SplitTestVector
import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.GlobalWeilTheta
open Matrix MeasureTheory NumberField IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

def trQ {R : Type} [CommRing R] {a : R} (z : Q R a) : R := 2 * z.re

def sW {R : Type} [CommRing R] {a : R} (H : Matrix (Fin N) (Fin N) (Q R a)) (κ : Q R a)
    (x y : Matrix (Fin N) (Fin N) (Q R a)) : R :=
  trQ (κ * trace (x * (H⁻¹ * star y * H)))

structure GlobalPolarization (D : Datum Kp (Fin N)) where
  κ : Q Kp D.d
  κ_odd : star κ = -κ
  κ_ne : κ ≠ 0
  m : ℕ
  e : Fin m → Matrix (Fin N) (Fin N) (Q Kp D.d)
  f : Fin m → Matrix (Fin N) (Fin N) (Q Kp D.d)
  span : ∀ x, ∃ a b : Fin m → Kp, x = ∑ i, a i • e i + ∑ i, b i • f i
  ee : ∀ i j, sW D.H κ (e i) (e j) = 0
  ff : ∀ i j, sW D.H κ (f i) (f j) = 0
  ef : ∀ i j, sW D.H κ (e i) (f j) = if i = j then 1 else 0

variable {D : Datum Kp (Fin N)}

def PolarizedAdelicPoint (P : GlobalPolarization D) (a b : Fin P.m → A Kp) : Matrix (Fin N) (Fin N) (AKd D.d) :=
  ∑ i, a i • (P.e i).map (φd D.d) + ∑ i, b i • (P.f i).map (φd D.d)

def Moves (P : GlobalPolarization D) (g : UnitaryAdelicPoints₂ D × UnitaryAdelicPoints₂ D) (y y' z z' : Fin P.m → A Kp) : Prop :=
  PolarizedAdelicPoint P z z' = mat D g.2 * PolarizedAdelicPoint P y y' * mat D g.1⁻¹

structure AdelicAdditiveCharacter (Kp : Type) [Field Kp] [NumberField Kp] where
  ψ : AddChar (A Kp) ℂ
  cont : Continuous ψ
  rat : ∀ x : Kp, ψ (algebraMap Kp (A Kp) x) = 1
  nontriv : ∃ x, ψ x ≠ 1

def adelicSchrodingerModel (ψ : AdelicAdditiveCharacter Kp) {m : ℕ} (y y' : Fin m → A Kp) (φ : (Fin m → A Kp) → ℂ) : (Fin m → A Kp) → ℂ :=
  fun l => ψ.ψ (∑ i, (l i + algebraMap Kp (A Kp) (1 / 2) * y i) * y' i) * φ (l + y)

def AdelicThetaSum {m : ℕ} (φ : (Fin m → A Kp) → ℂ) : ℂ := ∑' l : Fin m → Kp, φ (fun i => algebraMap Kp (A Kp) (l i))

def intInd {m : ℕ} (v : HeightOneSpectrum (𝓞 Kp)) (x : Fin m → Kv v) : ℂ :=
  if ∀ i, x i ∈ v.adicCompletionIntegers Kp then 1 else 0

def IsArchSchwartz {m : ℕ} (φ : (Fin m → InfiniteAdeleRing Kp) → ℂ) : Prop :=
  ∃ F : SchwartzMap (Fin m → InfinitePlace Kp → ℂ) ℂ,
    ∀ x, φ x = F (fun i w => InfinitePlace.Completion.extensionEmbedding w (x i w))

structure Fac (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) where
  S : Finset (HeightOneSpectrum (𝓞 Kp))
  loc : (v : HeightOneSpectrum (𝓞 Kp)) → (Fin m → Kv v) → ℂ
  loc_schwartzBruhat : ∀ v, IsLocallyConstant (loc v) ∧ HasCompactSupport (loc v)
  loc_unr : ∀ v ∉ S, loc v = intInd v
  inf : (Fin m → InfiniteAdeleRing Kp) → ℂ
  inf_schwartz : IsArchSchwartz inf

def Fac.ev {m : ℕ} (φ : Fac Kp m) (x : Fin m → A Kp) : ℂ :=
  φ.inf (fun i => infiniteAdeleProj (x i)) * ∏ᶠ v, φ.loc v (fun i => pv v (x i))

def AdelicSchwartzBruhat (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) : Submodule ℂ ((Fin m → A Kp) → ℂ) :=
  Submodule.span ℂ (Set.range (Fac.ev (Kp := Kp) (m := m)))

def toW {R : Type} [CommRing R] {a : R} (r : R) (hr : r * r = a) : Q R a →+* R where
  toFun z := z.re + r * z.im
  map_one' := by simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring
  map_mul' z w := by subst hr; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  map_zero' := by simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; ring
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

def wc (v : HeightOneSpectrum (𝓞 Kp)) (r : Kv v) (hr : r * r = pv v (algebraMap Kp (A Kp) D.d)) (g : UnitaryLocalPoints D v) :
    GL (Fin N) (Kv v) :=
  Units.map (RingHom.mapMatrix (toW r hr)).toMonoidHom g.1

def SuppAt (v : HeightOneSpectrum (𝓞 Kp)) (g : UnitaryAdelicPoints₂ D) : Prop := (∀ v', v' ≠ v → loc D v' g = 1) ∧ locInf D g = 1

def IsIdeleAtSplitPlace (v : HeightOneSpectrum (𝓞 Kp)) (r : Kv v) (u : (AKd D.d)ˣ) (x : Kv v) : Prop :=
  (∀ v', v' ≠ v → pv v' u.1.re = 1 ∧ pv v' u.1.im = 0) ∧ infiniteAdeleProj u.1.re = 1 ∧ infiniteAdeleProj u.1.im = 0 ∧
    pv v u.1.re + r * pv v u.1.im = x ∧ pv v u.1.re - r * pv v u.1.im = 1

structure TwistedKudlaAction (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp) (μ χ : (AKd D.d)ˣ →* ℂˣ) where
  ω : UnitaryAdelicPoints₂ D × UnitaryAdelicPoints₂ D →* (AdelicSchwartzBruhat Kp P.m →ₗ[ℂ] AdelicSchwartzBruhat Kp P.m)
  K1 : ∀ g y y' z z', Moves P g y y' z z' → ∀ φ φ' : AdelicSchwartzBruhat Kp P.m, φ'.1 = adelicSchrodingerModel ψ y y' φ.1 →
    (ω g φ').1 = adelicSchrodingerModel ψ z z' (ω g φ).1
  rat : ∀ (γ₁ γ₂ : UnitaryRationalPoints₃ D) (φ : AdelicSchwartzBruhat Kp P.m), AdelicThetaSum (ω (rat D γ₁, rat D γ₂) φ).1 = AdelicThetaSum φ.1
  μw : (v : HeightOneSpectrum (𝓞 Kp)) → (r : Kv v) → r * r = pv v (algebraMap Kp (A Kp) D.d) → (Kv v)ˣ →* ℂˣ
  χw : (v : HeightOneSpectrum (𝓞 Kp)) → (r : Kv v) → r * r = pv v (algebraMap Kp (A Kp) D.d) → (Kv v)ˣ →* ℂˣ
  chars : ∀ v r hr (x : (Kv v)ˣ) (u : (AKd D.d)ˣ), IsIdeleAtSplitPlace v r u x → μw v r hr x = μ u ∧ χw v r hr x = χ u
  M : (v : HeightOneSpectrum (𝓞 Kp)) → (r : Kv v) → r * r = pv v (algebraMap Kp (A Kp) D.d) →
    (Matrix (Fin N) (Fin N) (Kv v) → ℂ) →ₗ[ℂ] ((Fin P.m → Kv v) → ℂ)
  M_inj : ∀ v r hr, Function.Injective (M v r hr)
  M_schwartzBruhat : ∀ v r hr (ϑ : Matrix (Fin N) (Fin N) (Kv v) → ℂ), IsLocallyConstant ϑ → HasCompactSupport ϑ →
    IsLocallyConstant (M v r hr ϑ) ∧ HasCompactSupport (M v r hr ϑ)
  M_unr : ∃ S : Finset (HeightOneSpectrum (𝓞 Kp)), ∀ v r hr, v ∉ S →
    M v r hr (fun l => if ∀ i j, l i j ∈ v.adicCompletionIntegers Kp then 1 else 0) = intInd v
  pin : ∀ v r hr (g : UnitaryAdelicPoints₂ D × UnitaryAdelicPoints₂ D), SuppAt v g.1 → SuppAt v g.2 →
    ∀ (φ φ' : Fac Kp P.m) (ϑ : Matrix (Fin N) (Fin N) (Kv v) → ℂ) (h : φ.ev ∈ AdelicSchwartzBruhat Kp P.m),
      φ.loc v = M v r hr ϑ → φ'.inf = φ.inf → (∀ v', v' ≠ v → φ'.loc v' = φ.loc v') →
      φ'.loc v = M v r hr (ArtinGalois.SplitTestVector.actTw N (μw v r hr) (χw v r hr) (wc v r hr (loc D v g.1)) (wc v r hr (loc D v g.2)) ϑ) →
      (ω g ⟨φ.ev, h⟩).1 = φ'.ev

def ideleInclusion (D : Datum Kp (Fin N)) : (A Kp)ˣ →* (AKd D.d)ˣ := Units.map (algebraMap (A Kp) (AKd D.d)).toMonoidHom

def IsSplitMu (μ : (AKd D.d)ˣ →* ℂˣ) : Prop :=
  letI : MeasurableSpace (A Kp) := borel (A Kp)
  ∃ ab : (A Kp)ˣ → ℝ, (∀ t, 0 < ab t) ∧
    (∀ ν : Measure (A Kp), ν.IsAddHaarMeasure →
      ∀ t : (A Kp)ˣ, ν.map (fun x => t.1 * x) = ENNReal.ofReal (ab t)⁻¹ • ν) ∧
    (∀ (y : (AKd D.d)ˣ) (t : (A Kp)ˣ), algebraMap (A Kp) (AKd D.d) t.1 = y.1 * star y.1 →
      ((μ (ideleInclusion D t) : ℂˣ) : ℂ) = ab t) ∧
    (∀ t : Kpˣ, μ (ideleInclusion D (Units.map (algebraMap Kp (A Kp)).toMonoidHom t)) = 1) ∧
    (∃ t : (A Kp)ˣ, ((μ (ideleInclusion D t) : ℂˣ) : ℂ) ≠ ab t)

def ExistsTwistedKudlaAction : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp)
  (μ χ : (AKd D.d)ˣ →* ℂˣ),
  (∀ γ : (Q Kp D.d)ˣ, μ (Units.map (φd D.d).toMonoidHom γ) = 1) → IsSplitMu μ →
  (∀ γ : (Q Kp D.d)ˣ, χ (Units.map (φd D.d).toMonoidHom γ) = 1) → (∀ t : (A Kp)ˣ, χ (ideleInclusion D t) = 1) →
  Nonempty (TwistedKudlaAction P ψ μ χ)

section Lift
attribute [local instance] ArtinGalois.UGrpF.topA
local instance measurableSpace_adelic_group : MeasurableSpace (UnitaryAdelicPoints₂ D) := @borel _ (ArtinGalois.UGrpF.topA D)

def kern {P : GlobalPolarization D} {ψ : AdelicAdditiveCharacter Kp} {μ χ : (AKd D.d)ˣ →* ℂˣ} (W : TwistedKudlaAction P ψ μ χ) (φ : AdelicSchwartzBruhat Kp P.m) (g₁ g₂ : UnitaryAdelicPoints₂ D) : ℂ :=
  AdelicThetaSum (W.ω (g₁, g₂) φ).1

def lift {P : GlobalPolarization D} {ψ : AdelicAdditiveCharacter Kp} {μ χ : (AKd D.d)ˣ →* ℂˣ} (W : TwistedKudlaAction P ψ μ χ) (ν : Measure (UnitaryAdelicPoints₂ D)) (F : Set (UnitaryAdelicPoints₂ D))
    (φ : AdelicSchwartzBruhat Kp P.m) (f : UnitaryAdelicPoints₂ D → ℂ) (g₂ : UnitaryAdelicPoints₂ D) : ℂ :=
  ∫ g₁ in F, kern W φ g₁ g₂ * f g₁ ∂ν

def IsAut (f : UnitaryAdelicPoints₂ D → ℂ) : Prop := ∀ γ ∈ ΓU D, ∀ g, f (γ * g) = f g

def LiftFD : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp)
  (μ χ : (AKd D.d)ˣ →* ℂˣ) (W : TwistedKudlaAction P ψ μ χ) (ν : Measure (UnitaryAdelicPoints₂ D)), ν.IsMulLeftInvariant →
  ∀ F F' : Set (UnitaryAdelicPoints₂ D), IsFundamentalDomain (ΓU D) F ν → IsFundamentalDomain (ΓU D) F' ν →
  ∀ (φ : AdelicSchwartzBruhat Kp P.m) (f : UnitaryAdelicPoints₂ D → ℂ), IsAut f → lift W ν F φ f = lift W ν F' φ f

def LiftAut : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp)
  (μ χ : (AKd D.d)ˣ →* ℂˣ) (W : TwistedKudlaAction P ψ μ χ) (ν : Measure (UnitaryAdelicPoints₂ D)), ν.IsMulLeftInvariant →
  ∀ F : Set (UnitaryAdelicPoints₂ D), IsFundamentalDomain (ΓU D) F ν →
  ∀ (φ : AdelicSchwartzBruhat Kp P.m) (f : UnitaryAdelicPoints₂ D → ℂ), IsAut f → IsAut (lift W ν F φ f)

def LiftTgt : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp)
  (μ χ : (AKd D.d)ˣ →* ℂˣ) (W : TwistedKudlaAction P ψ μ χ) (ν : Measure (UnitaryAdelicPoints₂ D)) (F : Set (UnitaryAdelicPoints₂ D)) (φ : AdelicSchwartzBruhat Kp P.m) (f : UnitaryAdelicPoints₂ D → ℂ)
  (g₂ h : UnitaryAdelicPoints₂ D), lift W ν F φ f (g₂ * h) = lift W ν F (W.ω (1, h) φ) f g₂

def LiftSrc : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (P : GlobalPolarization D) (ψ : AdelicAdditiveCharacter Kp)
  (μ χ : (AKd D.d)ˣ →* ℂˣ) (W : TwistedKudlaAction P ψ μ χ) (ν : Measure (UnitaryAdelicPoints₂ D)), ν.IsMulLeftInvariant → ν.IsMulRightInvariant →
  ∀ F : Set (UnitaryAdelicPoints₂ D), IsFundamentalDomain (ΓU D) F ν →
  ∀ (φ : AdelicSchwartzBruhat Kp P.m) (f : UnitaryAdelicPoints₂ D → ℂ), IsAut f → ∀ h : UnitaryAdelicPoints₂ D,
    lift W ν F φ (fun g => f (g * h)) = lift W ν F (W.ω (h⁻¹, 1) φ) f

end Lift

end ArtinGalois.GlobalWeilTheta

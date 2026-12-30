import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

abbrev ArithSemidirectProduct₂AtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) : Type := X.F ⋊[A.ρ1] A.G1

structure Pre0AtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) where
  KK : Type
  [iF : Field KK]
  [iR : Algebra (RatFunc (Qb p)) KK]
  [iK : Algebra (Qb p) KK]
  [iT : IsScalarTower (Qb p) (RatFunc (Qb p)) KK]
  E : Subgroup (ArithSemidirectProduct₂AtEveryPrime A)
  act : E →* RingAut KK
  faith : Function.Injective act
  semi : ∀ (e : E) (s : Qb p),
    act e (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) s)
  cont : ∀ z : KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N → (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → act e z = z
  img : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ ∈ U, ∃ e : E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = σ
  D_closed : IsClosed {d : X.F | SemidirectProduct.inl d ∈ E}
  fixX : ∀ e : E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → ∀ r : RatFunc (Qb p),
    act e (algebraMap (RatFunc (Qb p)) KK r) = algebraMap (RatFunc (Qb p)) KK r
  fin : ∃ B : Finset KK, ∀ z : KK, (∀ e : E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → act e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set KK)
attribute [instance] Pre0AtEveryPrime.iF Pre0AtEveryPrime.iR Pre0AtEveryPrime.iK Pre0AtEveryPrime.iT

structure PreAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) extends Pre0AtEveryPrime A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : ArithSemidirectProduct₂AtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1
  cusp : ∀ O : Place (Qb p) KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)

def WeightOneHomomorphismsAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

namespace Pre0AtEveryPrime
open AbsoluteGrothendieck.CrossedProductTowers.Pre0
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def D : Subgroup X.F := T.E.comap SemidirectProduct.inl

open Classical in
def a (d : X.F) (z : T.KK) : T.KK := if h : SemidirectProduct.inl d ∈ T.E then T.act ⟨_, h⟩ z else z

def x : T.KK := algebraMap (RatFunc (Qb p)) T.KK RatFunc.X

def M (V : Subgroup X.F) : IntermediateField (RatFunc (Qb p)) T.KK where
  carrier := {z | ∀ d ∈ T.D ⊓ V, T.a d z = z}
  mul_mem' := fun ha hb d hd => by
    have h : SemidirectProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  add_mem' := fun ha hb d hd => by
    have h : SemidirectProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_add, h1, h2]
  algebraMap_mem' := fun r d hd => by
    have h : SemidirectProduct.inl d ∈ T.E := hd.1
    simp only [a, dif_pos h]
    exact T.fixX ⟨_, h⟩ rfl r
  inv_mem' := fun z ha d hd => by
    have h : SemidirectProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    simp only [a, dif_pos h] at h1 ⊢
    rw [map_inv₀, h1]

def MapsPlaceTo₃ (d : X.F) (O O' : Place (Qb p) T.KK) : Prop := d ∈ T.D ∧ ∀ z, z ∈ O.1 ↔ T.a d z ∈ O'.1

def Par (V : Subgroup X.F) (O : Place (Qb p) T.KK) (t : T.KK) : Prop :=
  t ∈ T.M V ∧ t ≠ 0 ∧ O.1.valuation t < 1 ∧
    ∀ z ∈ T.M V, O.1.valuation z < 1 → O.1.valuation z ≤ O.1.valuation t

def Gen (V : Subgroup X.F) (O : Place (Qb p) T.KK) (ν : X.F) : Prop :=
  (∀ d, d ∈ Cyc ν ↔ d ∈ V ∧ T.MapsPlaceTo₃ d O O) ∧ ∀ (t s : T.KK) (k : ℕ), T.Par V O t →
    O.1.valuation s ^ p ^ k = O.1.valuation t →
    O.1.valuation (T.a ν s / s - algebraMap (Qb p) T.KK (algClosureRootOfUnity p k)) < 1

def IsFormOfHomomorphism (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]

def Frm (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A V, T.IsFormOfHomomorphism V w g}

def CoverFunctionField (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, z = g / g'}

def Tower : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.CoverFunctionField V

def Br : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O

def SameQuotientCurve (T' : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (g : Fin m → T.KK) (g' : Fin m → T'.KK),
    (∀ j, w j ∈ WeightOneHomomorphismsAtEveryPrime A V ∧ T.IsFormOfHomomorphism V (w j) (g j) ∧ T'.IsFormOfHomomorphism V (w j) (g' j)) →
    ∀ (k : ℕ) (f : MvPolynomial (Fin m) (Qb p)), f.IsHomogeneous k →
      (MvPolynomial.aeval g f = 0 ↔ MvPolynomial.aeval g' f = 0)

def BranchRepsOverCusp (V : Subgroup X.F) (y : X.F) (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) : Prop :=
  (∀ O ∈ B, ∃ ν, ∃ v ∈ V, T.Gen V O ν ∧ ν ≠ 1 ∧ IsPadicPower₃ p (v * y * v⁻¹) (h O) ν) ∧
  (∀ O ∈ B, ∀ O' ∈ B, ∀ d ∈ V, T.MapsPlaceTo₃ d O O' → O = O') ∧
  ∀ O ν, ∀ v ∈ V, T.Gen V O ν → ν ≠ 1 → ν ∈ Cyc (v * y * v⁻¹) → ∃ O0 ∈ B, ∃ d ∈ V, T.MapsPlaceTo₃ d O0 O

def Lam (V : Subgroup X.F) (la : ℤ_[p]) : Prop :=
  ∀ (c : Fin X.n) (t : X.F) B h, T.BranchRepsOverCusp V (t * X.x c * t⁻¹) B h →
    ∑ O ∈ B, h O = (V.relIndex (Cyc (t * X.x c * t⁻¹)) : ℤ_[p]) * la

def Full : Prop := T.E = ⊤ ∧ T.Tower ∧
  (∀ (c : Fin X.n) (t : X.F), ∃! O : Place (Qb p) T.KK, ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)) ∧
  ∀ O : Place (Qb p) T.KK, (∀ d, T.MapsPlaceTo₃ d O O → d = 1) ∨
    ∃ (c : Fin X.n) (t : X.F), ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)

end Pre0AtEveryPrime
variable (p)

def GaloisTheoryStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    FiniteDimensional (RatFunc (Qb p)) (T.M V) ∧ IsGalois (T.M V) T.KK ∧
    (∀ γ : T.KK ≃ₐ[T.M V] T.KK, ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z) ∧
    (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V →
      Module.finrank (RatFunc (Qb p)) (T.M V') =
        (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V)) ∧
    (∀ z : T.KK, ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V') ∧
    (∀ O : Place (Qb p) T.KK, (∃ t, T.Par V O t) ∧ ∃! ν, T.Gen V O ν) ∧
    (∀ O O' : Place (Qb p) T.KK, (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.MapsPlaceTo₃ d O O') ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → isAlgebraicOverSubfield G.FF (io T.x) →
      ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)

def DifferentialOfCharacterAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, (∃! g, T.IsFormOfHomomorphism V w g) ∧ ∀ g, T.IsFormOfHomomorphism V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ WeightOneHomomorphismsAtEveryPrime A V' ∧ T.IsFormOfHomomorphism V' w g) ∧
      (∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ g', T.IsFormOfHomomorphism V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
        T.IsFormOfHomomorphism V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', SemidirectProduct.inl v' = (e : ArithSemidirectProduct₂AtEveryPrime A) * SemidirectProduct.inl v * (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : ArithSemidirectProduct₂AtEveryPrime A).right * (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ WeightOneHomomorphismsAtEveryPrime A V' ∧ T.IsFormOfHomomorphism V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def GaussPointLambdaExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c : Fin X.n) (t : X.F), ∃ B h, T.BranchRepsOverCusp V (t * X.x c * t⁻¹) B h) ∧ (∃! la, T.Lam V la) ∧
    ∀ la, T.Lam V la →
      (∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → V' ≤ V → T.Lam V' la' →
        (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la) ∧
      (la ≠ 0 → IsOpen (T.D : Set X.F) ∧
        ∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → T.Lam V' la' → la' ≠ 0)
variable {p}

def BranchedTowerGroupIsOpenAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) : Prop := ∀ T : PreAtEveryPrime A, T.Tower → T.Br → IsOpen (T.D : Set X.F)

def BranchedTowersHaveSameCurvesAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) : Prop := ∀ T T' : PreAtEveryPrime A, T.Tower → T.Br → T'.Tower → T'.Br →
    ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime V

def CuspGroupUniquePlaceAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) : Prop := ∀ T : PreAtEveryPrime A, T.Tower → T.Br → ∀ (c : Fin X.n) (t : X.F),
    ∃! O : Place (Qb p) T.KK, ∃ d ∈ Cyc (t * X.x c * t⁻¹), d ≠ 1 ∧ T.MapsPlaceTo₃ d O O

def DegFAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] : Prop :=
  ∀ (m : ℕ) (g : Fin m → T.M ⊤), LinearIndependent (Qb p) g → (∀ j, (g j : T.KK) ∈ T.Frm ⊤) →
    (∀ z ∈ T.Frm ⊤, z ∈ Submodule.span (Qb p) (Set.range fun j => (g j : T.KK))) →
    FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) g + 2 ≤ X.n
variable (p)

def ExistsFullTowerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), (∃ T : PreAtEveryPrime A, T.Tower ∧ T.Br) → BranchedTowerGroupIsOpenAtEveryPrime A → BranchedTowersHaveSameCurvesAtEveryPrime A → CuspGroupUniquePlaceAtEveryPrime A →
    ∃ T : PreAtEveryPrime A, T.Full

def CofinalFunctionFieldAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), T.Full → ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
    ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ∧ ∀ z, z ∈ T.M V ↔ z ∈ T.CoverFunctionField V

def TowerGenusZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.g = 0 → 3 ≤ X.n → T.Full → DegFAtEveryPrime T → IsLine1 p A.ρ1 X.x

end

end AbsoluteGrothendieck.CrossedProductTowers

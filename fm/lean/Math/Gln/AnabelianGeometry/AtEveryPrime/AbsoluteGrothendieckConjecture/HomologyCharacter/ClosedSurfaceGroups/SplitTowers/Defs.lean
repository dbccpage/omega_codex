import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisAction

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g iT n x)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

abbrev GaloisSemidirectProductAtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) : Type := X.F ⋊[A.ρ1] A.G1

structure Pre0AtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) where
  KK : Type
  [iF : Field KK]
  [iR : Algebra (RatFunc (Qb p)) KK]
  [iK : Algebra (Qb p) KK]
  [iT : IsScalarTower (Qb p) (RatFunc (Qb p)) KK]
  E : Subgroup (GaloisSemidirectProductAtEveryPrime A)
  act : E →* RingAut KK
  faith : Function.Injective act
  semi : ∀ (e : E) (s : Qb p),
    act e (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((((e : GaloisSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) s)
  cont : ∀ z : KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : E, (e : GaloisSemidirectProductAtEveryPrime A).left ∈ N → (((e : GaloisSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → act e z = z
  img : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ ∈ U, ∃ e : E, (e : GaloisSemidirectProductAtEveryPrime A).left ∈ N ∧ (((e : GaloisSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = σ
  D_closed : IsClosed {d : X.F | SemidirectProduct.inl d ∈ E}
  fixX : ∀ e : E, (e : GaloisSemidirectProductAtEveryPrime A).right = 1 → ∀ r : RatFunc (Qb p),
    act e (algebraMap (RatFunc (Qb p)) KK r) = algebraMap (RatFunc (Qb p)) KK r
  fin : ∃ B : Finset KK, ∀ z : KK, (∀ e : E, (e : GaloisSemidirectProductAtEveryPrime A).right = 1 → act e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set KK)
attribute [instance] Pre0AtEveryPrime.iF Pre0AtEveryPrime.iR Pre0AtEveryPrime.iK Pre0AtEveryPrime.iT

structure PreAtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) extends Pre0AtEveryPrime A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : GaloisSemidirectProductAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : GaloisSemidirectProductAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1
  cusp : ∀ (O : Place (Qb p) KK) (e : E), (e : GaloisSemidirectProductAtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → e = 1

def SplitWeightOneHomsAtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

namespace Pre0AtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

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

def SplitTowerMapsPlace (d : X.F) (O O' : Place (Qb p) T.KK) : Prop := d ∈ T.D ∧ ∀ z, z ∈ O.1 ↔ T.a d z ∈ O'.1

def Par (V : Subgroup X.F) (O : Place (Qb p) T.KK) (t : T.KK) : Prop :=
  t ∈ T.M V ∧ t ≠ 0 ∧ O.1.valuation t < 1 ∧
    ∀ z ∈ T.M V, O.1.valuation z < 1 → O.1.valuation z ≤ O.1.valuation t

def Gen (V : Subgroup X.F) (O : Place (Qb p) T.KK) (ν : X.F) : Prop :=
  (∀ d, d ∈ Cyc ν ↔ d ∈ V ∧ T.SplitTowerMapsPlace d O O) ∧ ∀ (t s : T.KK) (k : ℕ), T.Par V O t →
    O.1.valuation s ^ p ^ k = O.1.valuation t →
    O.1.valuation (T.a ν s / s - algebraMap (Qb p) T.KK (algClosureRootOfUnity p k)) < 1

def IsSplitFormOfHom (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]

def Frm (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ SplitWeightOneHomsAtEveryPrime A V, T.IsSplitFormOfHom V w g}

def SplitFormRatioField (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, z = g / g'}

def Tower : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.SplitFormRatioField V

def HasOpenTowerGroup : Prop := IsOpen (T.D : Set X.F)

def Full : Prop := T.E = ⊤ ∧ T.Tower

def SameLevelCurve (T' : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (g : Fin m → T.KK) (g' : Fin m → T'.KK),
    (∀ j, w j ∈ SplitWeightOneHomsAtEveryPrime A V ∧ T.IsSplitFormOfHom V (w j) (g j) ∧ T'.IsSplitFormOfHom V (w j) (g' j)) →
    ∀ (k : ℕ) (f : MvPolynomial (Fin m) (Qb p)), f.IsHomogeneous k →
      (MvPolynomial.aeval g f = 0 ↔ MvPolynomial.aeval g' f = 0)

end Pre0AtEveryPrime
variable (p)

def GaloisTheoryStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    FiniteDimensional (RatFunc (Qb p)) (T.M V) ∧ IsGalois (T.M V) T.KK ∧
    (∀ γ : T.KK ≃ₐ[T.M V] T.KK, ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z) ∧
    (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V →
      Module.finrank (RatFunc (Qb p)) (T.M V') =
        (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V)) ∧
    (∀ z : T.KK, ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V') ∧
    (∀ O : Place (Qb p) T.KK, (∃ t, T.Par V O t) ∧ ∃! ν, T.Gen V O ν) ∧
    (∀ O O' : Place (Qb p) T.KK, (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.SplitTowerMapsPlace d O O') ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → isAlgebraicOverSubfield G.FF (io T.x) →
      ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)

def DifferentialOfCharacterAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ SplitWeightOneHomsAtEveryPrime A V, (∃! g, T.IsSplitFormOfHom V w g) ∧ ∀ g, T.IsSplitFormOfHom V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ SplitWeightOneHomsAtEveryPrime A V' ∧ T.IsSplitFormOfHom V' w g) ∧
      (∀ w' ∈ SplitWeightOneHomsAtEveryPrime A V, ∀ g', T.IsSplitFormOfHom V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SplitWeightOneHomsAtEveryPrime A V ∧
        T.IsSplitFormOfHom V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', SemidirectProduct.inl v' = (e : GaloisSemidirectProductAtEveryPrime A) * SemidirectProduct.inl v * (e : GaloisSemidirectProductAtEveryPrime A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : GaloisSemidirectProductAtEveryPrime A).right * (((e : GaloisSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ SplitWeightOneHomsAtEveryPrime A V' ∧ T.IsSplitFormOfHom V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)
variable {p}

def OpenTowersSameCurves₂AtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) : Prop := ∀ T T' : PreAtEveryPrime A, T.Tower → T.HasOpenTowerGroup → T'.Tower → T'.HasOpenTowerGroup →
    ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V ≤ N ∧ T.SameLevelCurve T'.toPre0AtEveryPrime V
variable (p)

def ExistsFullTowerAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), (∃ T : PreAtEveryPrime A, T.Tower ∧ T.HasOpenTowerGroup) → OpenTowersSameCurves₂AtEveryPrime A → ∃ T : PreAtEveryPrime A, T.Full

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Pnt_Cut_atEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A),
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
      (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x ∉ G.C' ∧
      io T.x ∈ L ∧ isLogDerivations (G.ext hL) D ∧
      G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → io T.x ∉ G.C' →
      (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK), LinearIndependent (Qb p) g →
        ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
        (D : Fin n → G.CC → G.CC), io T.x ∈ L → isLogDerivations (G.ext hL) D → (∃ k, D k (io T.x) ≠ 0) ∧
        (∀ B : Finset T.KK, ∃ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC)
          (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') (D' : Fin n → G.CC → G.CC), L ≤ L' ∧ (∀ z ∈ B, io z ∈ L') ∧
          isLogDerivations (G.ext hL') D' ∧ ∀ k, ∀ s ∈ L, D' k s = D k s) ∧
        (∀ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F')
          (D' : Fin n → G.CC → G.CC), isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s) ∧
        ∀ (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 → ∀ z, io z ∈ L → ∀ k, D k (io z) = io (Dx z) * D k (io T.x)

def DifferentialOfPadicHom₃AtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      (∀ z : T.M V, (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) → z ∈ Submodule.span (Qb p) (Set.range g)) ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      ∀ l : X.F → ℤ_[p], IsHom p V l → ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν)

def ConjugationStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (f : GaloisSemidirectProductAtEveryPrime A), ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : GaloisSemidirectProductAtEveryPrime A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : GaloisSemidirectProductAtEveryPrime A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ SplitWeightOneHomsAtEveryPrime A V' ↔ w ∈ SplitWeightOneHomsAtEveryPrime A V) ∧ ∀ g, T'.IsSplitFormOfHom V' w' (φ g) ↔ T.IsSplitFormOfHom V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.HasOpenTowerGroup → T'.HasOpenTowerGroup)

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers

end

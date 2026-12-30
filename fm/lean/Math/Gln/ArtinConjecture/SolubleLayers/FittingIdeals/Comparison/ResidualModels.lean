import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ResidualRank
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LatticeAtGaussPoint

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

structure Small (X : Slice D) where
  R : Type
  [ring : CommRing R]
  [completeNoetherianLocal : CA.IsCNL R]
  [fin : Finite (ResidueField R)]
  [alg : Algebra R (Iwasawa X.Λbar D.Γ)]
  [loc : IsLocalHom (algebraMap R (Iwasawa X.Λbar D.Γ))]
  ρ : MatRep D.GK (ZMod p) R
  base_eq : ρ.base (Iwasawa X.Λbar D.Γ) = D.VΓ X.toSliceRing
  rep : ρ.IsRep R (pPlaces p)
  col : ∀ q : D.Probe, ρ q.φK *ᵥ Pi.single 0 1 = Pi.single 0 1
  row : ∀ q : D.Probe, Pi.single 0 1 ᵥ* ρ q.φK = Pi.single 0 1
  resid : ∀ g i j, ρ g i j - D.PermutationModuleBar R g i j ∈ maximalIdeal R

attribute [instance] Small.ring Small.completeNoetherianLocal Small.fin Small.alg Small.loc

variable {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}

def baseLayerConj (h : B' ≤ B) (g : D.GK) (x : B'.U.toSubgroup) : B.U.toSubgroup :=
  ⟨(g : 𝔾 p)⁻¹ * x * g, by simpa using B.conj_mem _ (D.setting_le_conjugationFixedField g⁻¹.2) _ (h x.2)⟩

variable (B) in
def incl (h : Q' ⊆ Q) (w : B.Places Q') : B.Places Q := (⟨w.1, h w.1.2⟩, w.2)

variable (Q Q') in
def pullMat (R : Type) [CommRing R] (h : B' ≤ B) (g : D.GK) : Matrix (B'.Places Q') (B.Places Q) R :=
  .of fun w' w => if w.1.1 = w'.1.1 ∧ w.2 = (B.toGal g)⁻¹ * Layer.res h w'.2 then 1 else 0

namespace Small

abbrev res (B : D.Layer) : MatRep B.U.toSubgroup (ZMod p) V.R := V.ρ.res (L := B.U.toSubgroup) B.le_K

variable (B Q) in
abbrev G (Z : Set (Place p)) (I0 I : Type) [Fintype I0] :=
  GlobalStrictModel (K := B.U) (V.res B) Z (fun w : B.Places Q => B.marked w.1 w.2) (fun w => V.ρ (B.lift w.2) *ᵥ Pi.single 0 1)
    (fun w => V.ρ (B.lift w.2)⁻¹ 0) I0 I

theorem fixed (h : B.Splits Q) : Fixed (K := B.U) (V.res B) (fun w : B.Places Q => B.marked w.1 w.2)
    (fun w => V.ρ (B.lift w.2) *ᵥ Pi.single 0 1) fun w => V.ρ (B.lift w.2)⁻¹ 0 := by
  have r : ∀ g, V.ρ g 0 = Pi.single 0 1 ᵥ* V.ρ g := fun g => (single_one_vecMul _ _).symm
  have e : ∀ w : B.Places Q, V.res B (inK _ (B.marked w.1 w.2).φ) = V.ρ (B.lift w.2 * w.1.1.φK * (B.lift w.2)⁻¹) := fun w => by
    rw [inK_of_mem (Layer.marked_isDeep (h.split _ w.1.2) _).isFrob.1]; rfl
  refine ⟨V.rep.res _, ⟨fun w => Layer.marked_isDeep (h.split _ w.1.2) _,
    fun w => Place.smul_mem_pPlaces.not.2 w.1.1.notMem_pPlaces, h.isReps.inj⟩, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [r, dotProduct_mulVec, vecMul_vecMul, ← map_mul]; simp
  · rw [e, mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul, ← mulVec_mulVec, V.col]
  · rw [e, r, vecMul_vecMul, ← map_mul, mul_assoc, inv_mul_cancel_left, map_mul, ← vecMul_vecMul, V.row]

def residualModelX (h : B.Splits Q) : V.G B Q (Layers.strict D none) (ZMod p) B.U.toSubgroup :=
  (V.fixed h).globalModelX (E := D.E) (B.le_K.trans D.K_le_E)

theorem _root_.ArtinSoluble.R.ModelComparison₂.le_side (B : D.Layer) (t : Bool) : B.U ≤ (D.side t).E := by
  cases t <;> exact B.le_K.trans D.K_le_E

def residualModelS (h : B.Splits Q) (t : Bool) : V.G B Q (Layers.strict D (some t)) Empty (Place p × Place p) :=
  (V.fixed h).globalModelS (le_side B t)

end Small

variable [X.Principal] {S M : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] [AddCommGroup M] [Module S M]

def AtGauss (W : Bundle (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) D.Probe D.GK) (j : Relabel D) (Z : Set (Place p)) (B : D.Layer)
    (Q : Finset D.Probe) : Prop := ∀ y : B.Places Q ⊕ B.Places Q → Iwasawa X.Λ D.Γ, j.un y ∈ W.lat Q 1 ↔
  algebraMap _ _ ∘ (X.reduction D.Γ).π ∘ y ∈ B.selmerBundle X.toSliceRing Q (⊥ : D.Pt X.toSliceRing).asIdeal.ResidueField Z

variable (X S) in
abbrev uS : S := algebraMap (Iwasawa X.Λ D.Γ) S (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u)

variable (X S) in
def liftBar (r : Iwasawa X.Λbar D.Γ) : S := algebraMap _ S (surjInv (X.reduction D.Γ).surj r)

theorem liftBar_smul (hM : ∀ x : M, uS X S • x = 0) (r) (x : M) :
    liftBar X S ((X.reduction D.Γ).π r) • x = algebraMap _ S r • x := by
  obtain ⟨c, hc⟩ := ((X.reduction D.Γ).ker (surjInv (X.reduction D.Γ).surj ((X.reduction D.Γ).π r) - r)).1
    (by rw [map_sub, surjInv_eq (X.reduction D.Γ).surj, sub_self])
  rw [← sub_eq_zero, ← sub_smul, liftBar, ← map_sub, hc, map_mul, mul_smul]; exact hM _

@[reducible] def modBar (hM : ∀ x : M, uS X S • x = 0) : Module (Iwasawa X.Λbar D.Γ) M :=
  letI := Module.compHom M (algebraMap (Iwasawa X.Λ D.Γ) S)
  letI : SMul (Iwasawa X.Λbar D.Γ) M := ⟨fun r x => liftBar X S r • x⟩
  Surjective.moduleLeft (X.reduction D.Γ).π (X.reduction D.Γ).surj (liftBar_smul hM)

namespace Small

@[reducible] def mod (hM : ∀ x : M, uS X S • x = 0) : Module V.R M :=
  letI := modBar hM
  Module.compHom M (algebraMap V.R (Iwasawa X.Λbar D.Γ))

theorem tower (hM : ∀ x : M, uS X S • x = 0) :
    letI := modBar hM; letI := V.mod hM; IsScalarTower V.R (Iwasawa X.Λbar D.Γ) M :=
  letI := modBar hM; letI := V.mod hM; .of_algebraMap_smul fun _ _ => rfl

variable (S)

def lift (r : V.R) : S := liftBar X S (algebraMap _ _ r)

variable {S} in
theorem mv_lift (hM : ∀ x : M, uS X S • x = 0) {a b : Type} [Fintype b] (A : Matrix a b V.R) (x : b → M) :
    mvec (A.map (V.lift S)) x = letI := V.mod hM; mvec A x := rfl

variable {ν I0 I κ I0' I' κ' : Type} [Fintype ν] [Fintype I0] [Fintype I0'] [Fintype κ]

@[simps] def mat3 (T : FunctorComplex V.R ν I0 I κ) : ThreeTermMatrixComplex (uS X S) I0 (Fin T.P.n) (Fin T.P.m ⊕ κ) :=
  ⟨T.D0.map (V.lift S), T.D1.map (V.lift S), fun hM x => letI := V.mod hM; T.D1_D0 x⟩

@[simps] def toMatrixComplexHom {T : FunctorComplex V.R ν I0 I κ} {T' : FunctorComplex V.R ν I0' I' κ'} (φ : T.Hom T') : (V.mat3 S T).Hom (V.mat3 S T') :=
  ⟨φ.φ0.map (V.lift S), φ.φ1.map (V.lift S), φ.φ2.map (V.lift S), fun hM x => letI := V.mod hM; φ.D0_φ0 x,
    fun hM x => letI := V.mod hM; φ.D1_φ1 x⟩

end Small

open Glue ArtinSoluble.Cech
variable {f : Fin 5 → Iwasawa X.Λ D.Γ}

variable (X f) in
abbrev Dat := Datum D.Probe D.GK (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) f

structure Fits (j : Relabel D) (Z : Set (Place p)) (B : D.Layer) (Q : Finset D.Probe) (a : Dat X f) : Prop where
  gauss : ∀ {Q}, B.Sufficient (⊥ : D.Pt X.toSliceRing) Q → AtGauss a.W j Z B Q
  N : a.N = B.sub
  sub : ∀ I, a.faceIndexUnion I ⊆ Q
  bottom : B.HasBottom X.n B
  splits : B.Splits Q
  red : ∀ I (y : D.Pt X.toSliceRing), (∀ t ∈ mon f I, (X.reduction D.Γ).π t ∉ y.asIdeal) → B.Sufficient y (a.faceIndexUnion I)

variable (S) in
structure Std (j : Relabel D) {Z I0 I} [Fintype I0] (G : V.G B Q Z I0 I) (a : Dat X f) extends
    Cmp (algebraMap _ S ∘ f) (V.mat3 S G.T) (fun F => Sum.elim (fun _ => False) fun w => w.1.1 ∈ a.faceIndexUnion F)
      (a.cube (.bar _ f S)) where
  N : a.N = B.sub
  sub : ∀ F, a.faceIndexUnion F ⊆ Q
  std1 : ∀ F x, B.toFin (a.faceIndexUnion F) (j.fn (M := OnFace (uS X S) (algebraMap _ S ∘ f) F) (Subtype.val (c1 F x))) =
    mvec ((G.C (incl B (sub F))).map (V.lift S)) x.1
  std2 : ∀ F y (w : B.Places Q), j.sgn (.inl w.1.1) • (show OnFace (uS X S) (algebraMap _ S ∘ f) F from
    (Subtype.val (c2 F y)) w.1.1 (j.pw (B.lift w.2) * j.shift (.inl w.1.1))) = y.1 (.inr w)

structure Reads {R b c Ω : Type} [CommRing R] [Fintype b] (k : Type) [AddCommGroup k] [Module R k] (A : Matrix c b R)
    (J : Matrix Ω b R) (null : (b → k) → Prop) (dom : Ω → Prop) (ok : (Ω → k) → Prop) : Prop where
  condition_apply_j : ∀ x : b → k, mvec A x = 0 → ok (mvec J x)
  surj : ∀ g, ok g → ∃ x : b → k, mvec A x = 0 ∧ ∀ ω, dom ω → mvec J x ω = g ω
  null_iff : ∀ x : b → k, mvec A x = 0 → (null x ↔ ∀ ω, dom ω → mvec J x ω = 0)

end ArtinSoluble.R.ModelComparison₂

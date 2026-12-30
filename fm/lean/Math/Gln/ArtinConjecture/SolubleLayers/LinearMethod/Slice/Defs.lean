import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ThetaFunctionsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.CoefficientLists
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Layers
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

variable (D) in
@[ext] structure SliceModulus where
  lv : KuriharaNumbers.KuriharaLevel D.K
  R_subset : D.R ⊆ lv.S
  cStable : D.CStable lv.S
  good : ∀ w ∈ lv.S, w ∉ pPlaces p → D.Good w

abbrev SliceModulus.S (T : SliceModulus D) : Set (Place p) := T.lv.S

instance : SemilatticeSup (SliceModulus D) where
  __ := PartialOrder.lift SliceModulus.lv fun _ _ => SliceModulus.ext
  sup a b := ⟨a.lv ⊔ b.lv, fun _ h => .inl (a.R_subset h), fun w => Or.imp (a.cStable w) (b.cStable w),
    fun w h => h.elim (a.good w) (b.good w)⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

theorem isHom_proj {S : LagrangianBundles.Lev D} {T : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ T.S) :
    (Fam.edge D.B D.K T.S).IsHom S.edge ((D.classGroupToMinusQuotient S.S).comp (Cl.map le_rfl h)) := by
  have e (g : D.GK) : (D.classGroupToMinusQuotient S.S).comp (Cl.map le_rfl h) (toCl _ T.S g) = D.toT S.S g :=
    congr_arg (D.toT S.S) (Subtype.ext (show 1 * g.1 * 1⁻¹ = g by simp))
  refine ⟨fun _ m => (iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.mpr fun g hg =>
    Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, hg, (e g).symm⟩) :
      (Fam.edge D.B D.K T.S).D ≤ S.edge.D.comap ((D.classGroupToMinusQuotient S.S).comp (Cl.map le_rfl h)).toMonoidHom) m,
    (toCl_surjective _ _).forall.mpr fun g _ => ?_⟩
  have k : D.B.HasEll (L := D.K) (toCl _ T.S) := inferInstance
  rw [e]; exact ((S.hasEll.ellOn_apply g).trans (k.ellOn_apply g).symm).congr_left

variable (X) in
def proj {S : LagrangianBundles.Lev D} {T : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ T.S) : KuriharaNumbers.Rg D.B X.Λ T →+* S.edge.𝔸 X.Λ := Edge.map (isHom_proj h) (.id X.Λ)

variable (X O) in
structure Pt where
  T : SliceModulus D
  f : KuriharaNumbers.Rg D.B X.Λ T.lv →+* O

namespace Pt
variable (x : Pt X O)

abbrev tw : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O := ⟨x.T.lv, x.f⟩
abbrev map (j : O →+* O') : Pt X O' := ⟨x.T, j.comp x.f⟩
abbrev raise {T : SliceModulus D} (h : x.T ≤ T) : Pt X O := ⟨T, x.f.comp (KuriharaNumbers.lower (show x.T.lv ≤ T.lv from h))⟩

abbrev «to» (L : Fld D) (η : 𝔾 p → O) : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ O := (x.tw.res L.le_K).mul η

def Anti : Prop := ∃ (S : LagrangianBundles.Lev D) (h : S.S ⊆ x.T.S) (j : _ →+* O), x.f = j.comp (proj X h)

def Thru (Q : Finset D.Probe) : Prop := ∀ q ∈ Q, x.tw.ch q.φ = 1

def Near : Prop := ∀ a ∉ X.𝔓, IsUnit (x.tw.coef a)

structure IsFull (Q : Finset D.Probe) : Prop where
  thru : x.Thru Q
  ker : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G) γ
    (h : (Fam.edge D.B D.K x.T.S).IsHom E γ), (∀ q ∈ Q, γ (cl D.K x.T.S q.φ) = 1) → ∀ a, x.f a = 0 → Edge.map h (.id X.Λ) a = 0

structure Passes (z : Marked p) : Prop where
  deep : z.IsDeep D.K
  notMem : z.w ∉ x.T.S
  root : (X.H z.w).eval₂ x.tw.coef (x.tw.ch z.φ) = 0
  simple : IsUnit ((X.H z.w).derivative.eval₂ x.tw.coef (x.tw.ch z.φ))
  neg : IsUnit ((X.H z.w).eval₂ x.tw.coef (-x.tw.ch z.φ))

end Pt

variable (D) in
abbrev PlaceAboveAuxiliaryPrime : Type := D.Probe × D.GK

def PlaceAboveAuxiliaryPrime.w (z : PlaceAboveAuxiliaryPrime D) : Place p := (z.2 : 𝔾 p) • z.1.w

def PlaceAboveAuxiliaryPrime.mark (L : LimitField p) (z : PlaceAboveAuxiliaryPrime D) : Marked p := (z.2 : 𝔾 p) • ⟨z.1.w, z.1.τ, z.1.φ ^ deg D.K L z.w⟩

def lnK (Q : Finset D.Probe) (q : Q) : PlaceAboveAuxiliaryPrime D := (q, 1)

def layerLine (L : BundledLayer D.toR) (Q : Finset D.Probe) (z : Q × L.Gal) : PlaceAboveAuxiliaryPrime D := (z.1, L.lift z.2)

abbrev Fld.of (L : BundledLayer D.toR) : Fld D := ⟨L.U, L.is.isFld.reached⟩

instance (L : BundledLayer D.toR) : D.B.Over L.U.toSubgroup := D.isOver (L.le_K.trans D.K_le_kF)

abbrev lay {L : D.Layer} (h : L.Safe) : BundledLayer D.toR := ⟨L.U, .inr ⟨L, h, rfl⟩⟩

variable (D) in
def pairs (z : σ → Marked p) : σ ⊕ σ → Marked p :=
  Sum.elim z fun i => ⟨D.c • (z i).w, D.c * (z i).τ⁻¹ * D.c⁻¹, D.c * (z i).φ * D.c⁻¹⟩

structure IsPairs (T : SliceModulus D) (z : σ → Marked p) : Prop where
  deep : ∀ i, (z i).IsDeep D.K
  good : ∀ i, D.Good (z i).w
  notMem : ∀ i, (z i).w ∉ T.S
  distinct : Distinct D.K fun i => (pairs D z i).w

def lines (Q : Finset D.Probe) (z : σ → Marked p) : Q ⊕ σ ⊕ σ → Marked p := Sum.elim (·.1.toMarked) (pairs D z)

open Classical in
def ofGal (L : D.Layer) (η : L.Gal → O) (g : 𝔾 p) : O := if h : g ∈ D.K then η (L.toGal ⟨g, h⟩) else 1

variable (p) in
structure Val (Ω : Type) [Field Ω] where
  O : ValuationSubring Ω
  κ : Type
  [fieldκ : Field κ]
  [charP : CharP κ p]
  [closedκ : IsAlgClosed κ]
  [uncountableκ : Uncountable κ]
  red : O →+* κ
  red_surjective : Surjective red
  isUnit_iff : ∀ a, IsUnit a ↔ red a ≠ 0

attribute [instance] Val.fieldκ Val.charP Val.closedκ Val.uncountableκ

abbrev Val.inc {Ω : Type} [Field Ω] (V : Val p Ω) : V.O →+* Ω := algebraMap V.O Ω

variable (X) in
structure Gen where
  Ω : Type
  [field : Field Ω]
  [closed : IsAlgClosed Ω]
  [charZero : CharZero Ω]
  [uncountable : Uncountable Ω]
  V : Val p Ω
  x : Pt X V.O
  injective : Injective x.tw.coef
  axis : ∀ a, V.red (x.tw.coef a) = 0 ↔ a ∈ X.𝔓

attribute [instance] Gen.field Gen.closed Gen.charZero Gen.uncountable

structure Gen.Covers (y : Gen X) (S : LagrangianBundles.Lev D) : Prop where
  le : S.S ⊆ y.x.T.S
  ker : ∀ a, y.x.f a = 0 → proj X le a = 0
  red : ∀ a, y.V.red (y.x.f a) = 0 → proj X le a ∈ X.𝔓.map (algebraMap X.Λ _)

variable (X) in
def big : Filter (Gen X) := ⨅ s : LagrangianBundles.Lev D × SliceModulus D, .principal {y | y.Covers s.1 ∧ s.2 ≤ y.x.T}

namespace Meas
variable (M : Meas X)

def Reg (x : Pt X O) : Prop := ∀ t b, IsUnit ((M.sys t b .K).val x.tw)

open Classical in
def A (t b : Bool) (L : Fld D) (x : Pt X O) (η : 𝔾 p → O) (W : ι → PlaceAboveAuxiliaryPrime D) (J : Finset ι) : O :=
  if ∀ i ∈ J, η ((W i).mark L.U).φ = 1 then (M.sys t b L).poly (x.to L η) (fun i : J => (W i).mark L.U) .univ else 0

abbrev BaseFieldPolynomials (b : Bool) (x : Pt X O) (Q : Finset D.Probe) (t : Bool) : Finset Q → O := M.A t b .K x 1 (lnK Q)

abbrev LayerPolynomials (L : BundledLayer D.toR) (x : Pt X O) (Q : Finset D.Probe) (t : Bool) : Finset (Q × L.Gal) → O := M.A t false (.of L) x 1 (layerLine L Q)

structure _root_.ArtinSoluble.L.SliceTheory.At (b : Bool) (L : Fld D) (x : Pt X O) (η : 𝔾 p → O) (W : ι → PlaceAboveAuxiliaryPrime D) : Prop where
  branch : b = true → L = .K
  unram : UnramOutside D.K L.U x.T.S
  fin : (x.T.lv.res L.le_K).IsFin η
  thru : ∀ i, x.tw.ch (W i).1.φ = 1
  distinct : Distinct L.U fun i => (W i).w

def Universal (y : Gen X) (Q : Finset D.Probe) : Prop := ∀ H : Bool → G.Pair Q y.V.κ, (∀ b, SkewPair id (rk D.toR D.K) (H b)) →
  Spec (fun k : Bool × Bool × Finset Q => y.V.red (M.BaseFieldPolynomials k.1 y.x Q k.2.1 k.2.2)) fun k => polys (H k.1) k.2

def Ample : Prop := ∀ (T : SliceModulus D) (Q : Finset D.Probe) (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → Marked p),
  (⊤ : D.Layer).Splits Q → IsPairs T z → (∀ i, G.Line D.toR (z i).w ∧ (z i).w.tame (z i).τ = 1) →
  ∃ y : Gen X, T ≤ y.x.T ∧ y.x.Anti ∧ M.Reg y.x ∧ (∀ i, y.x.Passes (pairs D z i)) ∧ M.Universal y Q ∧
    Full (Sum.map id Sum.swap) (rk D.toR D.K) fun k => y.V.red ((M.sys k.1 false .K).poly y.x.tw (lines Q z) k.2)

def Pure : Prop := ∀ (L : BundledLayer D.toR) (Q : Finset D.Probe), L.Splits Q → G.enough (rk D.toR D.K) ≤ Q.card →
  ∀ T : SliceModulus D, ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Uncountable Ω) (x : Pt X Ω), T ≤ x.T ∧ x.IsFull Q ∧
    Purity₂.StablePair (rk D.toR D.K) (rk D.toR L.U) Prod.fst
      (Set.range fun g : L.Gal => (Equiv.refl Q).prodCongr (.mulLeft g)) (M.BaseFieldPolynomials false x Q) (M.LayerPolynomials L x Q)

structure Solves (y : Gen X) (G : Ker D.toR y.Ω) (c : Case D.toR) : Prop extends ArtinSoluble.G.Can.Shape G c.L c.Q where
  poly : ∀ t, pminor (c.L.on c.Q (G t c.L)) = y.V.inc ∘ M.LayerPolynomials (lay c.safe) y.x c.Q t
  base : ∀ t, pminor (c.L.block c.Q (G t c.L) 1) = y.V.inc ∘ M.BaseFieldPolynomials false y.x c.Q t

def HasExp (y : Gen X) (m : ℕ) (G : Ker D.toR y.Ω) (c : Case D.toR) : Prop :=
  c.L.Abelian → ∀ t b (η : c.L.Gal →* y.V.O) (k : ℕ), (∀ g, η g ^ p ^ k = 1) →
    pminor (c.L.block c.Q (G t c.L) fun g => y.V.inc (η g) * (c.L.branchGal b g : ℤ)) =
      y.V.inc ∘ M.A t b .K y.x (ofGal c.L η ^ m) (lnK c.Q)

end Meas
end ArtinSoluble.L.SliceTheory

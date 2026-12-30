import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.Slice D} [X.Principal]

variable (X) in
def Forms.Drops {O : Type} [CommRing O] (F : Forms D O) (f : Iwasawa X.Λ D.Γ →+* O) : Prop :=
  ∀ {L : D.Layer} {Q Q' y} (h : Q ⊆ Q'), X.SafeAt L Q' y → ∃ c, (X.reduction D.Γ).π c ∉ y.asIdeal ∧
    ∀ t J, F.lay L Q' t (Finset.image (placesInclusion h) J) = f c * F.lay L Q t J

variable (X) in
structure Data where
  (K O κ : Type)
  [fieldK : Field K] [closed : IsAlgClosed K] [charZero : CharZero K] [ring : CommRing O] [fieldκ : Field κ]
  [algebra : Algebra (Iwasawa X.Λbar D.Γ) κ]
  o : X.O (⊥ : D.Pt X.toSliceRing) →+* O
  i : O →+* K
  ρ : O →+* κ
  o_inj : Injective o
  i_inj : Injective i
  inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)
  ρ_o : ∀ a, ρ (o (algebraMap _ _ a)) = algebraMap _ κ ((X.reduction D.Γ).π a)
  F : Forms D O
  drops : F.Drops X (o.comp (algebraMap _ _))
  residual : Residual X.toSliceRing X.n (F.map ρ)
  w : Lifts D O
  lam : ℤ_[p]ˣ
  lam_ne : lam ≠ -1
  solves : ∀ {L : D.Layer} {Q}, L.Safe → L.Splits Q → Solves L Q (F.map i) lam (w.map i)
  N : D.Layer → ℕ
  𝔸 : Set K
  rational : ∀ {L : D.Layer} {Q}, L.Safe → L.Splits Q → N L ≤ Q.card →
    Rational (Set.range fun a : Iwasawa X.Λ D.Γ => i (o (algebraMap _ _ a))) 𝔸 (w.map i L Q)

attribute [instance] Data.fieldK Data.closed Data.charZero Data.ring Data.fieldκ Data.algebra

variable (X) in
structure Bottom (B : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing) : Prop where
  isAnticyclotomic : B.IsAnticyclotomic₂
  clean : B.Clean X.n ∨ D.R ⊆ R.Cube.harmlessSet y
  suff : B.Sufficient y Q

variable (X) in
structure Case (L : D.Layer) (Q : Finset D.Probe) : Prop where
  safe : L.Safe
  splits : L.Splits Q
  suff : (⊤ : D.Layer).Sufficient (⊥ : D.Pt X.toSliceRing) Q

namespace Data
variable (C : Data X) (y : D.Pt X.toSliceRing)

abbrev wK : Lifts D C.K := C.w.map C.i
abbrev wκ : Lifts D C.κ := C.w.map C.ρ
def oy : X.O y →+* C.O := C.o.comp ((X.reduction D.Γ).spec bot_le).toRingHom
def f : X.O y →+* C.K := C.i.comp (C.oy y)
def loc : Localization.AtPrime y.asIdeal →ₐ[Iwasawa X.Λbar D.Γ] C.κ :=
  IsLocalization.liftAlgHom (M := y.asIdeal.primeCompl) (f := Algebra.ofId _ _) fun s =>
    ((map_ne_zero_iff _ C.inj).2 fun e : s.1 = 0 => s.2 (e ▸ y.asIdeal.zero_mem)).isUnit

end Data
end ArtinSoluble.L.LagrangianBundles

import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs

noncomputable section

namespace ArtinSoluble.R.Slice
open Iwasawa Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (X : Slice D)

open Classical in
def level (L : D.Layer) : Set (Place p) := if L.Clean X.n then pPlaces p else D.pR

theorem subset_level (L : D.Layer) : pPlaces p ⊆ X.level L := by
  unfold level; split_ifs
  exacts [subset_rfl, Set.subset_union_left]

theorem level_subset (L : D.Layer) : X.level L ⊆ D.pR := by
  unfold level; split_ifs
  exacts [Set.subset_union_left, subset_rfl]

variable [X.Principal]

abbrev twistO {U : LimitField p} (hU : U ≤ D.K) {S₁ S : Set (Place p)} [IsFiniteZpModule p (D.T S₁)] (h : S₁ ⊆ S)
    (x : PrimeSpectrum (Iwasawa X.Λbar (D.T S₁))) : Iwasawa X.Λ (Cl U.toSubgroup S) →+* X.O x :=
  (algebraMap (Iwasawa X.Λ (D.T S₁)) (X.O x)).comp (push X.Λ (D.toTorus hU h)).toRingHom

def DL (t : Bool) (L : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing) : Finset (L.Places Q) → X.O y :=
  (X.layerMeasureSystem t L).kurihara (X.level L) (fun z : L.Places Q => L.marked z.1 z.2) (X.twistO L.le_K (X.subset_level L) y)

structure SafeAt (L : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing) : Prop where
  safe : L.Safe
  splits : L.Splits Q
  inU : D.MemOpenSet y
  simple : ∀ q ∈ Q, D.Simple y q

structure Graphs where
  laws : X.Laws
  S₀ : Set (Place p)
  [zpFinite : IsFiniteZpModule p (D.T S₀)]
  large : D.IsLarge S₀
  cStable : D.CStable S₀
  M : Matrices X S₀ (algebraMap (Iwasawa X.Λ (D.T S₀)) (X.O (⊥ : PrimeSpectrum (Iwasawa X.Λbar (D.T S₀)))))
  lam_ne : M.lam ≠ -1

attribute [instance] Graphs.zpFinite

namespace Graphs

variable {X} (C : X.Graphs) (t : Bool) (L : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing)

theorem basePlaces_subset : D.pR ⊆ C.S₀ := Set.union_subset C.large.pPlaces_subset C.large.R_subset

abbrev toΓ : D.T C.S₀ →ₜ* D.Γ := D.TorusToGamma C.large.pPlaces_subset

abbrev 𝔬 : Type := X.O (⊥ : PrimeSpectrum (Iwasawa X.Λbar (D.T C.S₀)))

abbrev InflatedPointRing : Type := X.O (X.inflate C.toΓ y)

abbrev incl : C.InflatedPointRing y →+* C.𝔬 := ((X.reduction (D.T C.S₀)).spec bot_le).toRingHom

abbrev res : C.InflatedPointRing y →+* X.O y := X.pushO C.toΓ y

abbrev G : Matrix (L.Places Q) (L.Places Q) C.𝔬 := L.on Q (C.M.G t L)

def UniversalKuriharaNumbers : Finset (L.Places Q) → C.InflatedPointRing y :=
  (X.layerMeasureSystem t L).kurihara C.S₀ (fun z : L.Places Q => L.marked z.1 z.2) (X.twistO L.le_K subset_rfl _)

def eul : X.O y := X.twistO L.le_K (X.subset_level L) y ((X.layerMeasureSystem t L).eul (X.level L) (C.S₀ \ X.level L))

def 𝓛 : Submodule (X.O (⊥ : D.Pt X.toSliceRing)) (L.Places Q ⊕ L.Places Q → X.O (⊥ : D.Pt X.toSliceRing)) :=
  specialize (C.incl ⊥) (C.res ⊥) (graph ∅ (C.G t L Q))

structure IsVec (wT : (L.Places Q → L.Places Q ⊕ L.Places Q) → C.InflatedPointRing y)
    (w : (L.Places Q → L.Places Q ⊕ L.Places Q) → X.O y) : Prop where
  incl_wT : C.incl y ∘ wT = X.twistO L.le_K subset_rfl ⊥ (X.ΘL t L C.S₀) • pluckerVector₂ (frame ∅ (C.G t L Q))
  wT_select : ∀ J, wT (sel J) = C.UniversalKuriharaNumbers t L Q y J
  res_wT : C.res y ∘ wT = C.eul t L y • w
  w_select : ∀ J, w (sel J) = X.DL t L Q y J
  isLagr : IsLagrangianPlucker (fun z : L.Places Q => (z.1, L.cGal z.2)) w

end Graphs

def _root_.ArtinSoluble.R.Setting.Layer.placesEmb (L : D.Layer) {Q Q' : Finset D.Probe} (h : Q ⊆ Q') :
    L.Places Q ↪ L.Places Q' := (Subtype.impEmbedding _ _ h).prodMap (.refl _)

end ArtinSoluble.R.Slice

import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ResidueFieldCardinality
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Extension
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.PlaceAtInfinity
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevPoints

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval ResidueMapToConstants PlaceOverAlgebraicPoint

variable (p : ℕ) [Fact p.Prime]

def ChebSet (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) (σ : RatFuncZModGaloisGroup p) : Set (RatFuncZModClosure p) :=
  {α | ∃ m, ChebotarevFiniteFieldSplit.Orb p m α ∧ ∃ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - α) < 1 ∧
    ∀ z : L, (z : RatFuncZModClosure p) ∈ W → W.valuation (σ z - (z : RatFuncZModClosure p) ^ (p ^ m)) < 1}

theorem key (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) [FiniteDimensional (RatFunc (ZMod p)) L]
    [IsGalois (RatFunc (ZMod p)) L] (σ : RatFuncZModGaloisGroup p) (v : ValuationSubring (RatFunc (ZMod p)))
    (hv : v ≠ ⊤) (hXv : RatFunc.X ∈ v) (w : ValuationSubring L)
    (hw : w.comap (algebraMap (RatFunc (ZMod p)) L) = v)
    (hk : ∀ a, σ.restrictNormal L a ∈ w ↔ a ∈ w)
    (hf : ∀ a ∈ w, w.valuation (σ.restrictNormal L a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1) :
    ∃ α ∈ ChebSet p L σ, ∀ f : RatFunc (ZMod p), f ∈ v ↔ aeval α f.denom ≠ 0 := by
  obtain ⟨W, hmem, hsmall⟩ := ValuationSubringExtension.extend p L w
  have hcomap : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) = v := by
    rw [← hw]
    ext f
    show algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f ∈ W ↔ algebraMap (RatFunc (ZMod p)) L f ∈ w
    rw [hmem]
    rfl
  have hX : cX p ∈ W := by
    have : RatFunc.X ∈ W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) := hcomap ▸ hXv
    exact this
  obtain ⟨α, hαk, hα⟩ := exists_alpha p W hX (hcomap ▸ hv)
  obtain ⟨m, hO⟩ := FiniteFieldFrobeniusOrbit.orb_exists p hαk
  have hN : Nat.card (IsLocalRing.ResidueField v) = p ^ m := by
    rw [← hcomap]; exact ResidueFieldCardOnLine.card_res p W hαk hα hO
  refine ⟨α, ⟨m, hO, W, hα, fun z hz => ?_⟩, fun f => ?_⟩
  · have hzw : z ∈ w := (hmem z).mpr hz
    have h1 := hf z hzw
    rw [hN] at h1
    have hmem2 : σ.restrictNormal L z - z ^ (p ^ m) ∈ w :=
      w.sub_mem ((hk z).mpr hzw) (w.pow_mem hzw _)
    have h2 := (hsmall _ hmem2).mp h1
    have hc : ((σ.restrictNormal L z : L) : RatFuncZModClosure p) = σ (z : RatFuncZModClosure p) :=
      AlgEquiv.restrictNormal_commutes σ L z
    simpa [hc] using h2
  · rw [← hcomap]; exact comap_iff p W hαk hα f

theorem cheb_pts (hC : WeakChebotarevFunctionField) (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    [FiniteDimensional (RatFunc (ZMod p)) L] [IsGalois (RatFunc (ZMod p)) L] (σ : RatFuncZModGaloisGroup p) :
    (ChebSet p L σ).Infinite := by
  classical
  have hS := hC (ZMod p) (RatFunc (ZMod p)) L (ratFunc_isFunctionField p) inferInstance inferInstance
    (σ.restrictNormal L)
  set S := {v : ValuationSubring (RatFunc (ZMod p)) | v ≠ ⊤ ∧ ∃ w : ValuationSubring L,
      w.comap (algebraMap (RatFunc (ZMod p)) L) = v ∧
      (∀ a, σ.restrictNormal L a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation (σ.restrictNormal L a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1}
    with hSdef
  set T := {v ∈ S | RatFunc.X ∈ v}
  have hfin : {v : ValuationSubring (RatFunc (ZMod p)) | RatFunc.X ∉ v}.Finite :=
    Set.Subsingleton.finite (fun v hv v' hv' => PlaceAtInfinityUnique.inf_unique p v v' hv hv')
  have hT : T.Infinite := by
    refine (hS.sdiff hfin).mono ?_
    intro v hv
    exact ⟨hv.1, by simpa using hv.2⟩
  have hkey : ∀ v ∈ T, ∃ α ∈ ChebSet p L σ, ∀ f : RatFunc (ZMod p), f ∈ v ↔ aeval α f.denom ≠ 0 := by
    rintro v ⟨⟨hv, w, hw, hk, hf⟩, hX⟩
    exact key p L σ v hv hX w hw hk hf
  set g : ValuationSubring (RatFunc (ZMod p)) → RatFuncZModClosure p := fun v =>
    if h : v ∈ T then Classical.choose (hkey v h) else 0
  have hg : ∀ v (h : v ∈ T), g v ∈ ChebSet p L σ ∧
      ∀ f : RatFunc (ZMod p), f ∈ v ↔ aeval (g v) f.denom ≠ 0 := by
    intro v h
    simp only [g, dif_pos h]
    exact Classical.choose_spec (hkey v h)
  refine Set.infinite_of_injOn_mapsTo (f := g) (fun v hv v' hv' he => ?_)
    (fun v hv => (hg v hv).1) hT
  ext f
  rw [(hg v hv).2 f, (hg v' hv').2 f, he]

end ChebotarevPoints
end G
end PadicSections

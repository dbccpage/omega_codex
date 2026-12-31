import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothQuasiCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.SmoothPartLocallyConstant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.LocalSmoothQuasiCharacter
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
variable {K : Type} [Field K] [NumberField K] [Algebra E K] {S : Set (FinitePlaceType K)}
variable {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}

def fam (w : FinitePlaceType K) (x : w.adicCompletion K) (w' : FinitePlaceType K) : (w'.adicCompletion K)ˣ :=
  if e : w' = w then (if hx : x = 0 then 1 else e ▸ Units.mk0 x hx) else 1

omit [Algebra E K] in
theorem fam_self {w : FinitePlaceType K} {x : w.adicCompletion K} (hx : x ≠ 0) :
    (fam w x w : w.adicCompletion K) = x := by
  simp [fam, hx]

def ideleSupportedAt (w : FinitePlaceType K) (x : w.adicCompletion K) : (FiniteAdeles₆ K)ˣ :=
  ArtinAllFieldsLemmas.KatzArtinCriticality.glue {w} (fam w x)

omit [Algebra E K] in
theorem localIdele_apply_self₂ {w : FinitePlaceType K} {x : w.adicCompletion K} (hx : x ≠ 0) : (ideleSupportedAt w x).val w = x := by
  simp [ideleSupportedAt, ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, fam_self hx]

omit [Algebra E K] in
theorem localIdele_apply_ne {w w' : FinitePlaceType K} (x : w.adicCompletion K) (h : w' ≠ w) : (ideleSupportedAt w x).val w' = 1 := by
  simp [ideleSupportedAt, ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, h]

omit [Algebra E K] in
theorem smoothPartAt_eq_inv_smoothPart_idele {w : FinitePlaceType K} {x : w.adicCompletion K} (hx : x ≠ 0) :
    smoothCharacterAt ι S χ k w x = ArtinAllFieldsProofs.Z.inv ι (sm ι χ k (ideleSupportedAt w x)) :=
  ArtinAllFieldsLemmas.SmoothPartLocalNorm.smoothPartAt_eq_inv ι S χ k (localIdele_apply_self₂ hx) fun _ h => localIdele_apply_ne x h

theorem iota_smoothPartAt (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k)
    {w : FinitePlaceType K} {x : w.adicCompletion K} (hx : x ≠ 0) :
    ι (smoothCharacterAt ι S χ k w x) = sm ι χ k (ideleSupportedAt w x) := by
  rw [smoothPartAt_eq_inv_smoothPart_idele hx]
  exact ArtinAllFieldsLemmas.KatzTestFunctionSplitting.inv_spec (ArtinAllFieldsLemmas.KatzTestFunctionSplitting.smoothPart_range lev hc ha _)

omit [Algebra E K] in
theorem tendsto_localIdele_one (w : FinitePlaceType K) : Tendsto (ideleSupportedAt w) (𝓝 1) (𝓝 1) := by
  have h := ArtinAllFieldsLemmas.SmoothPartLocalNorm.tendsto_glue {w} (fun x : w.adicCompletion K => fam w x)
    (fun _ => 1) (l := 𝓝 1) (fun w' => ?_)
  · have e : ArtinAllFieldsLemmas.KatzArtinCriticality.glue {w} (fun w' : FinitePlaceType K => (1 : (w'.adicCompletion K)ˣ)) = 1 := by
      refine Units.ext (Subtype.ext (funext fun w' => ?_))
      show (ArtinAllFieldsLemmas.KatzArtinCriticality.glue {w} fun w' : FinitePlaceType K => (1 : (w'.adicCompletion K)ˣ)).val w' = (1 : (FiniteAdeles₆ K)ˣ).val w'
      rw [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, ArtinAllFieldsLemmas.KatzTestFunctionSplitting.one_apply']
      simp
    rw [e] at h
    exact h
  · by_cases e : w' = w
    · subst e
      refine tendsto_id.congr' ?_
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with x hx
      exact (fam_self hx).symm
    · simp [fam, e]

end ArtinAllFieldsLemmas.LocalSmoothQuasiCharacter

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.LocalSmoothQuasiCharacter in
theorem ArtinAllFieldsProofs.Z.B.smoothPartQuasiCharacter_holds : ArtinAllFieldsProofs.Z.B.SmoothPartQuasiCharacter := by
  unfold ArtinAllFieldsProofs.Z.B.SmoothPartQuasiCharacter
  intro p _ ι E _ _ ιE _ K _ _ _ S lev χ k hc hk w
  refine ⟨fun x y hx hy => ?_, fun x hx h => ?_, ?_⟩
  · refine ι.injective ?_
    rw [map_mul, iota_smoothPartAt lev hc hk.1 hx, iota_smoothPartAt lev hc hk.1 hy,
      iota_smoothPartAt lev hc hk.1 (mul_ne_zero hx hy), ← ArtinAllFieldsLemmas.KatzTestFunctionSplitting.smoothPart_mul₂]
    congr 1
    refine Units.ext (Subtype.ext (funext fun w' => ?_))
    show (ideleSupportedAt w (x * y)).val w' = (ideleSupportedAt w x * ideleSupportedAt w y).val w'
    rw [ArtinAllFieldsLemmas.KatzTestFunctionSplitting.mul_apply']
    by_cases e : w' = w
    · subst e; rw [localIdele_apply_self₂ hx, localIdele_apply_self₂ hy, localIdele_apply_self₂ (mul_ne_zero hx hy)]
    · rw [localIdele_apply_ne _ e, localIdele_apply_ne _ e, localIdele_apply_ne _ e, one_mul]
  · have := iota_smoothPartAt lev hc hk.1 (w := w) hx
    rw [h, map_zero] at this
    exact ArtinAllFieldsLemmas.KatzTestFunctionSplitting.smoothPart_ne_zero _ this.symm
  · filter_upwards [(tendsto_localIdele_one w).eventually (ArtinAllFieldsLemmas.KatzTestFunctionSplitting.smoothPart_near lev hc hk.1),
      isOpen_ne.mem_nhds one_ne_zero] with x h hx
    refine ι.injective ?_
    rw [map_one, iota_smoothPartAt lev hc hk.1 hx, h]

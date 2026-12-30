import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.CyclotomicMultiplier
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.FrameOfWeilLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.WeilLayersPureHodgeTate

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

open Filter Topology AnabelianReciprocityLaw ProPGrothendieck
open Eigenforms.Weights (Marked LayersAreDual surface_of_isProSurfaceGroup coefficients_of_fromCurves)

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem nonempty_marked (steps : WeightTheorems₂ p) (surface : MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ) {a b : Fin g → X.Δ} (hab : ProPGrothendieck.IsProPSurfaceGroup p a b)
    (coefficients : MonodromyTensorLemmas.E.B.LayerTraceIsCurveCoefficient p X.Δ.subtype X.proj) {μ : GaloisGroup K →* ℤ_[p]ˣ}
    (hμ : MotivicMarkedExtensions.T1.K.ActsOnSecondHomologyBy₃ μ X.Δ.subtype X.proj a b) (near : ∀ᶠ σ in 𝓝 1, μ σ = MeasureValuedCocycles.cy p K _ σ) :
    Nonempty (Marked p g X) := by
  obtain ⟨S, hS, ho, h1⟩ := eventually_nhds_iff.1 near
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  let R := U.toOpenSubgroup.comap X.proj X.continuous
  obtain ⟨k, _, _, _, j, π, hE, hj, hπ, restrict⟩ := MonodromyTensorLemmas.E.B.exists_layer_over_open_part (p := p) X.exact (.id X.Δ) continuous_id
    Function.injective_id R fun d => iff_of_true (Subgroup.ker_le_comap X.proj U.toSubgroup d.2) ⟨d, rfl⟩
  let M : CuspidalExtension.Mx (MeasureValuedCocycles.cy p k (AlgebraicClosure K)) g 0 X.Δ R :=
    { S := ⟨a, b, Fin.elim0, surface.1, (mul_one _).trans hab.2.1, fun D _ _ hD u v w h => by
        simpa [funext_iff] using hab.2.2 D hD u v ((mul_one _).symm.trans h)⟩
      j := ⟨j, hE.1⟩
      π := ⟨π, hE.2.2.1⟩
      inj := hE.2.1
      surj := hE.2.2.2.1
      ex := Subgroup.ext_iff.1 hE.2.2.2.2
      mark := fun e s hs => ⟨(·.elim0), fun l m _ _ => by
        have := hμ.2 e.1 s (fun y => (hj _).symm.trans <| (congrArg Subtype.val (hs y)).trans <|
          congrArg (e.1 * · * e.1⁻¹) (hj y)) l.toMonoidHom m.toMonoidHom l.continuous m.continuous
        rw [hS (X.proj e.1) (hU e.2), ← MotivicMarkedExtensions.cyclotomic_eq_of_algEquiv_apply_eq p k (π e) (X.proj e.1) (hπ e)] at this
        exact this⟩ }
  obtain ⟨κ, hκ, -⟩ := MotivicMarkedExtensions.T1.K.k_act hE
  refine ⟨{ k, R, M, j_apply := hj, π_apply := hπ, weights := fun ι => ⟨(κ ·), hκ, fun O l hl => ?_⟩ }⟩
  refine Submodule.span_mono ?_ <| (steps.layers k _ _ _ j π hE surface (restrict coefficients)).2.1 ι (MotivicMarkedExtensions.pairsOverEmbedding π ι)
    (κ.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _))) rfl (fun _ => hκ _) O l hl
  rintro ψ ⟨continuous, add, m, hm, near⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at near
  exact ⟨continuous, add, m, hm, near.mono fun z h hz => h ⟨z, hz⟩ rfl trivial⟩

theorem frame_of_fromCurves (steps : WeightTheorems₂ p) (duality : LayersAreDual p) (genus : 2 ≤ g)
    (hΔ : IsProSurfaceGroup p g X.Δ) (unmarked : X.cuspGroups = ∅)
    (layers : ∀ (Y : X.Level) (V : Y.Layer p), FromCurves V.ρ) : Frame p g X := by
  obtain ⟨pro, a, b, hab⟩ := surface_of_isProSurfaceGroup genus hΔ
  have surface : MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ := ⟨pro, g, a, b, hab⟩
  have coefficients := coefficients_of_fromCurves MotivicMarkedExtensions.ProPCurves.L.KC_holds duality hΔ unmarked layers
  obtain ⟨pure, weights, norms⟩ := steps.layers K _ _ _ _ _ X.exact surface coefficients
  have cyclotomic (a b : Fin g → X.Δ) (h : ProPGrothendieck.IsProPSurfaceGroup p a b) :=
    exists_cyclotomic (Y := ⟨X.Δ, g, a, b, pro, h⟩) (j := X.Δ.subtype) X.exact
      (α := (MulAut.conjNormal : X.E →* MulAut X.Δ)) (fun _ _ => rfl) steps pure weights
  obtain ⟨μ, hμ, near⟩ := cyclotomic a b hab
  exact {
    surface, weights, cyclotomic
    generators := ⟨a, b, hab⟩
    norms := norms _ fun _ _ => rfl
    marked := nonempty_marked steps surface hab coefficients hμ near }

variable (p) in
theorem weilIsFramed (weil : Galois.AbelianIffWeil) (curves : Step.AbelianFromCurves) (duality : LayersAreDual p)
    (steps : WeightTheorems₂ p) : WeilIsFramed p :=
  fun _ _ _ _ _ h => frame_of_fromCurves steps duality h.genus h.surface h.unmarked fun Y V =>
    curves _ _ _ _ ((weil _ _ _ (Galois.extend V.ρ)).1.2 (h.layers Y V))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

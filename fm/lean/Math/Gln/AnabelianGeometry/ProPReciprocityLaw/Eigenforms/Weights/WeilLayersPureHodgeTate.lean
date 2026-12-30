import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Frame
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.MatrixCoefficients
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Cyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Filter Topology AnabelianReciprocityLaw ProPGrothendieck

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem surface_of_isProSurfaceGroup {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] (hg : 2 ≤ g)
    (h : IsProSurfaceGroup p g P) :
    (∀ O : OpenSubgroup P, ∃ e, O.toSubgroup.index = p ^ e) ∧ ∃ a b : Fin g → P, ProPGrothendieck.IsProPSurfaceGroup p a b := by
  obtain ⟨pro, a, b, one, universal⟩ := h
  have word {G : Type} [Group G] (a b : Fin g → G) : surfaceWord a b ![] = ProPGrothendieck.rel a b := mul_one _
  refine ⟨fun O => ?_, a, b, hg, word a b ▸ one, fun Q _ _ hQ a b h => universal Q a b hQ ((word a b).trans h)⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (pro N)
  exact ((Nat.dvd_prime_pow Fact.out).1
    ((Subgroup.index_dvd_of_le (H := N.toSubgroup) (K := O.toSubgroup) hN).trans hn.dvd)).imp fun _ => And.right

theorem nonempty_marked (odd : p ≠ 2) (surface : MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ) {a b : Fin g → X.Δ} (hab : ProPGrothendieck.IsProPSurfaceGroup p a b)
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
  have coefficients := restrict coefficients
  exact ⟨{
    k, R, M
    j_apply := hj
    π_apply := hπ
    weights := MonodromyTensorLemmas.E.B.exists_conj_action_on_kernel₂ MonodromyTensorLemmas.z_t3 odd M surface coefficients }⟩

theorem frame_of_fromCurves (duality : LayersAreDual p) (odd : p ≠ 2) (genus : 2 ≤ g) (hΔ : IsProSurfaceGroup p g X.Δ)
    (unmarked : X.cuspGroups = ∅) (layers : ∀ (Y : X.Level) (V : Y.Layer p), FromCurves V.ρ) : Frame p g X := by
  obtain ⟨pro, a, b, hab⟩ := surface_of_isProSurfaceGroup genus hΔ
  have surface : MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ := ⟨pro, g, a, b, hab⟩
  have coefficients := coefficients_of_fromCurves MotivicMarkedExtensions.ProPCurves.L.KC_holds duality hΔ unmarked layers
  obtain ⟨pure, -⟩ := MonodromyTensorLemmas.E.B.z_ep p K _ _ _ _ _ odd X.exact (.inr surface)
    (MonodromyTensorLemmas.E.B.layerRootLemma1_holds p K _ _ _ _ _ odd X.exact (.inr surface) coefficients)
  have weights := MonodromyTensorLemmas.z_t3 p K _ _ _ _ _ odd X.exact surface coefficients
  have cyclotomic (a b : Fin g → X.Δ) (h : ProPGrothendieck.IsProPSurfaceGroup p a b) :=
    exists_cyclotomic (Y := ⟨X.Δ, g, a, b, odd, pro, h⟩) (j := X.Δ.subtype) X.exact
      (α := (MulAut.conjNormal : X.E →* MulAut X.Δ)) (fun _ _ => rfl) (MotivicMarkedExtensions.X.xa_of MeasureValuedCocycles.places_lemma_one_holds) pure weights
  obtain ⟨μ, hμ, near⟩ := cyclotomic a b hab
  exact {
    odd, surface, weights, cyclotomic
    generators := ⟨a, b, hab⟩
    norms := MonodromyTensorLemmas.A.characterNorm_of_normToRationals (MonodromyTensorLemmas.A.normToRationals_of MeasureValuedCocycles.places_lemma_one_holds) MonodromyTensorLemmas.E.B.layerRootLemma1_holds MonodromyTensorLemmas.E.B.z_ep p K _ _ _ _ _ odd X.exact surface
      coefficients _ fun _ _ => rfl
    marked := nonempty_marked odd surface hab coefficients hμ near }

variable (p) in
theorem weilIsFramed (weil : Galois.AbelianIffWeil) (curves : Step.AbelianFromCurves) (duality : LayersAreDual p) :
    WeilIsFramed p :=
  fun _ _ _ _ _ h => frame_of_fromCurves duality h.odd h.genus h.surface h.unmarked fun Y V =>
    curves _ _ _ _ ((weil _ _ _ (Galois.extend V.ρ)).1.2 (h.layers Y V))

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights

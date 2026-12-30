import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.MaximalCyclicOrbits
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part30
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part24.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part24.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part04
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part06
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part11
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart04.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.WeightsAndLocalLawStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

open ProPGrothendieck

variable (p : ℕ) [prime : Fact p.Prime]

variable {p} in
abbrev Surface.toClosedProPSurfaceGroup (Y : Surface p) : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p :=
  ⟨Y.Q, Y.g, Y.a, Y.b, prime.out.two_le, Y.pro, Y.presentation⟩

theorem weightTheorems : WeightTheorems₂ p where
  multiplier Y s hs :=
    (SO.H.exists_actsOnSecondHomologyBy_atEveryPrime (Y := Y.toClosedProPSurfaceGroup) (k := s) hs).imp fun _ h => ⟨hs, (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h⟩
  inertia Y E _ _ _ j κ r μ h hμ :=
    MotivicMarkedExtensions.X.eventually_eq_cyclotomicChar_pow_of_closed_atEveryPrime (Y := Y.toClosedProPSurfaceGroup) (j := j) (κ := κ)
      ⟨prime.out.two_le, fun U h _ => Y.pro ⟨U, h⟩, h.continuous_inclusion, h.injective, h.continuous, h.isOpen,
        MonoidHom.ext fun q => h.ker.ge ⟨q, rfl⟩, h.conj, .of_forall fun _ he => h.ker.le he,
        fun e he => ⟨0, by simpa using h.ker.le he⟩⟩ h.weights μ
      (.of_forall fun e => (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (hμ e).2)
  cyclotomic K Ω _ _ _ _ _ μ := MotivicMarkedExtensions.X.xa_of_atEveryPrime MeasureValuedCocycles.places_lemma_one_holds p K Ω μ prime.out.two_le
  layers K Ω Q E _ _ _ _ _ _ _ _ _ _ _ j π exact surface h := by
    have eigenvalues := MonodromyTensorLemmas.E.B.layerRootLemma1_holds_atEveryPrime
    have pure := MonodromyTensorLemmas.E.B.layerRootLemma2_of_atEveryPrime (MonodromyTensorLemmas.E.p2_of (MarkedExtensions₂.B.wk_of MarkedExtensions₂.L.weightsOnCurve_holds) MonodromyTensorLemmas.E.wp_holds) MotivicMarkedExtensions.T1.K.uniformApprox_holds_atEveryPrime
    have norms := MonodromyTensorLemmas.A.characterNorm_of_normToRationals_atEveryPrime (MonodromyTensorLemmas.A.normToRationals_of_atEveryPrime MeasureValuedCocycles.places_lemma_one_holds) eigenvalues pure
    have weights := MonodromyTensorLemmas.T.t3b_of_atEveryPrime norms MonodromyTensorLemmas.A.hs_holds_atEveryPrime MonodromyTensorLemmas.weightsGiveSimpleParts_holds_atEveryPrime (MonodromyTensorLemmas.H.e8_of_atEveryPrime MonodromyTensorLemmas.T.th_holds_atEveryPrime)
    have hp := prime.out.two_le
    exact ⟨(pure p K Ω Q E j π hp exact (.inr surface) (eigenvalues p K Ω Q E j π hp exact (.inr surface) h)).1,
      weights p K Ω Q E j π hp exact surface h, norms p K Ω Q E j π hp exact surface h⟩

theorem localLaw : LocalLaw p := by
  rintro Y E _ _ _ j κ r h ⟨U, hU⟩ node
  let Z : SurfaceActionWeightCriterion.AcAtEveryPrime Y.toClosedProPSurfaceGroup :=
    ⟨E, j, κ, r, ⟨h.continuous_inclusion, h.injective, h.continuous⟩, fun e q => ⟨h.conj e q, h.ker.ge ⟨q, rfl⟩⟩⟩
  have inner (e) (he : r e = 1) : ∃ q, κ e = MulAut.conj q := by
    obtain ⟨q, rfl⟩ := h.ker.le he
    exact ⟨q, MulEquiv.ext fun y => h.injective (by simp [h.conj])⟩
  have weightOne : MarkedSurfaceGroups.W1 p κ r Set.univ :=
    (MarkedSurfaceGroups.h1_holds_atEveryPrime p Y.toClosedProPSurfaceGroup Z ⊤
      ⟨isClosed_univ, le_top, MonoidHom.range_eq_map r ▸ h.isOpen, fun e _ => inner e⟩ (MarkedSurfaceGroups.closed_weights_of_weights_atEveryPrime h.weights)).1.2
      ⟨U, fun e _ he => (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (hU e he).2⟩
  exact MarkedSurfaceGroups.l0_of_atEveryPrime MarkedSurfaceGroups.h1_holds_atEveryPrime p Y.Q E j κ r prime.out.two_le h.continuous_inclusion h.injective h.continuous
    h.isOpen (MonoidHom.ext fun q => h.ker.ge ⟨q, rfl⟩) h.conj inner Y.g Y.a Y.b (fun U ho _ => Y.pro ⟨U, ho⟩)
    Y.presentation h.weights weightOne fun y hy => node y hy.1

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

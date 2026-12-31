import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
theorem not_scalarActionNearOne : A2' fun _ _ _ _ _ A₀ A _ _ _ => ¬ ScalarActionNearOne A₀ A := fun p _ Y S O h x y ch X A tg nc e Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd =>
  subdiscScalars_of_twistedCanonicalSystems subdiscAnalyticVanishing_holds (d4_of nonhyperellipticGenusSixCondition_holds d2p_holds) (f9_of subdiscAnalyticVanishing_holds b9_holds) twistedCanonical_holds p Y S O h x y ch X A tg nc e Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq
    (scalarOnFormsGeneral_of_existsOtherParameter nonhyperellipticGenusSixCondition_holds d2p_holds g3_holds (g6_of rowDerivativeAnalytic_holds d2p_holds) parameter_independence_holds p Y S O h x y ch X A tg nc e Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd) bd
theorem exists_curveDatum_of_inducesGroupMap {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {M' : IntermediateField (Qb p) X.Ω} {k' : ProPGrothendieck.Ge M' →* Y.Q}
    (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k') {θ : X.Ω ≃ₐ[Qb p] X.Ω} {ψ : Y₀.Q →* Y.Q} (c : Continuous ψ) (d : InducesGroupMap A₀.J (ψ ∘ A₀.π) θ k') :
    ∃ A₁ : Cu X Y.Q, A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ := by
  obtain ⟨J', a, -, mq⟩ := (co_holds p X Y.odd _ _ _ _ _ A₀.mp ⊤).1
  obtain rfl : J' = A₀.J := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  refine ⟨⟨_, _, _, _, mq _ ψ c.continuousOn fun a _ b _ => map_mul ψ a b⟩, ⟨rfl, rfl, rfl, rfl⟩, fun s m => ?_⟩
  obtain ⟨v, a, b⟩ := d s m
  obtain ⟨g1, g2⟩ := mk_pi J i (s := restrictScalarsAut₂ v) (u := v) fun _ => rfl
  exact ⟨_, g1, a, g2.trans b⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem surjectionGeometricOnHomology_of_onForms (uh0 : ProPGrothendieck.HyperbolicCurves.SurjectionGeometricOnForms) (h1c : ProPGrothendieck.HyperbolicCurves.H1c) : ProPGrothendieck.HyperbolicCurves.SurjectionGeometricOnHomology := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R hp G G' nh l12 mu cφ ij hR I
  obtain ⟨f, ⟨θ, ψ, e, r, z⟩, un⟩ := (hR _).1 (uh0 p Ω P Q M M' h h' φ R hp G G' nh l12 mu cφ ij hR I)
  refine (hR _).2 ⟨f, ⟨θ, ψ, e, r, ?_⟩, fun f' ⟨θ', ψ', e', r', z'⟩ => un f' ⟨θ', ψ', e', r', fun l a => ?_⟩⟩
  swap
  · convert zero_mem (HodgeTateWeightZeroPart p h ⊤) using 1
    funext x
    simp [z' l a]
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨⟨_, _, g₀, a₀, b₀, p₀, s₀, ⟨t₀⟩, -⟩, _, _, g, a, b, p₁, s₁, ⟨t⟩, g6⟩ := isProPSurfaceGroup_six_le_genus hp (X := X) G G' l12 mu cφ ij
  let Y₀ : ClosedProPSurfaceGroup p := { Q := P, g := g₀, a := a₀, b := b₀, odd := hp, pro := p₀, sf := s₀ }
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := p₁, sf := s₁ }
  obtain ⟨x, s⟩ := exists_Sy_top Y
  obtain ⟨A, J, i⟩ := exists_Cu_of_Gh hp (X := X) G'
  obtain ⟨A₀, J₀, i₀, nb⟩ : ∃ A₀ : Cu X Y₀.Q, A₀.J = X.PointwiseFixingSubgroup M ∧ InducesGroupMap A₀.J A₀.π .refl h ∧ NoBasePointOverMarkedValues A₀ (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ) := by
    obtain ⟨A₀, J₀, i₀⟩ := exists_Cu_of_Gh hp (X := X) G
    obtain ⟨A', c, d, e⟩ := exists_Cu_Nb_of_Uq (Y₀ := Y₀) (Y := Y) G' J i G J₀ i₀ (Uq_functionMap_of_injective mu cφ J₀ i₀ J i I ij)
    exact ⟨A', c.trans J₀, c ▸ d ▸ i₀, e⟩
  have q := Uq_functionMap_of_injective (Y₀ := Y₀) (Y := Y) mu cφ J₀ i₀ J i I ij
  have n := Nh_of_finrank_ne_two (Y := Y) A G' J i nh
  have K : ∀ {T}, A2' T → T p X Y₀ Y A₀ A (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ) _ x := fun H =>
    H p Y t ⊤ _ x s (fun _ _ _ => Iff.rfl) X A ⟨M', ∅, h', G', J, i⟩ (dualBasis_not_Cs (Y := Y) A G' J i) rfl Y₀ t₀ A₀ _ ⟨M, ∅, h, G, J₀, i₀⟩ (dualBasis_not_Cs A₀ G J₀ i₀) n g6 q
  have c := continuous_induced_map (X := X) (Y₀ := Y₀) (Y := Y) G G' e r
  obtain ⟨A₁, cm, im⟩ := exists_curveDatum_of_inducesGroupMap (Y₀ := Y₀) (Y := Y) (A₀ := A₀) J i (θ := θ) c (J₀ ▸ (th_geo (J₀ ▸ i₀) ψ θ).2 ⟨f, e, r⟩)
  have C : ∀ l : MetabelianPolynomialFunctions (Qb p) Q, (fun y : (⊤ : Subgroup P) => ((φ y l - l.1 (ψ y) : Qb p) : ℂ_[p])) =
      fun y => (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ (fun y => (l.1 y : ℂ_[p])) - (fun y => (l.1 y : ℂ_[p])) ∘ ψ) y.1 := fun l => funext fun y => by
    rw [constantExtensionFunctionMap_coe]
    exact map_sub (algebraMap (Qb p) ℂ_[p]) _ _
  have key := K h1c (Ub2_functionMap mu cφ J₀ i₀ J i I) nb (K not_scalarActionNearOne) ψ A₁ θ cm im fun l o => by
    have z1 := d1_lin (-1) (Zc_comp_continuous_mulHom ψ c o) (q.1 l o).1
    simp only [neg_smul, one_smul, neg_add_eq_sub] at z1
    refine (j_P.2.2.2.2.2.2.2.2.2.2.2.2.1 p X hp _ _ _ _ _ A₀.mp X M ∅ h _ G i₀ ⊤ _ z1).1 ?_
    change (fun y : (⊤ : Subgroup P) => (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ l - l ∘ ψ) y) ∈ HodgeTateWeightZeroPart p h ⊤
    obtain ⟨d, d1, -, d3⟩ := exists_dual_basis_additive s
    rw [show l = ∑ k, l (x k) • fun y => ((d k).1 y : ℂ_[p]) from funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d3 l o y, mul_comm]]
    convert Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => Submodule.smul_mem _ (l (x k)) (C _ ▸ z _ (d1 k)) using 1
    funext y
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Function.comp, smul_sub, Finset.sum_sub_distrib]
  exact fun l a y => (algebraMap (Qb p) ℂ_[p]).injective ((congrFun (constantExtensionFunctionMap_coe (Y₀ := Y₀) (Y := Y) φ l) y).symm.trans (congrFun (key _ (Zc_of_continuous_additive (Po_continuous l) a)) y))
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.MapOnFunctions
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isomorphismOnHomologyOfScalar_of_surjectionOnForms (nsp : NS') (uj4 : SurjectionOnFormsOfNormalizedRows) (u1c : U1c) : IsomorphismOnHomologyOfScalar := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R hp G G' nh l12 mu c ij hR F i o
  obtain ⟨f, ⟨θ, ψ, e, r, z⟩, un⟩ := (hR _).1 (uj4 p Ω P Q M M' h h' φ R hp G G' nh l12 mu c ij hR F (.inr o) i)
  refine (hR _).2 ⟨f, ⟨θ, ψ, e, r, ?_⟩, fun f' ⟨θ', ψ', e', r', z'⟩ => un f' ⟨θ', ψ', e', r', fun l a => ?_⟩⟩
  swap
  · convert zero_mem (HodgeTateWeightZeroPart p h ⊤) using 1
    funext x
    simp [z' l a]
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨⟨_, _, g₀, a₀, b₀, p₀, s₀, -⟩, _, _, g, a, b, p₁, s₁, ⟨st⟩, g6⟩ := isProPSurfaceGroup_six_le_genus hp (X := X) G G' l12 mu c ij
  let Y₀ : ClosedProPSurfaceGroup p := { Q := P, g := g₀, a := a₀, b := b₀, odd := hp, pro := p₀, sf := s₀ }
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := p₁, sf := s₁ }
  obtain ⟨A₀, J₀, i₀⟩ := exists_Cu_of_Gh hp (X := X) G
  obtain ⟨A, J, i₁⟩ := exists_Cu_of_Gh hp (X := X) G'
  obtain ⟨x, s⟩ := exists_Sy_top Y
  obtain ⟨u, q, b, hu⟩ : ∃ u, IsInjectiveLinearOnHoms A₀ A u ∧ LiftsToCocyclesOverFiniteSet A₀ A u ∧ ∀ l : MetabelianPolynomialFunctions (Qb p) Q, Ad' l → u (fun y => l.1 y) = fun y => (φ y l : ℂ_[p]) := 
    ⟨constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ, Uq_functionMap_of_injective (Y₀ := Y₀) (Y := Y) mu c J₀ i₀ J i₁ i ij, Ub2_functionMap (Y₀ := Y₀) (Y := Y) mu c J₀ i₀ J i₁ i, fun l _ => constantExtensionFunctionMap_coe (Y₀ := Y₀) (Y := Y) φ l⟩
  exact additive_eq_apply_of_sub_mem_Fz (X := X) (Y₀ := Y₀) (Y := Y) nsp u1c st G G' J₀ i₀ J i₁ s (Nh_of_finrank_ne_two (Y := Y) A G' J i₁ nh) g6 q b
    (F.imp_right fun w => ⟨w.1, Do_of_cyclotomic_equivariant (Y := Y) A G' J i₁ st w.2⟩) (fun y => φ y) hu o f θ ψ e r z
end ProPGrothendieck.HyperbolicCurves

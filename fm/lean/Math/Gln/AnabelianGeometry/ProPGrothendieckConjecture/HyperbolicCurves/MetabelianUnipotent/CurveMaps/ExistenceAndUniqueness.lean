import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.MapOnFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.DeterminedByForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem surjectionOnFormsOfNormalizedRows_reduction (nsp : ProPGrothendieck.HyperbolicCurves.NS') (u4c : ProPGrothendieck.HyperbolicCurves.U4c) : ProPGrothendieck.HyperbolicCurves.SurjectionOnFormsOfNormalizedRows := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' φ R hp G G' nh l12 mu cφ ij hR F O I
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
  obtain ⟨ψ, A₁, θ, cm, im, z⟩ := K u4c (O.imp_right fun o => basePointFree_of_surjective_on_homs G J₀ i₀ (constantExtensionFunctionMap_surjective_on_homs o)) (Ub2_functionMap mu cφ J₀ i₀ J i I) nb fun bd =>
    K nsp (F.elim (fun f => K f bd) fun f => K f.1 (Do_of_cyclotomic_equivariant (Y := Y) A G' J i t f.2) bd) bd
  obtain ⟨f, e, r⟩ := (th_geo (k' := h') (J₀ ▸ i₀) ψ θ).1 fun σ m => by
    obtain ⟨σ', m', c, d⟩ := im σ (cm.2.2.1.ge (J₀.ge m))
    obtain ⟨v, c', d'⟩ := i σ' m'
    exact ⟨v, fun y => (c y).trans (congrArg θ (c' y)), d'.trans (d.trans (congrFun cm.2.2.2 σ))⟩
  have B : ∀ ψ : P →* Q, Continuous ψ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ((fun y : (⊤ : Subgroup P) => (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ l - l ∘ ψ) y) ∈ HodgeTateWeightZeroPart p h ⊤ ↔ A₀.bz 1 (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ l - l ∘ ψ) = 0) ∧
      (A₀.bz 1 (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ l - l ∘ ψ) = 0 → A₀.bz 1 (l ∘ ψ) = A₀.bz 1 (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ l)) := fun ψ c l z => by
    have z1 := d1_lin (-1) (Zc_comp_continuous_mulHom ψ c z) (q.1 l z).1
    have z2 := ((co_holds p X hp _ _ _ _ _ A₀.mp ⊤).2 1 _ (Zc_comp_continuous_mulHom ψ c z)).2.1 (-1) _ (q.1 l z).1
    simp only [neg_smul, one_smul, neg_add_eq_sub] at z1 z2
    exact ⟨j_P.2.2.2.2.2.2.2.2.2.2.2.2.1 p X hp _ _ _ _ _ A₀.mp X M ∅ h _ G i₀ ⊤ _ z1, fun o => (sub_eq_zero.1 (z2.symm.trans o)).symm⟩
  have C : ∀ (ψ : P →* Q) (l : MetabelianPolynomialFunctions (Qb p) Q), (fun y : (⊤ : Subgroup P) => ((φ y l - l.1 (ψ y) : Qb p) : ℂ_[p])) =
      fun y => (constantExtensionFunctionMap (Y₀ := Y₀) (Y := Y) φ (fun y => (l.1 y : ℂ_[p])) - (fun y => (l.1 y : ℂ_[p])) ∘ ψ) y.1 := fun ψ l => funext fun y => by
    rw [constantExtensionFunctionMap_coe]
    exact map_sub (algebraMap (Qb p) ℂ_[p]) _ _
  have c := continuous_induced_map (Y₀ := Y₀) (Y := Y) G G' e r
  refine (hR _).2 ⟨f, ⟨θ, ψ, e, r, fun l d => C ψ l ▸ (B ψ c _ (Zc_of_continuous_additive (Po_continuous l) d)).1.2 (z _ (Zc_of_continuous_additive (Po_continuous l) d))⟩, fun f' ⟨θ', ψ', e', r', z'⟩ => ?_⟩
  have c' := continuous_induced_map (X := X) (Y₀ := Y₀) (Y := Y) G G' e' r'
  refine curve_map_eq_of_forms_action_eq G G' J₀ i₀ J i e' r' n q e r (fun l o => (B ψ' c' l o).2 ((B ψ' c' l o).1.1 ?_)) fun l o => (B ψ c l o).2 (z l o)
  obtain ⟨d, d1, -, d3⟩ := exists_dual_basis_additive s
  rw [show l = ∑ k, l (x k) • fun y => ((d k).1 y : ℂ_[p]) from funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d3 l o y, mul_comm]]
  convert Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => Submodule.smul_mem _ (l (x k)) (C ψ' _ ▸ z' _ (d1 k)) using 1
  funext y
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Function.comp, smul_sub, Finset.sum_sub_distrib]
end ProPGrothendieck.HyperbolicCurves

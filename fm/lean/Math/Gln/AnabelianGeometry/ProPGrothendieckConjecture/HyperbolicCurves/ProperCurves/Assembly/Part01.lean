import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CommutingModuloNormal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
theorem automorphismSubgroupStatement_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.AutomorphismSubgroupStatement := by
  intro p _ X hp Q _ _ _ _ _ _ A tg ⟨_, _, _, _, na⟩ N hN
  have ga := (hB.2.2.2.2.2.2.1 p X hp Q A tg).2.2.1
  obtain ⟨M, C, k, G, hJ, I⟩ := tg
  obtain ⟨_, _, -, h⟩ := decompositionGroups_statement_holds p X hp M C Q k G ⟨_, _, na⟩
  obtain ⟨V, L, Y, k', q, -, lv, -⟩ := h ⊤
  obtain ⟨O', hO⟩ := mem_range_conj_of_near_one G ⟨V, L, Y, k', q, lv⟩
  obtain ⟨O, le, ch⟩ := (ga O').2.1
  have g : ∀ n ∈ N, ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (n ∘ k) k := fun n m => by
    obtain ⟨θ, h⟩ := (hN n m).2 ⟨A.t, A.B, A.J, n ∘ A.π, A.mp.rc, A.mp.ft, A.mp.ne, fun s a s' b => (congrArg n (A.mp.mul s a s' b)).trans (map_mul n _ _),
      fun U => A.mp.con (U.comap n.toMonoidHom (hN n m).1), fun W v s a e => (congrArg n (A.mp.ur W v s a e)).trans (map_one n)⟩ ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨θ, fun u => ?_⟩
    have a : (algEquivMulEquivFixing X M u.1).1 ∈ A.J := hJ.ge (algEquivMulEquivFixing X M u.1).2
    obtain ⟨s, b, s1, s2⟩ := h _ a
    obtain ⟨u0, u1, u2⟩ := I _ a
    obtain ⟨v, v1, v2⟩ := I s b
    obtain rfl : u = u0 := geometric_group_ext u1
    exact ⟨v, fun z => (s1 z).trans (congrArg θ (v1 z)), v2.trans (s2.trans (congrArg n u2.symm))⟩
  have : Finite (Q ⧸ O.toSubgroup) := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have : Finite (N ⧸ MulAut.conj.range.subgroupOf N) := Finite.of_injective (fun c (b : Q ⧸ O.toSubgroup) => ((c.out.1 b.out : Q) : Q ⧸ O.toSubgroup)) fun c c' e => by
    rw [← c.out_eq', ← c'.out_eq']
    refine QuotientGroup.eq.2 ?_
    have m := (c.out⁻¹ * c'.out).2
    obtain ⟨θ, a⟩ := g _ m
    obtain ⟨θ', b⟩ := g _ (N.inv_mem m)
    refine hO _ θ θ' (fun u => le ?_) a b
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup u
    have h1 := (ch _ (hN _ (c.out⁻¹).2).1 _).2 (QuotientGroup.eq.1 (congrFun e u))
    have h2 := (ch _ (hN _ m).1 _).2 o.2
    rw [ho] at h1
    have := O.toSubgroup.mul_mem (O.toSubgroup.mul_mem o.2 h1) (O.toSubgroup.inv_mem h2)
    simpa [mul_assoc] using this
  exact Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.HyperbolicCurves

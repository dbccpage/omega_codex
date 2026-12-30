import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.MagnusHomomorphismBound
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
noncomputable section

theorem nrm_lattice {A K : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Field K] (ι : A →+* K)
    (hι : Function.Injective ι) {R : ℕ} (a : Fin R → K) :
    ∃ (m : ℕ) (e : Fin m → K) (c : Fin m → Fin R → A), (∀ r, a r = ∑ i, ι (c i r) * e i) ∧
      ∀ z : Fin m → A, ∑ i, ι (z i) * e i = 0 → ∀ i, z i = 0 := by
  letI : Algebra A K := ι.toAlgebra
  have hs : ∀ (r : A) (x : K), r • x = ι r * x := fun _ _ => rfl
  have : Module.IsTorsionFree A K := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [hs, mul_eq_zero] at h
    exact h.imp_left fun h => hι (h.trans (map_zero ι).symm)
  let S : Submodule A K := Submodule.span A (Set.range a)
  have : Module.Finite A S := Module.Finite.span_of_finite A (Set.finite_range a)
  let B := Module.finBasis A S
  refine ⟨_, fun i => B i, fun i r => B.repr ⟨a r, Submodule.subset_span ⟨r, rfl⟩⟩ i, fun r => ?_, fun z hz => ?_⟩
  · have h := congrArg Subtype.val (B.sum_repr ⟨a r, Submodule.subset_span ⟨r, rfl⟩⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  · refine Fintype.linearIndependent_iff.1 B.linearIndependent z (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact hz

variable (p : ℕ) [Fact p.Prime]

theorem nrm_expand (hMAG : SenOperatorOnFunctions.MagnusExpansion p) {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hP : ProP p V) (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ)
    (g : V → ℂ_[p]) (hgc : Continuous g) (hg : ∀ u v, g (u * v) = g u + g v) (v : V) :
    g v = ∑ r, g (b r : V) * padicIntToComplexPadic p (μ v [r]) := by
  have h := norm_additive_le_mul_of_generators p hMAG hP hb hμ (fun v => g v - ∑ r, g (b r : V) * padicIntToComplexPadic p (μ v [r]))
    (hgc.sub (continuous_finsetSum _ fun r _ =>
      continuous_const.mul ((AbsoluteGrothendieck.TruncatedMagnusSeries.Top.continuous_padicIntToComplexPadic p).comp (hμ.1 [r]))))
    (fun u v => by
      simp only [hg, nrm_mu_add p hμ, padicIntToComplexPadic_add, mul_add, Finset.sum_add_distrib]
      ring) le_rfl zero_le_one
    (fun r => by
      rw [Finset.sum_eq_single r (fun r' _ h => by simp [hμ.2.2.2, wordSeriesOnePlusX, h]) (by simp)]
      simp [hμ.2.2.2, wordSeriesOnePlusX]) v (fun r => PadicInt.norm_le_one _)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

theorem nrm_small_of (hMAG : SenOperatorOnFunctions.MagnusExpansion p) : HomSmallOnLevel p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hVo φ hφ hk
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨hP, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  obtain ⟨m, e, c, hc, hli⟩ := nrm_lattice (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (fun x y h => by
    have h1 := norm_padicIntToComplexPadic p (x - y)
    rw [show padicIntToComplexPadic p (x - y) = 0 from (map_sub _ x y).trans (sub_eq_zero.2 h), norm_zero] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)) fun r => φ (b r : V)
  let l : Fin m → F → ℤ_[p] := fun i y => ∑ r, c i r * nrm_ext p V μ r y
  have hl : ∀ i, IsHom p V (l i) := fun i =>
    ⟨continuousOn_finsetSum _ fun r _ => continuousOn_const.mul (nrm_ext_hom p V hμ r).1,
      fun x hx y hy => by
        simp only [l, fun r => (nrm_ext_hom p V hμ r).2 x hx y hy, mul_add, Finset.sum_add_distrib]⟩
  have hφl : ∀ v : V, φ v = ∑ i, (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l i v) * e i := fun v => by
    rw [nrm_expand p hMAG hP hb hμ φ hφ.1 hφ.2 v]
    simp only [hc, l, nrm_ext_val, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  have hK : 0 ≤ ∑ i, ‖e i‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  refine ⟨∑ i, ‖e i‖, hK, fun k v hv => ?_⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hv' : ∀ i, ‖l i v‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := fun i => by
    have h := hv _ (hl i) fun r hr => hli (fun i => l i r) ((hφl r).symm.trans (hk r hr)) i
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 h)
    rw [zpow_neg, zpow_natCast] at h2
    rw [Real.rpow_neg hp0, Real.rpow_natCast]
    exact h2
  rw [hφl v, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((norm_padicIntToComplexPadic p _).le.trans (hv' i)) (norm_nonneg _)

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ProfiniteLimits

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem twoCocycle_coboundary_of_coboundary_on_openNormal {G C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NormedField C] [CharZero C] (N : Subgroup G) [N.Normal] (o : IsOpen (N : Set G))
    (f : G → G → C) (cf : Continuous f.uncurry) (hf : ∀ u v w, f u v + f (u * v) w = f v w + f u (v * w)) (d : G → C) (cd : ContinuousOn d N)
    (hd : ∀ u ∈ N, ∀ v ∈ N, d (u * v) = d u + d v + f u v) : ∃ e : G → C, Continuous e ∧ ∀ u v, e (u * v) = e u + e v + f u v := by
  have := N.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  let _ := Fintype.ofFinite (G ⧸ N)
  let r : G → G := fun u => (u : G ⧸ N).out
  have cr : Continuous r := continuous_of_discreteTopology.comp QuotientGroup.continuous_mk
  have mr : ∀ u, u / r u ∈ N := fun u => QuotientGroup.eq_iff_div_mem.1 (Quotient.out_eq _).symm
  let E : G → C := fun u => d (u / r u) + f (u / r u) (r u)
  have cE : Continuous E := (cd.comp_continuous (continuous_id.div' cr) mr).add (cf.comp ((continuous_id.div' cr).prodMk cr))
  have hE : ∀ n ∈ N, ∀ v, E (n * v) = d n + E v + f n v := fun n m v => by
    have : r (n * v) = r v := congrArg Quotient.out (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 m, one_mul])
    have k := hf n (v / r v) (r v)
    simp only [E]
    rw [this, mul_div_assoc, hd _ m _ (mr v)]
    rw [div_mul_cancel] at k
    linear_combination k
  let h : G → G → C := fun u v => E (u * v) - E u - f u v
  have hh : ∀ u v, h u v = h (r u) v := fun u v => by
    have k := hf (u / r u) (r u) v
    have a := hE _ (mr u) (r u)
    have b := hE _ (mr u) (r u * v)
    rw [← mul_assoc] at b
    rw [div_mul_cancel] at k a b
    simp only [h]
    linear_combination b - a - k
  have n0 : (Fintype.card (G ⧸ N) : C) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun v => (∑ q : G ⧸ N, h q.out v) / Fintype.card (G ⧸ N), (continuous_finsetSum _ fun q _ =>
    ((cE.comp (continuous_const.mul continuous_id)).sub continuous_const).sub (cf.comp (continuous_const.prodMk continuous_id))).div_const _, fun v w => ?_⟩
  have : ∑ q : G ⧸ N, h q.out (v * w) = ∑ q : G ⧸ N, (h q.out v + h (q * v).out w + f v w) := Finset.sum_congr rfl fun q _ => by
    rw [show (q * v).out = r (q.out * v) by simp [r], ← hh]
    have k := hf q.out v w
    simp only [h, mul_assoc]
    linear_combination k
  beta_reduce
  rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, show ∑ q : G ⧸ N, h (q * v).out w = _ from Equiv.sum_comp (Equiv.mulRight (v : G ⧸ N)) fun q => h q.out w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p}
theorem actsOnSecondHomologyBy_cyclotomicCharacter (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) {s : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) : AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (X.χ s) := by
  obtain ⟨M, C, k, g, hJ, id⟩ := tg
  have := g.1.2.2.2.1
  obtain ⟨ι, hι, -, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  replace hι : ∀ u x, ι u x = u.1 x := hι
  have iJ : ∀ u, ι u ∈ A.J := fun u => hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => (hι u x).trans (u.1.commutes ⟨x, hx⟩)
  have up : ∀ s ∈ A.J, ∃ u, ι u = s ∧ k u = A.π s := fun s hs => (id s hs).imp fun u h => ⟨AlgEquiv.ext fun x => (hι u x).trans (h.1 x).symm, h.2⟩
  have pk : ∀ u, A.π (ι u) = k u := fun u => by
    obtain ⟨v, hv, ev⟩ := up _ (iJ u)
    rw [← ev, show v = u from Subtype.ext (AlgEquiv.ext fun x => by rw [← hι, ← hι, hv])]
  have kr : k.ker = MaxProPUnramifiedKernel M ∅ p := le_antisymm (g.2.2.2.trans_le (sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V v _ => hU.2.2.2 V v fun h => h⟩)) fun u hu =>
    MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.1 hu (N.toSubgroup.comap k) ⟨inferInstance, N.isOpen.preimage g.2.1,
      (N.toSubgroup.index_comap_of_surjective g.2.2.1).symm ▸ Y.pro N.toOpenSubgroup, fun V v _ t ht => by
        replace v := Pl_Qb_iff_Pl_padic.1 v
        have : k t = 1 := by_contra fun n => nc V ⟨v, ι t, iJ t, smul_valuationSubring_eq_iff₂.2 fun y => by rw [hι]; exact ((inertia_iff_decomposition v t.1).1 ht y).symm, pk t ▸ n⟩
        simp [Subgroup.mem_comap, this]⟩)
  have cv : Cv M ∅ := ⟨g.1.1, g.1.2.1, g.1.2.2.1, this, Set.finite_empty⟩
  have hq : IsStableUnramifiedProPQuotient M ∅ p k := ⟨g.2.1, g.2.2.1, kr.ge, kr ▸ normal_map_Nu M ∅ p⟩
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  let c := constantsRingEquiv X (Qb p)
  obtain ⟨⟨T, e, r1, r2⟩, -⟩ := br1_holds p (Qb p) X.Ω Y.Q M ∅ Y.g Y.a Y.b k Y.odd cv Y.sf hq
  have fu := (gk_holds p (Qb p) X.Ω Y.Q M ∅ Y.g Y.a Y.b k Y.odd cv Y.sf hq ⟨c.symm.toRingHom⟩ T e ⟨r1, r2⟩).2 kr
  have q1 : ∀ w, w ∈ Set.range e.toRingHom ↔ ∀ g ∈ A.J, A.π g = 1 → g w = w := fun w => (r1 w).trans ⟨fun h g m o => by
    obtain ⟨u, rfl, b⟩ := up g m
    rw [hι]; exact h u (b.trans o), fun h u m => by rw [← hι]; exact h _ (iJ u) ((pk u).trans m)⟩
  have q2 : ∀ g ∈ A.J, ∀ z, e (T.af (A.π g) z) = g (e z) := fun g m z => by
    obtain ⟨u, rfl, b⟩ := up g m
    rw [← b, r2, hι]
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_stable e.toRingHom s.toRingEquiv fun w => by
    rw [q1, q1]
    refine ⟨fun h g m o => s.injective ?_, fun h g m o => ?_⟩
    · simpa using h _ (ga.2 g m).1 (by rw [(ga.2 g m).2.2, o, map_one])
    · have a := (ga.2 _ (ga.2 g m).2.1).2.2
      rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group, o, eq_comm, map_eq_one_iff _ κ.injective] at a
      simpa using congrArg s (h _ (ga.2 g m).2.1 a)
  replace hτ : ∀ z, e (τ z) = s (e z) := hτ
  let σ := (c.symm.trans (X.res s).toRingEquiv).trans c
  have hσ : ∀ a, (σ a : X.Ω) = s a := fun a => (c_res_eq_apply_c s _).trans (congrArg s (constantsRingEquiv_symm X _ a))
  have := SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ⟨c.symm.toRingHom⟩ T fu (ζ := c ∘ X.ζ) (fun m => ⟨(X.ep m).1.map_of_injective c.injective, by simp [← map_pow, (X.ep m).2]⟩) (σ := σ) (τ := τ) (κ := κ)
    ⟨fun a => e.injective (by
      show e _ = e _
      rw [hτ, e.commutes, e.commutes]; exact (hσ a).symm), fun d z => e.injective (by
      obtain ⟨u, rfl⟩ := g.2.2.1 d
      show e _ = e _
      rw [← pk, ← (ga.2 _ (iJ u)).2.2, hτ, q2 _ (iJ u), q2 _ (ga.2 _ (iJ u)).1, hτ]
      simp), by simp⟩
  rwa [← CurvesBelowTowersStatements.chi_eq p (algebraMap _ X.Ω) σ s.toRingEquiv hσ, cyclotomicCharacter_eq_padicCyclotomicChar_res X s _ fun _ => rfl] at this
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CyclotomicTopHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.LogDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.PolesAtCuspsLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.SumOfLocalTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Relation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem sy_sum_smul_sum_smul {C I : Type} [CommRing C] [Fintype I] (a b : I → C) (e : I → Ix h → C) : sy (∑ i, a i • e i) (∑ j, b j • e j) = ∑ i, ∑ j, a i * b j * sy (e i) (e j) := by
  simp only [sy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
theorem symplectic_eq_zero_of_mem_kernel (tt : TT) (ga : GaloisActionAndLayers) (we : WeightsZeroAndOne₂) (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (hx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
    (h2 : ∀ s κ, A.IsCompatibleAutomorphismPair s κ → ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → sy (l ∘ κ ∘ x) (m ∘ κ ∘ x) = zC p (X.χ s) * sy (l ∘ x) (m ∘ x))
    {l m : Y.Q → ℂ_[p]} (zl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (zm : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) (bl : A.bz 1 l = 0) (bm : A.bz 1 m = 0) : sy (l ∘ x) (m ∘ x) = 0 := by
  have hp := Y.odd
  have xo : ∀ i, x i ∈ O := fun i => by
    obtain ⟨-, z, e, -⟩ := hx
    exact e i ▸ (z i).2
  obtain ⟨I, _, e, w, W, -, sp, bz⟩ := exists_weighted_cocycle_basis_form_kernel A co_holds zeros_lemma_holds we hp tg ⟨⟨O, hx.1⟩, normal_of_ch ch⟩
  have rp : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → A.bz 1 l = 0 → ∃ a : I → ℂ_[p], l ∘ x = ∑ i, a i • e i ∘ x ∧ ∀ i, w i = 0 ∨ a i = 0 := fun l z b => by
    obtain ⟨a, ha⟩ := sp l z
    refine ⟨a, funext fun i => by simpa using ha _ (xo i), fun i => (Nat.le_one_iff_eq_zero_or_eq_one.1 (W i).1).imp_right ((bz a).1 ?_ i)⟩
    exact (((co_holds p X hp _ _ _ _ _ A.mp ⟨O, hx.1⟩).2 1 l z).1 1 _ (fun _ _ => rfl) ha).symm.trans b
  obtain ⟨a, ea, wa⟩ := rp l zl bl
  obtain ⟨b, eb, wb⟩ := rp m zm bm
  rw [ea, eb, sy_sum_smul_sum_smul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rcases wa i with wi | wi
  swap; · simp [wi]
  rcases wb j with wj | wj
  swap; · simp [wj]
  obtain ⟨S, f, k⟩ := nearOne_and ((ga p X hp _ A tg).2.2.1 ⊤).1 (nearOne_and (W i).2.2 (W j).2.2)
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  refine mul_eq_zero_of_right _ ((tt p U _ hp).1 1 (fun σ m => ?_) one_ne_zero)
  obtain ⟨s, s1, -, rfl⟩ := hU σ m
  obtain ⟨⟨κ, g, -⟩, k1, k2⟩ := k s s1
  rw [zpow_one]
  refine .trans ?_ (h2 s κ g _ _ (W i).2.1 (W j).2.1)
  simp only [sy, Function.comp, k1 κ g _ (xo _), k2 κ g _ (xo _), wi, wj, pow_zero, one_mul, ← galois_smul_mul_complex]
  exact (map_sum (MulSemiringAction.toRingHom _ ℂ_[p] (X.res s)) _ _).trans (Finset.sum_congr rfl fun _ _ => map_sub _ _ _)
theorem exists_corner_of_sy_eq_zero (hx : Y.IsSurfaceSystemOf O x) {l m : Y.Q → ℂ_[p]} (zl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (zm : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) (k : sy (l ∘ x) (m ∘ x) = 0) :
    ∃ d : Y.Q → ℂ_[p], ContinuousOn d O ∧ ∀ u ∈ O, ∀ v ∈ O, d (u * v) = d u + d v + l u * m v := by
  classical
  obtain ⟨o, z, hz, sf⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨g1, g2⟩ := exists_group_heisenberg_lift_and_hom_bound (x := z) (fun N oN _ => by
    obtain ⟨e, he⟩ := Y.pro ⟨N.map O.subtype, o.isOpenMap_subtype_val _ oN⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans he))
    exact ⟨j, hj⟩) (presentation_of_isProPSurfaceGroup sf)
  obtain ⟨A, B, C, cA, cB, cC, eA, eB, -, -, -, hm⟩ := g1 (l ∘ x) (m ∘ x) 0 0 (by simp) (by simpa using k)
  have un : ∀ {m : Y.Q → ℂ_[p]} {A : O → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → Continuous A → (∀ u v, A (u * v) = A u + A v) → A ∘ z = m ∘ x → ∀ u : O, m u = A u := fun {m A} zm cA hA e u =>
    sub_eq_zero.1 (norm_le_zero_iff.1 (((g2 (fun u => m u - A u) ((continuousOn_iff_continuous_domRestrict.1 zm.2.1).sub cA) fun u v => by
      rw [Subgroup.coe_mul, (zm.2.2.2 _ u.2 _ v.2).2, hA, Pi.one_apply]; ring).2 u).trans (max_le (norm_le_zero_iff.2 (funext fun i =>
        sub_eq_zero.2 ((congrArg m (hz i).symm).trans (congrFun e i).symm))) (norm_le_zero_iff.2 (funext fun i => i.elim0)))))
  obtain ⟨E, hE⟩ : ∃ E : Y.Q → ℂ_[p], ∀ u : O, E u = C u := ⟨fun u => if h : u ∈ O then C ⟨u, h⟩ else 0, fun u => dif_pos u.2⟩
  refine ⟨E, continuousOn_iff_continuous_domRestrict.2 (cC.congr fun u => (hE u).symm), fun u hu v hv => ?_⟩
  rw [hE ⟨u, hu⟩, hE ⟨v, hv⟩, un zl cA (fun u v => (hm u v).1) eA ⟨u, hu⟩, un zm cB (fun u v => (hm u v).2.1) eB ⟨v, hv⟩, ← (hm _ _).2.2]
  exact hE (⟨u, hu⟩ * ⟨v, hv⟩)
theorem kernelIsotropy_of_layer_properties (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) : KernelIsotropy := by
  classical
  obtain ⟨-, -, -, -, tt, -, ga, we⟩ := hB
  intro p _ Y _ O h x hx ch X A tg nc
  have h2 : ∀ {O : Subgroup Y.Q} {h} {x : Ix h → Y.Q}, Y.IsSurfaceSystemOf O x → SubgroupLayerCondition O → ∀ s κ, A.IsCompatibleAutomorphismPair s κ → ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m →
      sy (l ∘ κ ∘ x) (m ∘ κ ∘ x) = zC p (X.χ s) * sy (l ∘ x) (m ∘ x) := fun hx ch s κ g => (weightCriterion_sh_holds p Y _ _ _ hx).2 κ _ g.1 (ch κ g.1) (actsOnSecondHomologyBy_cyclotomicCharacter A tg nc g)
  refine ⟨fun ζ c c' ⟨j, hj⟩ z z' b b' => ?_, ∅, Set.finite_empty, fun s _ => h2 hx ch s⟩
  obtain ⟨K, hK⟩ := d1_ker ⟨O, hx.1⟩ z hj
  obtain ⟨N, le, cN⟩ := ((ga p X Y.odd _ A tg).2.2.1 K.toOpenSubgroup).2.1
  replace hK : ∀ u ∈ N.toSubgroup, u ∈ O ∧ ζ.1 u = 1 := fun u m => hK u (le m)
  obtain ⟨k, y, hy⟩ := (weightCriterion_sy_holds p Y N.toSubgroup).1 N.isOpen
  have rs : ∀ ψ c : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ N.toSubgroup, 1 = ψ u) → A.bz ψ c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c ∧ A.bz 1 c = 0 := fun ψ c x k z =>
    have x' : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := d1_mono (fun u m => (hK u m).1) x k
    ⟨x', (((co_holds p X Y.odd _ _ _ _ _ A.mp N).2 1 c x').1 ψ c k fun _ _ => rfl).trans z⟩
  obtain ⟨x1, x2⟩ := rs _ _ z (fun u m => (hK u m).2.symm) b
  obtain ⟨x3, x4⟩ := rs _ _ z' (fun u m => by rw [Pi.inv_apply, (hK u m).2, inv_one]) b'
  obtain ⟨d, cd, hd⟩ := exists_corner_of_sy_eq_zero hy x3 x1 (symplectic_eq_zero_of_mem_kernel tt ga we A tg hy cN (h2 hy cN) x3 x1 x4 x2)
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hx.1).isCompact
  have := normal_of_ch cN
  have cc : ∀ {f : Y.Q → ℂ_[p]}, ContinuousOn f O → Continuous fun u : O => f u := continuousOn_iff_continuous_domRestrict.1
  obtain ⟨e, ce, he⟩ := twoCocycle_coboundary_of_coboundary_on_openNormal (N.toSubgroup.subgroupOf O) (N.isOpen.preimage continuous_subtype_val) (fun u v => c' u * ζ.1 u * c v)
    ((((cc z'.2.1).mul (cc z.1)).comp continuous_fst).mul ((cc z.2.1).comp continuous_snd)) (fun u v w => by
      have q := inv_mul_cancel₀ (is_ne z u.2)
      simp only [Subgroup.coe_mul, (z.2.2.2 _ u.2 _ v.2).1, (z'.2.2.2 _ u.2 _ v.2).2, (z.2.2.2 _ v.2 _ w.2).2, Pi.inv_apply]
      linear_combination c' v * ζ.1 v * c w * q) (fun u => d u) (cd.comp continuous_subtype_val.continuousOn fun _ m => m) fun u hu v hv => by
      rw [Subgroup.coe_mul, hd u hu v hv, (hK u hu).2, mul_one]
  obtain ⟨E, hE⟩ : ∃ E : Y.Q → ℂ_[p], ∀ u : O, E u = e u := ⟨fun u => if h : u ∈ O then e ⟨u, h⟩ else 0, fun u => dif_pos u.2⟩
  refine ⟨E, z, z', continuousOn_iff_continuous_domRestrict.2 (ce.congr fun u => (hE u).symm), fun u hu v hv => ?_⟩
  rw [hE ⟨u, hu⟩, hE ⟨v, hv⟩]
  exact (hE (⟨u, hu⟩ * ⟨v, hv⟩)).trans (he _ _)
end ProPGrothendieck.HyperbolicCurves

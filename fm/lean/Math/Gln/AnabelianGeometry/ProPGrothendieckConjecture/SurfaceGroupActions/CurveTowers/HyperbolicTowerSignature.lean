import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.OpenCurveFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.FreeQuotientCusps

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck.L0 (Qb)

theorem map_commutator_eq_one_of_commute_generators {E G ι : Type} [Group E] [TopologicalSpace E] [Group G] {x : ι → E} (hx : homDeterminedByValues G x) (hc : ∀ i j, Commute (x i) (x j))
    (t : E →* G) (ht : IsLocallyConstant t) (u v : E) : t (u * v * u⁻¹ * v⁻¹) = 1 := by
  have key : ∀ g, (∀ i, Commute g (t (x i))) → ∀ w, Commute g (t w) := fun g hg w => by
    have := hx ((MulAut.conj g).toMonoidHom.comp t) t (ht.comp (MulAut.conj g)) ht (funext fun i => (hg i).mul_inv_cancel)
    exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun this w)
  have := key (t u) (fun i => (key _ (fun j => (hc i j).map t) u).symm) v
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, this.mul_inv_cancel, mul_inv_cancel]

section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} {p : ℕ} {P : Set ℕ}

theorem not_commute_of_generatesAbelianBasis (hm : p ∈ P) {𝓘} (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) {ι : Type} {x : ι → Q} (hx : generatesAbelianBasis P x) : ¬ ∀ i j, Commute (x i) (x j) := by
  obtain ⟨hC, hc, hs, hk, ⟨u, v, huv⟩, -⟩ := H
  have := hC.2.2.2.1
  have := compactSpace_Ge M
  refine fun hh => huv (Subgroup.mem_sInf.2 fun N hN => ?_)
  have := hN.1
  have : Finite (Ge M ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
  have : DiscreteTopology (Ge M ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  have hP : ∀ q, q.Prime → q ∣ N.index → q ∈ P := fun q a b => (hN.2.2.1 q a b).symm ▸ hm
  obtain ⟨t, ht, e⟩ := as_lift h (QuotientGroup.mk' N) hc hs QuotientGroup.continuous_mk fun δ e =>
    (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (hk.le e) N ⟨hN.1, hN.2.1, hP, hN.2.2.2⟩)
  have := map_commutator_eq_one_of_commute_generators (hx.1 _ hP) hh t ((IsLocallyConstant.iff_continuous _).2 ht) (h u) (h v)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, e] at this
  exact (QuotientGroup.eq_one_iff _).1 this

theorem existsUnique_locallyConstant_hom_descend (hC : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    {π : Ge M →* G} (πc : Continuous π) (πs : Function.Surjective π) (hk : π.ker = h.ker) : ∃ q : G →* Q, ∀ (H : Type) [Group H]
      (R : (G → H) → Prop), (∃! t : G →* H, IsLocallyConstant t ∧ R t) → ∃! t : Q →* H, IsLocallyConstant t ∧ R (t ∘ q) := by
  have := hC.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨q, hq, e⟩ := as_lift π h πc πs hc fun γ e => hk.le e
  obtain ⟨r, hr, e'⟩ := as_lift h π hc hs πc fun γ e => hk.ge e
  refine ⟨q, fun H _ R ⟨t, ⟨t1, t2⟩, t3⟩ => ⟨t.comp r, ⟨t1.comp_continuous hr, ?_⟩, fun s ⟨s1, s2⟩ => MonoidHom.ext fun y => ?_⟩⟩
  · convert t2 using 1
    funext y
    obtain ⟨γ, rfl⟩ := πs y
    simp [e, e']
  · obtain ⟨γ, rfl⟩ := hs y
    rw [← t3 (s.comp q) ⟨s1.comp_continuous hq, s2⟩]
    simp [e, e']

theorem towerHasGroupType_of_hyperbolic_curve [Fact p.Prime] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [IsTopologicalGroup Q] (hp : p ≠ 2) (hm : p ∈ P)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {𝓘} (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) {T e} (hT : Rep M h T e) : TowerHasGroupType p P T := by
  have ⟨hC, hc, hs, hk, _⟩ := H
  obtain ⟨⟨n, hn⟩, -, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω M C hC
  obtain ⟨⟨-, -, hP⟩, -, hR⟩ := res_main K Ω M C hC P Q h hc hs hk.ge
  obtain ⟨hf, hu⟩ := hR T e hT
  have := hC.2.2.2.1
  obtain rfl | o := S.eq_empty_or_nonempty
  · obtain ⟨E, _, _, _, _, α, β, π, h', πc, πs, πk⟩ := exists_proP_surface_quotient_ker_NuS P hC hι hn
    have d : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap M Ω) ∉ C := fun V hV hD => by
      obtain ⟨W, hW⟩ := rep_dn (L := M) (GeometricFunctionField M).val (fun a => ⟨geometricFunctionFieldInclusion M a, rfl⟩) hV
      refine Finset.notMem_empty W ((hS W).2 ?_)
      convert hD using 1
      ext a
      exact (hW (geometricFunctionFieldInclusion M a)).symm
    have k : NuS M ∅ P = h.ker := (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (iff_of_true id (d V hV))))))).trans hk.symm
    obtain ⟨q, hq⟩ := existsUnique_locallyConstant_hom_descend hC hc hs πc πs (πk.trans k)
    have pre : proPSurfacePresentation P (q ∘ α) (q ∘ β) := ⟨by rw [rel_comp_map, h'.1, map_one],
      fun G _ _ a x y b => hq G (fun t => t ∘ α = x ∧ t ∘ β = y) (h'.2 G a x y b)⟩
    let φ := ((equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (equivOfEq hf)).symm
    refine .inl ⟨n, q ∘ α, q ∘ β, ⟨hp, hm, ⟨?_, pre⟩, hP⟩,
      ((genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes n).2 rfl, hu.2 k.le⟩
    by_contra hg
    refine not_commute_of_generatesAbelianBasis hm H (generatesAbelianBasis_of_surfacePresentation pre) ?_
    have c : ∀ i j, Commute ((q ∘ α) i) ((q ∘ β) j) := fun i j => by
      obtain rfl : n = 1 := by have := i.pos; omega
      have := pre.1
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [ProPGrothendieck.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)
    have s : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
    rintro (i | i) (j | j)
    exacts [s i j ▸ .refl _, c i j, (c j i).symm, s i j ▸ .refl _]
  · have := o.card_pos
    obtain ⟨E, _, _, _, _, α, π, h', πc, πs, πk⟩ := openCurveProPFree_holds K Ω M C hC p P n (2 * n + (S.card - 1)) S hι hn hS o (by omega)
    generalize 2 * n + (S.card - 1) = r at α h'
    obtain ⟨q, hq⟩ := existsUnique_locallyConstant_hom_descend hC hc hs πc πs (πk.trans hk.symm)
    have pre : FeP P (q ∘ α) := fun G _ _ a x => hq G (fun t => t ∘ α = x) (h' G a x)
    have hr : 2 ≤ r := by
      by_contra hg
      exact not_commute_of_generatesAbelianBasis hm H (generatesAbelianBasis_of_free pre) fun i j => (Fin.ext (by omega) : i = j) ▸ .refl _
    have hF : IsFreeProSigmaOfRank p P Q r := ⟨hp, hm, ⟨_, hr, pre⟩, hP⟩
    exact .inr ⟨r, hF, max_of_ker_eq_unramifiedKernel openCurveProPFree_holds hF hC hc hs hk.ge hι hT hk⟩
end
end ProPGrothendieck.TowerLevels₃

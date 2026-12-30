import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem isOfFinOrder_of_forall_fixed_root (U : OpenSubgroup (padicAbsGaloisGroup p)) {b : Qb p} (b0 : b ≠ 0) (h : ∀ m, ∃ y, (∀ σ ∈ U, σ y = y) ∧ y ^ p ^ m = b) : IsOfFinOrder b := by
  obtain ⟨L, f, l⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qb p) _).1 U.mem_nhds_one
  refine AbsoluteGenusZero.isOfFinOrder_of_inertia_fixed_divisible L b0 fun k => ⟨k, le_rfl, (h k).imp fun y a => ⟨fun σ _ => a.1 (σ.restrictScalars ℚ_[p]) (l ?_), a.2⟩⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩
theorem exists_zc_descend_of_kills_inertia {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (O : OpenSubgroup Q) {T : X.Au → ℂ_[p]}
    (h : ∀ a ∈ A.LayerAutomorphismSet O.toSubgroup, ∀ b ∈ A.LayerAutomorphismSet O.toSubgroup, T (a * b) = T a + T b) (c : Tendsto T (automorphismGermFilter X) (𝓝 0))
    (i : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ¬ A.IsCuspPlace V → ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s • V = V → T s = 0) :
    ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, l (A.π s) = T s := by
  classical
  obtain ⟨M, C, k, g, hJ, id⟩ := tg
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut (X := X) M .refl
  replace hι : ∀ u x, ι u x = u.1 x := hι
  have mJ : ∀ u, ι u ∈ A.J := fun u => hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => (hι u x).trans (u.1.commutes ⟨x, hx⟩)
  have on : ∀ s ∈ A.J, ∃ u, ι u = s ∧ k u = A.π s := fun s hs => (id s hs).imp fun u a => ⟨AlgEquiv.ext fun x => (hι u x).trans (a.1 x).symm, a.2⟩
  have pk : ∀ u, A.π (ι u) = k u := fun u => by
    obtain ⟨v, a, b⟩ := on _ (mJ u)
    rw [← b, show v = u from Subtype.ext (AlgEquiv.ext fun x => by rw [← hι, ← hι, a])]
  have o : IsOpen (O.toSubgroup.comap k : Set (ProPGrothendieck.Ge M)) := O.isOpen.preimage g.2.1
  have : CompactSpace (O.toSubgroup.comap k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  let R : O.toSubgroup.comap k → ℂ_[p] := fun u => T (ι u)
  have mO : ∀ u : O.toSubgroup.comap k, ι u ∈ A.LayerAutomorphismSet O.toSubgroup := fun u => ⟨mJ u, pk u ▸ u.2⟩
  have hR : ∀ a b, R (a * b) = R a + R b := fun a b => (congrArg T (map_mul ι a.1 b.1)).trans (h _ (mO a) _ (mO b))
  have cR : Continuous R := fz_con hR (c.comp (tι.comp (continuous_subtype_val.tendsto' _ _ rfl)))
  obtain ⟨N, n, -, ⟨a, ha⟩, l⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu M C p⟩ O O.isOpen O.one_mem
  have z : ∀ u, k u.1 = 1 → R u = 0 := fun u hu => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => by
    obtain ⟨U, n, o, j, r, b⟩ := fz_core (N := N.comap k) o ((N.index_comap_of_surjective g.2.2.1).trans ha) (fun _ x => l x) hR cR e
    refine (b u (Subgroup.mem_sInf.1 (g.2.2.2.le hu) U ⟨n, o, j, fun V v hV s hs => r s fun x => ?_⟩)).le
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have st : ∀ w : ProPGrothendieck.Ge M, (∀ y ∈ V, V.valuation (w.1 y - y) < 1) ↔ ι w • V = V := fun w =>
      (inertia_iff_decomposition v' w.1).trans (by simp only [smul_valuationSubring_eq_iff₂, hι]; exact forall_congr' fun _ => Iff.comm)
    have k1 : ∀ w, ι w • V = V → k w = 1 := fun w a => g.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v hV w ((st w).2 a))
    refine ⟨by simp [Subgroup.mem_comap, k1 s ((st s).1 hs)], i (ι x • V) (Pl_smul_valuationSubring v' _) ?_ _ (mO _) ?_⟩
    · rintro ⟨-, s', m, a, ne⟩
      obtain ⟨w, rfl, kw⟩ := on s' m
      have := k1 (x⁻¹ * w * x) (by rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, a, inv_smul_smul])
      rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, right_eq_mul] at this
      exact ne (kw ▸ this)
    · rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, (st s).1 hs])
  let κ := k.subgroupComap O.toSubgroup
  have su : Function.Surjective κ := k.subgroupComap_surjective_of_surjective _ g.2.2.1
  have cκ : Continuous κ := (g.2.1.comp continuous_subtype_val).subtype_mk _
  have e : ∀ u, R (Function.surjInv su (κ u)) = R u := fun u => by
    have := hR u (u⁻¹ * Function.surjInv su (κ u))
    rw [mul_inv_cancel_left, z (u⁻¹ * _) (congrArg Subtype.val (show κ _ = 1 by rw [map_mul, Function.surjInv_eq su, map_inv, inv_mul_cancel])), add_zero] at this
    exact this
  obtain ⟨m, hm⟩ : ∃ m : Q → ℂ_[p], ∀ u : O.toSubgroup, m u = R (Function.surjInv su u) :=
    ⟨fun u => if h : u ∈ O.toSubgroup then R (Function.surjInv su ⟨u, h⟩) else 0, fun u => dif_pos u.2⟩
  have e' : ∀ u, m (κ u) = R u := fun u => (hm _).trans (e u)
  refine ⟨m, ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 ((cκ.isClosedMap.isQuotientMap cκ su).continuous_iff.2 (cR.congr fun u => (e' u).symm)), rfl,
    fun a ha b hb => ⟨by simp, ?_⟩⟩, fun s hs => ?_⟩
  · obtain ⟨u, hu⟩ := su ⟨a, ha⟩
    obtain ⟨v, hv⟩ := su ⟨b, hb⟩
    have := e' (u * v)
    rw [hR, ← e', ← e', map_mul, hu, hv] at this
    simpa using this
  · obtain ⟨w, rfl, kw⟩ := on s hs.1
    rw [← kw]
    exact e' ⟨w, show k w ∈ _ from kw ▸ hs.2⟩
end ProPGrothendieck.HyperbolicCurves

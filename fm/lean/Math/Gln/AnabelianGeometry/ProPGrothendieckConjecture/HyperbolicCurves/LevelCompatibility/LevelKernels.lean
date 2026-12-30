import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {M : IntermediateField (Qb p) X'.Ω}
theorem exists_geometric_element_eq_ringEquiv (e : X'.Ω ≃+* X'.Ω) (h : ∀ z ∈ M, e z = z) : ∃ u : ProPGrothendieck.Ge M, ∀ x, u.1 x = e x :=
  ⟨geometricGroupEquiv₂ M (.ofRingEquiv (f := e) fun z => h z z.2), fun _ => rfl⟩
theorem geometric_group_ext {u w : ProPGrothendieck.Ge M} (h : ∀ x, u.1 x = w.1 x) : u = w := Subtype.ext (AlgEquiv.ext h)
theorem geometric_group_mul_apply (u w : ProPGrothendieck.Ge M) (x : X'.Ω) : (u * w).1 x = u.1 (w.1 x) := rfl
theorem geometric_group_apply_inv_apply (u : ProPGrothendieck.Ge M) (x : X'.Ω) : u.1 (u⁻¹.1 x) = x := u.1.apply_symm_apply x
theorem geometric_group_inv_apply_apply (u : ProPGrothendieck.Ge M) (x : X'.Ω) : u⁻¹.1 (u.1 x) = x := u.1.symm_apply_apply x
variable {Q : Type} [Group Q] [TopologicalSpace Q] (k : ProPGrothendieck.Ge M →* Q)
structure LevelKernelData where
  V : OpenNormalSubgroup Q
  L : IntermediateField (Qb p) X'.Ω
  Y : ClosedProPSurfaceGroup p
  k' : ProPGrothendieck.Ge L →* Y.Q
  q : Q → Y.Q
  lv : IsCompletedLevel k V.toSubgroup k' q
variable {k}
theorem levelKernelData_mem_iff_fixes (l : LevelKernelData k) (u : ProPGrothendieck.Ge M) : k u ∈ l.V ↔ ∀ z ∈ l.L, u.1 z = z := (l.lv.2.2.2 u).1
theorem levelKernelData_exists_lift (l : LevelKernelData k) {u : ProPGrothendieck.Ge M} (h : k u ∈ l.V) : ∃ u' : ProPGrothendieck.Ge l.L, (∀ x, u'.1 x = u.1 x) ∧ l.k' u' = l.q (k u) := by
  obtain ⟨u', e⟩ := exists_geometric_element_eq_ringEquiv u.1.toRingEquiv ((levelKernelData_mem_iff_fixes l u).1 h)
  exact ⟨u', e, (l.lv.2.2.2 u).2 u' e⟩
theorem levelKernelData_exists_restrict (l : LevelKernelData k) (u' : ProPGrothendieck.Ge l.L) : ∃ u : ProPGrothendieck.Ge M, (∀ x, u.1 x = u'.1 x) ∧ k u ∈ l.V ∧ l.k' u' = l.q (k u) := by
  obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv (M := M) u'.1.toRingEquiv fun z m => u'.1.commutes ⟨z, l.lv.1 m⟩
  exact ⟨u, e, (levelKernelData_mem_iff_fixes l u).2 fun z m => (e z).trans (u'.1.commutes ⟨z, m⟩), (l.lv.2.2.2 u).2 u' fun z => (e z).symm⟩
theorem levelKernelData_conj_mem (l : LevelKernelData k) {a : Q} (h : a ∈ l.V) (c : Q) : c⁻¹ * a * c ∈ l.V := by
  have := l.V.isNormal'.conj_mem a h c⁻¹
  rwa [inv_inv] at this
variable {C : Set (ValuationSubring M)}
theorem levelKernelData_conj_eq_of_le (G : IsProPCurveGroup p C k) (l1 l2 : LevelKernelData k) (le : ∀ a ∈ l2.V, a ∈ l1.V) (d u w : ProPGrothendieck.Ge M) (hu : k u ∈ l2.V) (hw : k w ∈ l2.V)
    (e : l2.q (k u) = l2.q (k w)) : l1.q (k (d⁻¹ * u * d)) = l1.q (k (d⁻¹ * w * d)) := by
  have := G.1.2.2.2.1
  have := l1.lv.2.1.1.2.2.2.1
  have := l2.lv.2.1.1.2.2.2.1
  obtain ⟨j, jc, hj, -⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l2.lv.1
  have m : ∀ a, k (d⁻¹ * j a * d) ∈ l1.V := fun a => by
    rw [map_mul, map_mul, map_inv]
    exact levelKernelData_conj_mem l1 (le _ ((levelKernelData_mem_iff_fixes l2 _).2 fun z m => (hj a z).trans (a.1.commutes ⟨z, m⟩))) _
  choose f f1 f2 using fun a => levelKernelData_exists_lift l1 (m a)
  let φ : ProPGrothendieck.Ge l2.L →* ProPGrothendieck.Ge l1.L := .mk' f fun a b => geometric_group_ext fun x => by
    simp only [geometric_group_mul_apply, f1, map_mul, geometric_group_apply_inv_apply]
  have c : Continuous (l1.k'.comp φ) := by
    refine (l1.lv.2.2.1.comp_continuous (G.2.1.comp ((continuous_const.mul jc).mul continuous_const)) m).congr fun a => ?_
    exact (f2 a).symm
  have key : ∀ a ∈ MaxProPUnramifiedKernel l2.L ∅ p, l1.k' (φ a) = 1 := fun a ha => by
    by_contra n
    obtain ⟨N, nN, oN, ⟨i, hi⟩, sN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient l1.L (qt_of_gh (C := ∅) l1.lv.2.1) {l1.k' (φ a)}ᶜ isOpen_compl_singleton (Ne.symm n)
    refine sN (Subgroup.mem_sInf.1 ha (N.comap (l1.k'.comp φ)) ⟨inferInstance, oN.preimage c, ?_, fun W v _ s hs => ?_⟩) rfl
    · rw [Subgroup.index_comap]
      exact exists_eq_pow_of_dvd_prime_pow Fact.out (hi ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
    · have v' := Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) (algEquivMulEquivFixing X' M d⁻¹.1).1
      have : φ s ∈ l1.k'.ker := l1.lv.2.1.2.2.2 ▸ Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 _ (Pl_Qb_iff_Pl_padic.2 v') (Set.notMem_empty _) _
        ((inertia_iff_decomposition v' _).2 fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans (((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 hs _).trans (apply_mem_smul_valuationSubring_iff.symm.trans (by
          rw [show (φ s).1 z = _ from f1 s z, geometric_group_mul_apply, geometric_group_mul_apply, hj]; rfl))))
      change l1.k' (φ s) ∈ N
      rw [show l1.k' (φ s) = 1 from this]
      exact N.one_mem
  obtain ⟨u', u1, u2⟩ := levelKernelData_exists_lift l2 hu
  obtain ⟨w', w1, w2⟩ := levelKernelData_exists_lift l2 hw
  have := key (w'⁻¹ * u') (l2.lv.2.1.2.2.2 ▸ by rw [MonoidHom.mem_ker, map_mul, map_inv, u2, w2, e, inv_mul_cancel])
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one] at this
  rw [show u = j u' from geometric_group_ext fun x => by rw [hj, u1], show w = j w' from geometric_group_ext fun x => by rw [hj, w1], ← f2, ← f2]
  exact this.symm
end ProPGrothendieck.HyperbolicCurves

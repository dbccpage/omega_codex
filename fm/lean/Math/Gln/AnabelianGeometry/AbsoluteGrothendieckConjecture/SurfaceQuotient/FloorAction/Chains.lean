import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.RelatorCrossedHoms

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

theorem isCoc_floor_apply_one {φ : W → padicIntMvPowerSeries p L.h} (hφ : ProPSurfaceGroupDuality.IsCoc L.ψ φ) : φ 1 = 0 := by
  have := hφ.2 1 1
  simpa using this

theorem floor_chain_one : L.IsCrossedHomChain 1 0 := fun φ hφ => by rw [isCoc_floor_apply_one hφ, dotProduct_zero]

theorem floor_chain_mul {y y' : W} {k k' : L.P} (h : L.IsCrossedHomChain y k) (h' : L.IsCrossedHomChain y' k') :
    L.IsCrossedHomChain (y * y') (k + (L.ψ y : padicIntMvPowerSeries p L.h) • k') := fun φ hφ => by
  rw [hφ.2, dotProduct_add, dotProduct_smul, ← h φ hφ, ← h' φ hφ, smul_eq_mul]

theorem floor_chain_inv {y : W} {k : L.P} (h : L.IsCrossedHomChain y k) : L.IsCrossedHomChain y⁻¹ (-((L.ψ y⁻¹ : padicIntMvPowerSeries p L.h) • k)) := fun φ hφ => by
  have e := hφ.2 y⁻¹ y
  rw [inv_mul_cancel, isCoc_floor_apply_one hφ] at e
  rw [dotProduct_neg, dotProduct_smul, ← h φ hφ, smul_eq_mul]
  linear_combination -e

theorem floor_chain_generator (j : ProPSurfaceGroupDuality.Gen L.g 0) : L.IsCrossedHomChain (L.s j) (Pi.single j 1) := fun φ _ => by
  rw [dotProduct_single, mul_one]; rfl

theorem floor_chain_add_smul_relation (hy : FloorHypotheses L) {y : W} {k : L.P} (h : L.IsCrossedHomChain y k) (c : padicIntMvPowerSeries p L.h) : L.IsCrossedHomChain y (k + c • L.rel) :=
  fun φ hφ => by rw [dotProduct_add, dotProduct_smul, crossedHom_dotProduct_fox_relation_eq_zero hy φ hφ, ← h φ hφ, smul_zero, add_zero]

theorem isClosed_floor_chain : IsClosed {q : W × L.P | L.IsCrossedHomChain q.1 q.2} := by
  have e : {q : W × L.P | L.IsCrossedHomChain q.1 q.2} = ⋂ φ : {φ : W → padicIntMvPowerSeries p L.h // ProPSurfaceGroupDuality.IsCoc L.ψ φ},
      {q : W × L.P | φ.1 q.1 = (φ.1 ∘ L.s) ⬝ᵥ q.2} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h φ => h φ.1 φ.2, fun h φ hφ => h ⟨φ, hφ⟩⟩
  rw [e]
  refine isClosed_iInter fun φ => isClosed_eq (φ.2.1.comp continuous_fst) ?_
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_snd)

theorem ac_ex_of (hy : FloorHypotheses L) (Q : W × L.P → Prop) (hQ : IsClosed {q | Q q}) (h1 : Q (1, 0))
    (hm : ∀ y k y' k', Q (y, k) → Q (y', k') → Q (y * y', k + (L.ψ y : padicIntMvPowerSeries p L.h) • k'))
    (hi : ∀ y k, Q (y, k) → Q (y⁻¹, -((L.ψ y⁻¹ : padicIntMvPowerSeries p L.h) • k)))
    (hs : ∀ j, Q (L.s j, Pi.single j 1)) (y : W) : ∃ k, L.IsCrossedHomChain y k ∧ Q (y, k) := by
  let H : Subgroup W :=
    { carrier := Prod.fst '' ({q : W × L.P | L.IsCrossedHomChain q.1 q.2} ∩ {q | Q q})
      one_mem' := ⟨(1, 0), ⟨floor_chain_one, h1⟩, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨⟨a, k⟩, ⟨c, q⟩, rfl⟩ ⟨⟨a', k'⟩, ⟨c', q'⟩, rfl⟩
        exact ⟨(_, _), ⟨floor_chain_mul c c', hm _ _ _ _ q q'⟩, rfl⟩
      inv_mem' := by
        rintro _ ⟨⟨a, k⟩, ⟨c, q⟩, rfl⟩
        exact ⟨(_, _), ⟨floor_chain_inv c, hi _ _ q⟩, rfl⟩ }
  obtain ⟨⟨a, k⟩, ⟨c, q⟩, rfl⟩ := ac_gen hy H (isClosedMap_fst_of_compactSpace _ (isClosed_floor_chain.inter hQ))
    (fun j => ⟨(_, _), ⟨floor_chain_generator j, hs j⟩, rfl⟩) y
  exact ⟨k, c, q⟩

theorem ac_ex (hy : FloorHypotheses L) (y : W) : ∃ k, L.IsCrossedHomChain y k := by
  obtain ⟨k, h, -⟩ := ac_ex_of hy (fun _ => True) (by simp) trivial (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ => trivial) y
  exact ⟨k, h⟩

theorem ac_uniq (hy : FloorHypotheses L) {y : W} {k k' : L.P} (h : L.IsCrossedHomChain y k) (h' : L.IsCrossedHomChain y k') :
    ∃ c : padicIntMvPowerSeries p L.h, k - k' = c • L.rel := by
  refine ac_kos hy _ fun i j => ?_
  obtain ⟨φ, hφ, e⟩ := ac_link hy (Pi.single j (L.rel i) - Pi.single i (L.rel j)) (by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]; ring)
  have e1 := h φ hφ
  have e2 := h' φ hφ
  rw [e, sub_dotProduct, single_dotProduct, single_dotProduct] at e1 e2
  simp only [Pi.sub_apply]
  linear_combination e2 - e1

theorem boundary_floor_chain {y : W} {k : L.P} (h : L.IsCrossedHomChain y k) : L.d k = th p (L.ab y) - 1 := by
  have e := h (fun v => (L.ψ v : padicIntMvPowerSeries p L.h) - 1) ⟨(ac_psi_cont L).sub continuous_const, fun v w => by
    simp only [map_mul, Units.val_mul]; ring⟩
  rw [← L.ψ_eq]
  exact e.symm

theorem ac_cc_psi (y : W) : constantCoeff (L.ψ y : padicIntMvPowerSeries p L.h) = 1 := by
  rw [L.ψ_eq]; exact ((DeterminantFactorization.w64_GR p L.h).2.2.1 _).1

theorem ac_aug (hy : FloorHypotheses L) (l : F → ℤ_[p]) (hl : IsHom p W l) {y : W} {k : L.P} (h : L.IsCrossedHomChain y k) :
    l y = ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, constantCoeff (k j) * l (L.s j) := by
  have l1 : l 1 = 0 := by
    have := hl.2 1 W.one_mem 1 W.one_mem
    simpa using this
  obtain ⟨k', h', q⟩ := ac_ex_of hy (fun q => l q.1 = ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, constantCoeff (q.2 j) * l (L.s j))
    (isClosed_eq (hl.1.domRestrict.comp continuous_fst) (continuous_finsetSum _ fun j _ =>
      ((WithPiTopology.continuous_constantCoeff (σ := Fin L.h) ℤ_[p]).comp
        ((continuous_apply j).comp continuous_snd)).mul continuous_const))
    (by simp [l1]) (fun a k a' k' q q' => by
      simp only [Subgroup.coe_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, ac_cc_psi, one_mul,
        add_mul, Finset.sum_add_distrib] at q q' ⊢
      rw [hl.2 _ a.2 _ a'.2, q, q'])
    (fun a k q => by
      have e := hl.2 _ a.2 _ a⁻¹.2
      simp only [Subgroup.coe_inv, mul_inv_cancel, l1] at e
      simp only [Subgroup.coe_inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul, ac_cc_psi, one_mul,
        neg_mul, Finset.sum_neg_distrib] at q ⊢
      rw [← q]; linear_combination -e)
    (fun j => by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      simp) y
  obtain ⟨c, hc⟩ := ac_uniq hy h h'
  rw [q]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : k j = k' j + c * L.rel j := by
    have := congrFun hc j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  rw [this, map_add, map_mul, ac_rel_cc, mul_zero, add_zero]

theorem chains_mod_relation_torsionFree (hy : FloorHypotheses L) (a : padicIntMvPowerSeries p L.h) (t : TT L) (h : a • t = 0) : a = 0 ∨ t = 0 := by
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨c', hc'⟩ := ac_kos hy k fun i j => by
      apply mul_left_cancel₀ ha
      have e1 := congrFun hc i
      have e2 := congrFun hc j
      simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
      linear_combination (L.rel j) * e1 - (L.rel i) * e2
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨c', hc'.symm⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.KernelFixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {ε : ℕ+ → k} {V : Place k M} {O : ValuationSubring (AlgebraicClosure M)} {γ : GaM M}

theorem qc_gen (hε : ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε) (hγ : Ine V O γ)
    (hn : ∀ (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif V t →
      r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap k M (ε m)) * r)
    {δ : GaM M} (hδ : ∀ z : AlgebraicClosure M, z ∈ O ↔ δ z ∈ O) : δ ∈ Cyc γ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine mem_closure_iff.2 fun W hW hyW => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hW.preimage (continuous_const.mul continuous_id : Continuous fun v : GaM M => δ * v)) (by simpa using hyW)
  have hnn : N.toSubgroup.Normal := N.isNormal'
  have : Finite (GaM M ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have h0 : 0 < Nat.card (GaM M ⧸ N.toSubgroup) := Nat.card_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) h0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow h0.ne'] at hr
    exact ht.1 ((algebraMap M (AlgebraicClosure M)).injective (by rw [← hr, map_zero]))
  obtain ⟨ν, ζ, -, h2, -, h4⟩ := stabiliser_cyclic_mod_open_subgroup hγ.1 ht N.toSubgroup N.isOpen' h0 hr
  obtain ⟨i, i1, -⟩ := h4 δ hδ
  obtain ⟨j, j1, j2⟩ := h4 γ hγ.2
  have h5 := hn t ⟨_, h0⟩ r ht hr
  rw [← IsScalarTower.algebraMap_apply, j2] at h5
  have h6 : j.Coprime (Nat.card (GaM M ⧸ N.toSubgroup)) :=
    (h2.pow_iff_coprime h0 j).1 (by rw [eq_of_algebraMap_mul_eq hr0 h5]; exact hε.1 ⟨_, h0⟩)
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime (x := QuotientGroup.mk' N.toSubgroup ν)
    (h6.coprime_dvd_right (orderOf_dvd_natCard _))
  have h7 : QuotientGroup.mk' N.toSubgroup γ = QuotientGroup.mk' N.toSubgroup ν ^ j := by
    rw [← map_pow]; exact QuotientGroup.eq.2 j1
  have h8 : QuotientGroup.mk' N.toSubgroup δ = QuotientGroup.mk' N.toSubgroup (γ ^ (a * i)) := by
    rw [map_pow, h7, pow_mul, ha, ← map_pow]; exact QuotientGroup.eq.2 i1
  refine ⟨γ ^ (a * i), ?_, Subgroup.npow_mem_zpowers _ _⟩
  simpa using hN (QuotientGroup.eq.1 h8)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {π : GaM M →* F}

theorem qc_img (hc : Continuous π) (hε : ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε) (hγ : Ine V O γ)
    (hn : ∀ (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif V t →
      r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap k M (ε m)) * r) (y : F) :
    (∃ δ : GaM M, (∀ z : AlgebraicClosure M, z ∈ O ↔ δ z ∈ O) ∧ π δ = y) ↔ y ∈ Cyc (π γ) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have h : Cyc γ ≤ (Cyc (π γ)).comap π := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
      ((Subgroup.isClosed_topologicalClosure _).preimage hc)
    exact h (qc_gen hε hγ hn hδ)
  · intro hy
    have h1 : IsClosed ((valuationRingStabiliser O : Subgroup (GaM M)) : Set (GaM M)) := by
      have : ((valuationRingStabiliser O : Subgroup (GaM M)) : Set (GaM M)) =
          ⋂ z : AlgebraicClosure M, {σ : GaM M | ¬ (z ∈ O ↔ σ z ∈ O)}ᶜ := by
        ext σ
        simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
        rfl
      rw [this]
      exact isClosed_iInter fun z => (open_eval (F := M) z fun w => ¬ (z ∈ O ↔ w ∈ O)).isClosed_compl
    exact (Subgroup.topologicalClosure_minimal (t := (valuationRingStabiliser O).map π) _ (Subgroup.zpowers_le.2 ⟨γ, hγ.2, rfl⟩)
      (hc.isClosedMap _ h1)) hy

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField

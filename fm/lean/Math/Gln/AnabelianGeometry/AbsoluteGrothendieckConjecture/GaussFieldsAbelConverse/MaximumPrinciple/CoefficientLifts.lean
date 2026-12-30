import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.LiftsNearIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.AlgebraicDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem H0_le_FF0 (A : GaussFieldArithmeticForm S) : A.H0 ≤ S.FF0 := by
  change (A.H0 : Set CC) ⊆ S.FF0
  rw [A.H0_eq]
  refine closure_minimal (Subfield.closure_le.2 ?_) (gaussFieldSetting_isClosed_baseField S)
  rintro _ (⟨z, -, rfl⟩ | ⟨j, rfl⟩)
  · exact C'_le_FF0 S ((A.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩)
  · exact gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem isAlgebraic_H0_coeff (A : GaussFieldArithmeticForm S) (n : ℕ) : IsAlgebraic A.H0 (S.F.coeff n) := by
  obtain ⟨qx, hq0, hqc, hqx⟩ := A.x_alg
  set E := algebraicClosure A.H0 CC
  have hroot : ∀ r ∈ S.F.roots, r ∈ E := by
    intro r hr
    have hr' : S.F.eval r = 0 := (mem_roots S.F_monic.ne_zero).1 hr
    obtain ⟨τ, -, hτK, hτx⟩ := exists_isometric_aut_conj_roots S.FF0 S.norm_p (gaussFieldSetting_isClosed_baseField S) (closure_algebraic_over_FF0_eq_univ S) S.F
      S.F_monic.ne_zero (fun k => (S.F_coeff k).1) S.x r S.F_root
      (fun q h0 hK hx => S.F_min q h0 hK hx) hr'
    have hmap : qx.map (τ : CC →+* CC) = qx := Polynomial.ext fun k => by
      rw [coeff_map]; exact hτK _ (H0_le_FF0 A (hqc k))
    have h := Polynomial.eval₂_at_apply (p := qx) (τ : CC →+* CC) S.x
    rw [← Polynomial.eval_map, hmap, hqx, map_zero] at h
    refine mem_algebraicClosure_iff.2 (isAlgebraic_of_isAlgebraicOverSubfield A.H0 r ⟨qx, hq0, hqc, ?_⟩)
    rw [← hτx]; exact h
  have hcard := splits_iff_card_roots.1 (IsAlgClosed.splits S.F)
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [S.F_monic.leadingCoeff, map_one, one_mul] at hprod
  have hl : S.F ∈ Polynomial.lifts (algebraMap E CC) := by
    rw [← hprod]
    refine Subsemiring.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨X - C ⟨r, hroot r hr⟩, by simp⟩
  obtain ⟨e, he⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hl n
  rw [← he]
  exact mem_algebraicClosure_iff.1 e.2

theorem eventually_isIsometricLift_fixes_coeff (A : GaussFieldArithmeticForm S) (n : ℕ) : ∀ᶠ u in 𝓝 (1 : padicInertiaSubgroup p), u ∈ A.U →
    ∀ σ, isIsometricLift A u σ → σ (S.F.coeff n) = S.F.coeff n := by
  classical
  obtain ⟨q, hq0, hq⟩ := isAlgebraic_H0_coeff A n
  set a := S.F.coeff n
  set qc := q.map (algebraMap A.H0 CC)
  have hqc0 : qc ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap A.H0 CC).injective).2 hq0
  set R := qc.roots.toFinset
  have hcl : IsClosed ((R : Set CC) \ {a}) := (R.finite_toSet.subset Set.diff_subset).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a (fun h => h.2 rfl)
  filter_upwards [near_FF0 A (S.F_coeff n).1 ε hε] with u hu huU σ hσ
  have hfix := fixes_H0_of_isIsometricLift A u huU σ hσ
  have hm : (σ : CC →+* CC).comp (algebraMap A.H0 CC) = algebraMap A.H0 CC :=
    RingHom.ext fun b => hfix b b.2
  have hroot : σ a ∈ R := by
    rw [Multiset.mem_toFinset, mem_roots hqc0, IsRoot.def, eval_map]
    have e : q.eval₂ (algebraMap A.H0 CC) (σ a) =
        (σ : CC →+* CC) (q.eval₂ (algebraMap A.H0 CC) a) := by
      rw [Polynomial.hom_eval₂, hm]; rfl
    rw [e, ← aeval_def, hq, map_zero]
  by_contra hne
  have hb : σ a ∈ Metric.ball a ε := by rw [Metric.mem_ball, dist_eq_norm]; exact hu σ hσ
  exact hball hb ⟨hroot, hne⟩

theorem range_restriction_eq_map_subtype (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) :
    (Set.range fun σ : isometricAutFixing A.H => (res σ : padicInertiaSubgroup p)) =
      ((res.range.map A.U.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  ext u
  constructor
  · rintro ⟨σ, hσ⟩
    exact Subgroup.mem_map.2 ⟨res σ, MonoidHom.mem_range.2 ⟨σ, rfl⟩, hσ⟩
  · intro h
    obtain ⟨v, hv, hvu⟩ := Subgroup.mem_map.1 h
    obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.1 hv
    exact ⟨σ, hvu⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end

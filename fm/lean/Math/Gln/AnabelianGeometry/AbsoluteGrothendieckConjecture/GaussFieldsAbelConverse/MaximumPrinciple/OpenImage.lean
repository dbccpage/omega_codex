import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.CoefficientLifts

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem isOpen_range_restriction (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) (hres : IsRes A res) :
    IsOpen (Set.range fun σ : isometricAutFixing A.H => (res σ : padicInertiaSubgroup p)) := by
  rw [range_restriction_eq_map_subtype]
  have hall : ∀ᶠ u in 𝓝 (1 : padicInertiaSubgroup p), u ∈ A.U → ∀ σ, isIsometricLift A u σ →
      ∀ n, σ (S.F.coeff n) = S.F.coeff n := by
    have h := (eventually_all_finset (Finset.range (S.F.natDegree + 1))).2
      (fun n _ => eventually_isIsometricLift_fixes_coeff A n)
    filter_upwards [h] with u hu huU σ hσ n
    rcases le_or_gt n S.F.natDegree with hn | hn
    · exact hu n (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) huU σ hσ
    · rw [coeff_eq_zero_of_natDegree_lt hn, map_zero]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [hall, A.U_open.mem_nhds A.U.one_mem] with u hu huU
  obtain ⟨σ, h1, h2, h3, -⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.exists_inert_lift_fixing_variables A u
  have hl : isIsometricLift A u σ := ⟨h1, h2, h3⟩
  have hfix := hu huU σ hl
  have hmapF : S.F.map (σ : CC →+* CC) = S.F :=
    Polynomial.ext fun n => by rw [coeff_map]; exact hfix n
  have hFx : S.F.eval (σ S.x) = 0 := by
    have h := Polynomial.eval₂_at_apply (p := S.F) (σ : CC →+* CC) S.x
    rw [← Polynomial.eval_map, hmapF, S.F_root, map_zero] at h
    exact h
  obtain ⟨τ, hτn, hτK, hτx⟩ := exists_isometric_aut_conj_roots S.FF0 S.norm_p (gaussFieldSetting_isClosed_baseField S) (closure_algebraic_over_FF0_eq_univ S) S.F
    S.F_monic.ne_zero (fun k => (S.F_coeff k).1) S.x (σ S.x) S.F_root
    (fun q h0 hK hx => S.F_min q h0 hK hx) hFx
  let ρ : CC ≃+* CC := σ.trans τ.symm
  have hρ : ∀ c, ρ c = τ.symm (σ c) := fun c => rfl
  have hτs : ∀ a ∈ S.FF0, τ.symm a = a := fun a ha => τ.symm_apply_eq.2 (hτK a ha).symm
  have hρn : ∀ c, ‖ρ c‖ = ‖c‖ := fun c => by
    rw [hρ, ← hτn (τ.symm (σ c)), RingEquiv.apply_symm_apply, h1]
  have hρH : ∀ a ∈ A.H, ρ a = a := by
    let T : Subfield CC := RingHom.eqLocusField ρ.toRingHom (RingHom.id CC)
    have hle : A.H ≤ T := by
      rw [A.H_eq, Subfield.closure_le]
      rintro a (ha | ha)
      · show ρ a = a
        rw [hρ, fixes_H0_of_isIsometricLift A u huU σ hl a ha]; exact hτs a (H0_le_FF0 A ha)
      · rw [Set.mem_singleton_iff.1 ha]
        show ρ S.x = S.x
        rw [hρ]; exact τ.symm_apply_eq.2 hτx.symm
    exact fun a ha => hle ha
  let g : isometricAutFixing A.H := ⟨ρ, hρn, hρH⟩
  have hg : (res g : padicInertiaSubgroup p) = u := by
    refine AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.padicInertia_eq_of_smul_eq _ _ fun z => A.io.injective ?_
    rw [← hres g z]
    show ρ (A.io z) = A.io (u • z)
    rw [hρ, h2]; exact hτs _ (C'_le_FF0 S ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩))
  exact Subgroup.mem_map.2 ⟨res g, MonoidHom.mem_range.2 ⟨g, rfl⟩, hg⟩

theorem restriction_surjective_of_mem_fixSet (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) (hres : IsRes A res) :
    (∀ z : ℂ_[p], A.io z ∈ A.H → z ∈ fixSet A.U) → Function.Surjective res := by
  intro hz u
  set R : Subgroup (padicInertiaSubgroup p) := res.range.map A.U.subtype
  have hRo : IsOpen (R : Set (padicInertiaSubgroup p)) := by rw [← range_restriction_eq_map_subtype]; exact isOpen_range_restriction A res hres
  have hdense : Dense {s : CC | IsAlgebraic A.H s} :=
    (dense_iff_closure_eq.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.closure_algebraic_over_H_eq_univ A)).mono fun s hs => isAlgebraic_of_isAlgebraicOverSubfield A.H s hs
  have hfix : ∀ z ∈ fixSet R, A.io z ∈ A.H := by
    intro z hzR
    obtain ⟨w, hw, hzw⟩ := ax_lemma_of_dense_algebraic A.H (AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.re_H_closed A) S.norm_p hdense
      (A.io z) 0 (fun σ hσn hσK => by
        let g : isometricAutFixing A.H := ⟨σ, hσn, hσK⟩
        have h1 := hres g z
        have h2 : (res g : padicInertiaSubgroup p) • z = z :=
          hzR _ (Subgroup.mem_map.2 ⟨res g, MonoidHom.mem_range.2 ⟨g, rfl⟩, rfl⟩)
        rw [h2] at h1
        change σ (A.io z) = A.io z at h1
        simp only [h1, sub_self, norm_zero, le_refl])
    rw [mul_zero] at hzw
    rwa [sub_eq_zero.1 (norm_le_zero_iff.1 hzw)]
  have hU : ∀ z ∈ fixSet R, (u : padicInertiaSubgroup p) • z = z := fun z hzR => hz z (hfix z hzR) u u.2
  obtain ⟨v, hv, hvu⟩ := Subgroup.mem_map.1 (AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.re_galois R hRo u hU)
  obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.1 hv
  exact ⟨σ, Subtype.ext hvu⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end

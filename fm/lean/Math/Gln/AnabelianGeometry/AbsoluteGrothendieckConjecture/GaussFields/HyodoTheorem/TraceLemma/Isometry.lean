import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Valuation

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

theorem af1_Isom_thm : rootFieldAutIsometric := by
  intro p _ CC _ _ _ _ _ S ε r κ hK L hfin ρ z
  have hpp : p.Prime := Fact.out
  have hFc : IsClosed (S.FF0 : Set CC) := by rw [S.FF0_eq]; exact isClosed_closure
  have hnt : ∃ k : S.FF0, 1 < ‖(k : CC)‖ := ⟨(p : S.FF0)⁻¹, by
    have : (((p : S.FF0)⁻¹ : S.FF0) : CC) = (p : CC)⁻¹ := by simp
    rw [this, norm_inv, S.norm_p, inv_inv]
    exact_mod_cast hpp.one_lt⟩
  let _ : NontriviallyNormedField S.FF0 :=
    { (inferInstance : NormedField S.FF0) with
      non_trivial := by obtain ⟨k, hk⟩ := hnt; exact ⟨k, hk⟩ }
  have : CompleteSpace S.FF0 := hFc.completeSpace_coe
  have hnorm : ∀ w : CC, IsAlgebraic S.FF0 w → ‖w‖ = spectralValue (minpoly S.FF0 w) := by
    intro w hw
    let f1 : AbsoluteValue (algebraicClosure S.FF0 CC) ℝ :=
      { toFun := fun b => ‖(b : CC)‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
    have h1 : ∀ k : S.FF0, f1 (algebraMap S.FF0 (algebraicClosure S.FF0 CC) k) = ‖k‖ := fun k => rfl
    have e1 := spectralNorm_unique_field_norm_ext (K := S.FF0) (L := algebraicClosure S.FF0 CC) h1
      ⟨w, mem_algebraicClosure_iff.2 hw⟩
    have : ‖w‖ = f1 ⟨w, mem_algebraicClosure_iff.2 hw⟩ := rfl
    rw [this, e1, spectralNorm, IntermediateField.minpoly_eq]
  have hKle : baseAdjoinAllRoots S r ≤ (algebraicClosure S.FF0 CC).toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset (fun s hs => ?_) ?_)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨s, hs⟩ : S.FF0))
    · rintro _ ⟨⟨i, n⟩, rfl⟩
      obtain ⟨h0, hs⟩ := (hK.2 i).1
      have hpow : r i n ^ p ^ n = S.y i := by
        rw [← h0]
        clear h0
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', pow_mul, hs, ih]
      have hy : S.y i ∈ S.FF0 := by
        have : S.y i ∈ (S.FF0 : Set CC) := by
          rw [S.FF0_eq]
          exact subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
        exact this
      refine mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (pow_pos hpp.pos n) ?_)
      rw [hpow]
      exact isAlgebraic_algebraMap (⟨S.y i, hy⟩ : S.FF0)
  have halg : ∀ w : L, IsAlgebraic S.FF0 (w : CC) := by
    intro w
    have hwK : IsIntegral (baseAdjoinAllRoots S r) (w : CC) :=
      (IntermediateField.isIntegral_iff).mp (IsIntegral.of_finite _ w)
    obtain ⟨q, hqm, hq⟩ := hwK
    let φ : baseAdjoinAllRoots S r →+* algebraicClosure S.FF0 CC :=
      { toFun := fun k => ⟨k, hKle k.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hwA : IsIntegral (algebraicClosure S.FF0 CC) (w : CC) := by
      refine ⟨q.map φ, hqm.map φ, ?_⟩
      rw [eval₂_map]
      exact hq
    exact hwA.isAlgebraic.restrictScalars S.FF0
  let ψ : S.FF0 →+* baseAdjoinAllRoots S r := Subfield.inclusion (FF0_le_K S r)
  have hev : ∀ (q : S.FF0[X]) (w : L),
      aeval (w : CC) q = ((aeval w (q.map ψ) : L) : CC) := by
    intro q w
    show aeval (algebraMap L CC w) q = algebraMap L CC (aeval w (q.map ψ))
    rw [← aeval_algebraMap_apply, aeval_def, aeval_def, eval₂_map]
    rfl
  have hmin : minpoly S.FF0 ((ρ z : L) : CC) = minpoly S.FF0 (z : CC) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (halg z).isIntegral) _
      (minpoly.monic (halg z).isIntegral)
    rw [hev]
    have h0 : aeval z ((minpoly S.FF0 (z : CC)).map ψ) = 0 := by
      apply Subtype.ext
      rw [← hev, minpoly.aeval]
      rfl
    have h2 : aeval (ρ z) ((minpoly S.FF0 (z : CC)).map ψ) =
        ρ (aeval z ((minpoly S.FF0 (z : CC)).map ψ)) := aeval_algHom_apply ρ.toAlgHom z _
    rw [h2, h0, map_zero]
    rfl
  rw [hnorm _ (halg (ρ z)), hnorm _ (halg z), hmin]

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end

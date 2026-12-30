import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.InducedRepresentations.Induction

namespace AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections Topology
noncomputable section

variable {Γ : Type} [Group Γ] (V : Subgroup Γ)

theorem indH_lc [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Finite (Γ ⧸ V)] [Fintype (Γ ⧸ V)]
    [DecidableEq (Γ ⧸ V)] {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ) (hV : IsOpen (V : Set Γ))
    (hρ : IsLocallyConstant ρ) : IsLocallyConstant (inducedMatrixRep V ρ) := by
  have hK : IsOpen ((Subtype.val '' (ρ ⁻¹' {1})) : Set Γ) :=
    (hV.isOpenMap_subtype_val : IsOpenMap (Subtype.val : V → Γ)) _ (hρ.isOpen_fiber 1)
  let W : Set Γ := ⋂ q : Γ ⧸ V, (fun w => q.out⁻¹ * w * q.out) ⁻¹' (Subtype.val '' (ρ ⁻¹' {1}))
  have hW : IsOpen W := isOpen_iInter_of_finite fun q => hK.preimage (by fun_prop)
  have h1W : (1 : Γ) ∈ W := Set.mem_iInter.2 fun q => ⟨1, by simp, by simp⟩
  have key : ∀ w ∈ W, inducedMatrixRep V ρ w = 1 := by
    intro w hw
    ext x y
    obtain ⟨q, i⟩ := x
    obtain ⟨q', j⟩ := y
    obtain ⟨v, hv1, hv⟩ := Set.mem_iInter.1 hw q
    have hvV : q.out⁻¹ * w * q.out ∈ V := by rw [← show (v : Γ) = q.out⁻¹ * w * q.out from hv]; exact v.2
    change inducedBlockMatrix₂ V ρ w (q, i) (q', j) = _
    by_cases h : q = q'
    · subst h
      simp only [inducedBlockMatrix₂, dif_pos hvV]
      have e : (⟨_, hvV⟩ : V) = v := Subtype.ext hv.symm
      rw [e, show ρ v = 1 from hv1]
      simp [Matrix.one_apply]
    · have h1 : ¬ q.out⁻¹ * w * q'.out ∈ V := by
        intro e
        apply h
        have h2 : q.out⁻¹ * 1 * q'.out ∈ V := by
          have := V.mul_mem (V.inv_mem hvV) e
          convert this using 1; group
        rw [(out_inv_mul_mul_out_mem_iff V).1 h2, one_mul, QuotientGroup.out_eq']
      simp only [inducedBlockMatrix₂, dif_neg h1]
      simp [Matrix.one_apply, h]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hx : (fun y => x⁻¹ * y) ⁻¹' W ∈ 𝓝 x := by
    apply ContinuousAt.preimage_mem_nhds (by fun_prop)
    rw [inv_mul_cancel]; exact hW.mem_nhds h1W
  filter_upwards [hx] with y hy
  have e : y = x * (x⁻¹ * y) := by group
  conv_lhs => rw [e]
  rw [map_mul, key _ hy, mul_one]

theorem existsClopenIndicator_holds₂ : TopologicalExistenceClaim := by
  classical
  intro Γ _ _ _ _ _ _ V _ χ hV hχ
  obtain ⟨d, ρ, hρ, hχρ⟩ := hχ
  have : Finite (Γ ⧸ V) := V.quotient_finite_of_isOpen hV
  let : Fintype (Γ ⧸ V) := Fintype.ofFinite _
  have hσ : IsLocallyConstant (inducedMatrixRep V ρ) := indH_lc V ρ hV hρ
  let e := Fintype.equivFin ((Γ ⧸ V) × Fin d)
  refine ⟨Fintype.card ((Γ ⧸ V) × Fin d),
    (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom.comp (inducedMatrixRep V ρ),
    ?_, fun g => ?_⟩
  · exact IsLocallyConstant.comp hσ (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom
  change _ = (Matrix.reindex e e (inducedBlockMatrix₂ V ρ g)).trace
  have ht : (Matrix.reindex e e (inducedBlockMatrix₂ V ρ g)).trace = (inducedBlockMatrix₂ V ρ g).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm fun i => inducedBlockMatrix₂ V ρ g i i
  rw [ht, indM_trace V ρ χ hχρ g]
  simp only [finsum_eq_sum_of_fintype]

end
end AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations

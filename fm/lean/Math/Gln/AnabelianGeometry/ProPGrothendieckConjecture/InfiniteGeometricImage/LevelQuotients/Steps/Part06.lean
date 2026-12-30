import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.NodeOrthogonalClass

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem nf_of (pa : IntersectionNumbers) (fx : NodeGivesOrthogonalClass) : FamilyOfFiniteOrbit := by
  intro p _ Y E _ _ _ _ α Γ V cα nΓ cΓ iG inf hm x x1 fo
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 cΓ.isCompact
  have nm : ∀ e, α e ∈ Subgroup.normalizer (Γ.map α : Set (MulAut Y.Q)) := fun e => Subgroup.le_normalizer_map α ⟨e, by simp [Subgroup.normalizer_eq_top], rfl⟩
  obtain ⟨a, na, oa⟩ := fx p Y (Γ.map α) ⟨iG, Γ, _, _, inferInstance, inferInstance, α.comp Γ.subtype, cα.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩ inf (by
    rintro _ ⟨e, m, rfl⟩ u w
    obtain ⟨O, cr, le⟩ := exists_Cr_subset_of_isOpen Y isOpen_univ trivial
    obtain ⟨g, y, L, s, b⟩ := exists_surface_generators_dual_basis Y cr.1
    have i : Fin g := ⟨0, zero_lt_two.trans_le s.1⟩
    obtain ⟨t, -, f⟩ := ((h O cr.1).1 _).1 (b.1 (.inl i)).1
    have := ((h O cr.1).2.2.1 _ u w (Ke_of_Cr cr w.1) t (y (.inl i))).symm.trans ((h O cr.1).2.2.1 _ 1 (hm e m) (Ke_of_Cr cr w.1) _ _)
    rw [Units.ext (mul_right_cancel₀ (by rw [f]; simp [show L (.inl i) (y (.inl i)) = _ from (b.1 (.inl i)).2.2 (.inl i)]) this)]
    exact .one) ⟨_, x1, fun O i cr m => by
    have := normal_of_Cr cr
    obtain ⟨W, w⟩ := mk_op cα _ cr.1 (fun e => cr.2 _ (cP e)) (Filter.mem_of_superset (V.isOpen.mem_nhds V.one_mem) fo)
    have := Subgroup.finiteIndex_of_finite_quotient (H := W.toSubgroup)
    refine ⟨(W.toSubgroup ⊓ Γ).map α, Subgroup.map_mono inf_le_right, fun z => ?_, ?_⟩
    · rw [← Subgroup.relIndex_comap] at z
      exact Subgroup.FiniteIndex.index_ne_zero ((Subgroup.inf_relIndex_right _ _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map α _) z))
    rintro _ ⟨e, m', rfl⟩
    obtain ⟨q, a, b⟩ := w e m'.1
    refine ⟨(Ke_of_Cr cr (cP e)).2, fun l l' u v => ?_⟩
    replace b := pow_mem_cyc_pow (mem_cyc_conj_iff₅.1 b) i
    rw [← inv_inv q, inv_inv q⁻¹, conj_pow, ← map_pow] at b
    rw [← congrFun (form_comp_conj u (inv_mem a)) (α e _), ← congrFun (form_comp_conj v (inv_mem a)) (α e _)]
    obtain ⟨f, hf⟩ := exists_monoidHom_eq_form u
    obtain ⟨f', hf'⟩ := exists_monoidHom_eq_form v
    exact closure_minimal (t := {z | l (x ^ i) * l' z = l z * l' (x ^ i)}) (by
      rintro _ ⟨k, rfl⟩
      show l (x ^ i) * l' ((x ^ i) ^ k) = l ((x ^ i) ^ k) * l' (x ^ i)
      rw [show l' ((x ^ i) ^ k) = _ from hf' (⟨_, m⟩ ^ k), show l ((x ^ i) ^ k) = _ from hf (⟨_, m⟩ ^ k), map_zpow f, map_zpow f', toAdd_zpow, toAdd_zpow, ← hf, ← hf', mul_smul_comm, smul_mul_assoc]) (isClosed_eq (continuous_const.mul v.1) (u.1.mul continuous_const)) b⟩
  refine ⟨{a | HoldsForPowersOnAllLayers p (Γ.map α) a ∧ ∀ b, HoldsForPowersOnAllLayers p (Γ.map α) b → Og a b}, ⟨a, na, oa⟩, fun z => z.1.1 rfl, fun a u b v => u.2 b v.1, fun e a u => ⟨nd_apply_of_continuous (nm e) (cP e) u.1, fun b v O cr g i => ?_⟩⟩
  obtain ⟨q, w⟩ := exists_hasMultiplier_of_continuous h (cP e)
  simpa [pairing_zero_iff h cr.1] using ((h O cr.1).2.2.1 _ q w (Ke_of_Cr cr w.1) _ _).trans (mul_eq_zero_of_right _ ((pairing_zero_iff h cr.1).1 (u.2 _ (nd_apply_of_continuous (nm e⁻¹) (cP _) v) O cr (α e⁻¹ g) i)))
end ProPGrothendieck.SO.M

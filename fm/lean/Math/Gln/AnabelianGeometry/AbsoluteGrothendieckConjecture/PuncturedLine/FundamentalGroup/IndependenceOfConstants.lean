import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.ConstantExtension

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem as_ext {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] {m : ℕ}
    {y : Fin m → K} {δ : Fin (m + 1) → Geo K Ω} (h : IsInertiaGeneratingTuple K y δ) {P : Type} [Group P] (u v : Geo K Ω →* P)
    (hu : Adm K y u.ker) (hv : Adm K y v.ker) (e : ∀ c : Fin m, u (δ c.castSucc) = v (δ c.castSucc)) : u = v := by
  have hV : Adm K y (u.ker ⊓ v.ker) := ⟨inferInstance, hu.2.1.inter hv.2.1, fun δ h => ⟨hu.2.2 δ h, hv.2.2 δ h⟩⟩
  obtain ⟨h1, h2⟩ := h.2.2 _ hV
  have h3 : u.ker ⊓ v.ker ≤ u.eqLocus v := fun γ hγ => (MonoidHom.mem_ker.1 hγ.1).trans (MonoidHom.mem_ker.1 hγ.2).symm
  have h4 := h3 h1
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h4
  have h5 : ∀ c, δ c ∈ u.eqLocus v := fun c => by
    induction c using Fin.lastCases with
    | cast c => exact e c
    | last =>
      refine (Subgroup.mul_mem_cancel_left _ ((u.eqLocus v).list_prod_mem fun a ha => ?_)).1 h4
      obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact e c
  have h6 : (⊤ : Subgroup (Geo K Ω)) ≤ u.eqLocus v := by
    rw [← h2]
    refine sup_le ((Subgroup.closure_le _).2 ?_) h3
    rintro _ ⟨c, rfl⟩
    exact h5 c
  exact MonoidHom.ext fun γ => h6 trivial

theorem as_desc (hC : Cnt_Cut) (hT : GeneratorsAndQuotients) (hR : Res_Cut) : DescentTheorem := by
  intro k _ _ Ω _ _ _ _ _ ι K _ _ Ω' _ _ _ _ _ ι' m y hK hy hι hι'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨J, res, h, h'⟩ := hR k Ω ι K Ω' ι' hι hι'
  refine ⟨J, res, h, h', fun γ hγ => ?_⟩
  have e1 := fixesMaximalUnramifiedOutside_iff_mem_admissible (y := y) (asR h ⟨γ, hγ⟩)
  have e2 := fixesMaximalUnramifiedOutside_iff_mem_admissible (y := fun c : Fin m => algebraMap k K (y c)) (⟨γ, hγ⟩ : Geo K Ω')
  refine e1.trans (Iff.trans ⟨fun h1 V hV => ?_, fun h1 V hV => h1 _ (admissible_comap_geometricRestriction h h' hV)⟩ e2.symm)
  obtain ⟨⟨δ, hδ⟩, -⟩ := hT K Ω' m _ hK ((algebraMap k K).injective.comp hy)
  obtain ⟨-, hQ⟩ := hT k Ω m y ((Cardinal.mk_le_of_injective (algebraMap k K).injective).trans hK) hy
  obtain ⟨F, _, _, _, _, _, _, π, hG⟩ := as_grp k Ω m y
  have := as_cpt (K := K) (Ω := Ω')
  have := hV.1
  have : Finite (Geo K Ω' ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV.2.1
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := freeAll_castSucc_of_tup hC hG (tup_asR_of_constant_extension h h' hδ) hQ (Geo K Ω' ⧸ V)
    fun c => QuotientGroup.mk' V (δ c.castSucc)
  have ha : Adm k y (t.comp π).ker :=
    as_adm π hG.1 (fun δ h => (hG.2.2 δ).2 (as_out h)) t.ker inferInstance (t1.isOpen_fiber 1)
  have e := as_ext hδ (QuotientGroup.mk' V) ((t.comp π).comp (asR h)) (by rw [QuotientGroup.ker_mk']; exact hV)
    (admissible_comap_geometricRestriction h h' ha) fun c => (t2 c).symm
  have e3 := DFunLike.congr_fun e ⟨γ, hγ⟩
  exact (QuotientGroup.eq_one_iff _).1 (e3.trans (h1 _ ha))

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup

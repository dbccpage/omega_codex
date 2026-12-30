import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.IwasawaKernel
set_option autoImplicit false
open IsLocalRing ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

set_option maxHeartbeats 800000 in
theorem axisPrimeUnderGenerated_holds : AxisPrimeUnderGenerated := by
  intro _ B D A c k m d hd b e eI j hj hk hco hcoI hinj _ θS hθS θI hθI
  subst hd
  classical
  obtain ⟨Jd, hJd⟩ := b.adapted
  refine ⟨Jd, ?_⟩
  have hcoI' : IsCoord c k (ContinuousMulEquiv.refl A.Wax) eI := hcoI
  ext s
  rw [RingHom.mem_ker]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hw : ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id c.O) (j.comp (MonoidHom.fst _ _)) (hj.1.comp continuous_fst) (e s) =
      Iwasawa.push c.O (firstFactorAxisHom j hj.1) (e s) := by
    simp [ArtinGalois.Fam.iwasawaAlgebraMap]
    rfl
  rw [hw, ← star c k hk (ContinuousMulEquiv.refl A.Wax) eI hcoI' θI hθI, RingEquiv.apply_symm_apply,
    map_eq_zero_iff _ (Iwasawa.coords (ResidueField k.O) (ContinuousMulEquiv.refl A.Wax).symm).injective,
    ← Iwasawa.push_mapCoeff, step j hj.1 hJd hinj, star c k hk b.b e hco θS hθS s, ← map_substZeroVariables]
  constructor
  · intro h0
    have h1 := mem_map_C_maximalIdeal_of_map_residue_eq_zero B.p k.O (substZeroVariables Jd s) h0
    have h2 := sub_substZeroVariables_mem_span Jd s
    have : s = substZeroVariables Jd s + (s - substZeroVariables Jd s) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
  · intro hs
    have hle : (maximalIdeal k.O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' Jd) ≤
        ((maximalIdeal k.O).map (MvPowerSeries.C (σ := Fin m))).comap (substZeroVariables Jd) := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro o ho
        rw [Ideal.mem_comap, Ideal.mem_comap, substZeroVariables_C]
        exact Ideal.mem_map_of_mem _ ho
      · rw [Ideal.span_le]
        rintro _ ⟨jj, hjj, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap, substZeroVariables_X_of_mem Jd hjj]
        exact Submodule.zero_mem _
    exact map_C_maximalIdeal_le B.p k.O (hle hs)

end ArtinGaloisProofs.rk_l2

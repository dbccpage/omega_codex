import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.TranscendenceDegree
noncomputable section
open Classical MvPolynomial TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE TestFunctionFixedPoints CoordinateFunction CoordinateRing₂ NonvanishingLocus RationalPointBijection GeometricEquivalenceCharacter
theorem equidistributionPlaceCorrespondence_holds : EquidistributionPlaceCorrespondence := by
  intro ka kb ka' K _ _ _ _ _ _ _ _ _ _ C S j c h hc hr
  have := h.2.2.1
  have := Fact.mk h.1
  have := Module.finite_of_finrank_pos (hr ▸ hc : 0 < Module.finrank ka ka')
  have : Finite ka' := Module.finite_of_finite ka
  let R := Algebra.adjoin ka (Set.range C.t)
  let t₀ : Fin C.m → R := fun i => ⟨C.t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let t : Fin C.m → ka' ⊗[ka] R := fun i => 1 ⊗ₜ t₀ i
  have hι := tensorProduct_productMap_injective h (j.comp (IsScalarTower.toAlgHom ka ka' kb)) R
  have := hι.isDomain _
  have e0 : ∀ P : MvPolynomial (Fin C.m) ka, (aeval t₀ P).1 = aeval C.t P := fun P => comp_aeval_apply t₀ R.val P
  have su : ∀ r : R, ∃ P : MvPolynomial (Fin C.m) ka, aeval t₀ P = r := fun r => by
    obtain ⟨P, hP⟩ := (Algebra.adjoin_range_eq_range_aeval ka C.t).le r.2
    exact ⟨P, Subtype.ext ((e0 P).trans hP)⟩
  have e1 : ∀ P : MvPolynomial (Fin C.m) ka, P.eval₂ ((algebraMap ka' _).comp (algebraMap ka ka')) t = 1 ⊗ₜ aeval t₀ P := fun P =>
    (comp_aeval_apply t₀ (Algebra.TensorProduct.includeRight : R →ₐ[ka] ka' ⊗[ka] R) P).symm
  have ad : Algebra.adjoin ka' (Set.range t) = ⊤ := eq_top_iff.2 fun x hx => by
    clear hx
    induction x with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul k r =>
      obtain ⟨P, rfl⟩ := su r
      rw [show k ⊗ₜ[ka] aeval t₀ P = k • (1 : ka') ⊗ₜ[ka] aeval t₀ P by simp [smul_tmul'], ← e1, ← eval₂_map, Algebra.adjoin_range_eq_range_aeval]
      exact Subalgebra.smul_mem _ (AlgHom.mem_range_self (aeval t) _) _
  obtain ⟨E, H⟩ := CoordinateRing₂.ex (j := j) (t := t) h hc (card h hc hr) (AlgHom.toRingHom _) hι (fun k => by simp) (fun i => by simp [t, t₀]) ad
    fun P => ⟨1 ⊗ₜ aeval t₀ P, by simp [e0]⟩
  obtain ⟨i, hi⟩ := H.grp
  let _ : Algebra R (ka' ⊗[ka] R) := Algebra.TensorProduct.rightAlgebra
  refine ⟨ka' ⊗[ka] R, inferInstance, inferInstance, inferInstance, t, i, ad, trd H, fun g => by simpa [Geo, barPart] using H.dg (hi g) one_ne_zero, ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := exF h
    obtain ⟨g, hg⟩ := i.surjective ⟨F ^ c, (mem_constantExtensionGroup_iff_dvd h hc (hF.pow c)).2 (by simp)⟩
    refine ⟨g, (H.dg (hi g) (pow_pos Nat.card_pos _).ne').2 ?_⟩
    rw [hg, qq H, mul_comm c]; exact hF.pow c
  · have : IsIntegral R a := H.ind (integralClosure R _).toSubring
      (fun k => (Algebra.IsIntegral.isIntegral (R := ka) k).map_of_comp_eq (algebraMap ka R) (algebraMap ka' _)
        (RingHom.ext fun k => CliffordClosureAutomorphism.sq AlgEquiv.refl (fun _ => rfl) k)) (fun i => isIntegral_algebraMap (x := t₀ i)) a
    obtain ⟨r, h1, h2⟩ := this.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
    obtain ⟨P, rfl⟩ := su r
    exact ⟨P, fun e => h1 (Subtype.ext ((e0 P).trans e)), e1 P ▸ h2⟩
  · rintro S' v _ hS hf hv rfl
    refine ⟨e1 v ▸ CliffordClosureAutomorphism.nice' AlgEquiv.refl (fun _ => rfl) (nice0 h j hS hf hv _ (e0 v)), fun n hn => bij H hv hn, fun z g hz => ⟨?_, fun n hn => ⟨fun a => ?_, ?_⟩⟩⟩
    · simpa only [InertAt, pow_zero, pow_one] using frb H hS hv z hz (hi g) 0
    · obtain ⟨b, s, a1, a2⟩ := (frb H hS hv z hz (hi g) n).1 a
      obtain ⟨ph, b1, b2⟩ := a
      exact ⟨b, s, a1, ⟨Nat.mul_pos (f_pos h) (Nat.mul_pos hc hn), qq H n ▸ a2⟩, fun x => by rw [← b1]; exact (b2 _ _ (SpecializationOpenStabilizer.galois_apply_algebraMap g x)).symm⟩
    · rintro ⟨b, s, a1, a2, -⟩
      exact (frb H hS hv z hz (hi g) n).2 ⟨b, s, a1, (qq H n).symm ▸ a2.2⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

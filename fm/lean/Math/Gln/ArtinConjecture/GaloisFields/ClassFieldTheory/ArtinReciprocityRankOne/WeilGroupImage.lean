import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.F8k_wd

theorem exists_over {k : DworkFamily.St.Fld} [NumberField k] (v : RamanujanSelberg.Pl k) :
    ∃ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 k) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := CharactersWithLocalConditions.Zb) v.asIdeal (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 k) CharactersWithLocalConditions.Zb) (by simpa using hx)
    simp [this])
  exact ⟨P, hP, hPv.symm⟩

theorem not_mem_P {F : DworkFamily.St.Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ} {P : Ideal CharactersWithLocalConditions.Zb}
    (hv : v.asIdeal = P.under (𝓞 F)) (hp : (p : 𝓞 F) ∉ v.asIdeal) : (p : CharactersWithLocalConditions.Zb) ∉ P := by
  intro h
  apply hp
  rw [hv, Ideal.under, Ideal.mem_comap, map_natCast]
  exact h

theorem fix_span (E : IntermediateField ℚ CharactersWithLocalConditions.Qb) [FiniteDimensional ℚ E] (g : CharactersWithLocalConditions.G)
    (h : ∀ i, g ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb) = ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)) : g ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have hf : (g.toAlgHom.toLinearMap.comp E.val.toLinearMap : E →ₗ[ℚ] CharactersWithLocalConditions.Qb) = E.val.toLinearMap :=
    (Module.finBasis ℚ E).ext fun i => h i
  exact LinearMap.congr_fun hf ⟨z, hz⟩

theorem fix_nhds (x : LocalCorrespondence.LF) (y : x.Kb) : {σ : x.Kb ≃ₐ[x.K] x.Kb | σ y = y} ∈ nhds (1 : x.Kb ≃ₐ[x.K] x.Kb) := by
  have hI : IsIntegral x.K y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional x.K (IntermediateField.adjoin x.K {y}) := IntermediateField.adjoin.finiteDimensional hI
  refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin x.K {y})).mem_nhds (one_mem _)) fun σ hσ => ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ y (IntermediateField.mem_adjoin_simple_self x.K y)

theorem continuousOn_model_map_degree_zero (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x) :
    ContinuousOn (fun a : x.W => (M.θ a : CharactersWithLocalConditions.G)) {a | LocalCorrespondence.LF.deg a = 0} := by
  have hc : Continuous ((Subgroup.subtype _).comp M.θ.toMonoidHom) := by
    refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, map_one]
    intro N hN
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb N).1 hN
    have hpr : Continuous fun a : x.W => (a : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 :=
      continuous_fst.comp continuous_subtype_val
    have hV : {a : x.W | ∀ i, (a : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 (M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)) =
        M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)} ∈ nhds (1 : x.W) := by
      rw [Set.ofPred_forall]
      refine Filter.iInter_mem.2 fun i => ?_
      exact (hpr.continuousAt (x := 1)).preimage_mem_nhds (by exact fix_nhds x (M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)))
    refine Filter.mem_map.2 (Filter.mem_of_superset hV fun a ha => hsub ?_)
    refine fix_span E _ fun i => M.ι.injective ?_
    exact (M.eq a _).trans (ha i)
  exact hc.continuousOn
theorem phi_t (p : ℕ) [Fact p.Prime] (K : DworkFamily.St.Fld) [NumberField K] (v : RamanujanSelberg.Pl K)
    (hp : (p : 𝓞 K) ∉ v.asIdeal) :
    ∃ (Φ : (LocalCorrespondence.lf v).W) (t : (LocalCorrespondence.lf v).W → DworkFamily.St.Ql p), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ a b, LocalCorrespondence.LF.deg a = 0 → LocalCorrespondence.LF.deg b = 0 → t (a * b) = t a + t b) ∧
      ContinuousOn t {a | LocalCorrespondence.LF.deg a = 0} ∧ (∃ a, LocalCorrespondence.LF.deg a = 0 ∧ t a ≠ 0) := by
  obtain ⟨P, hP, hv⟩ := exists_over v
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, v, P, hP, hv.symm⟩
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl (LocalCorrespondence.lf v).K) := ⟨fun _ => rfl, rfl⟩
  obtain ⟨M, h, -⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) pt (RingEquiv.refl _) tp
  have hpP : (p : CharactersWithLocalConditions.Zb) ∉ M.pt.P := by rw [h]; exact not_mem_P hv hp
  have := M.pt.fd
  have := M.pt.max
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob M.pt.k M.pt.P
  have hW : φ⁻¹ ∈ M.pt.W := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have hd : WeilDeligneTheory.deg M.pt.k M.pt.P φ⁻¹ = -1 := by rw [WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ]
  obtain ⟨tk, htk⟩ := WeilDeligneTheory.exists_kummer_character₃ (l := p) hpP
  have hT := htk.isT (k := M.pt.k) hpP
  have hII : ∀ b : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg b = 0 → (M.θ b : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := fun b hb =>
    (WeilDeligneTheory.deg_eq_zero (M.θ b).2).1 (by rw [M.deg b]; exact hb)
  refine ⟨M.θ.symm ⟨φ⁻¹, hW⟩, fun b => WeilDeligneTheory.iQ p (tk (M.θ b : CharactersWithLocalConditions.G)), ?_, ?_, ?_, ?_⟩
  · have := M.deg (M.θ.symm ⟨φ⁻¹, hW⟩)
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]; exact hd
  · intro a b ha hb
    show WeilDeligneTheory.iQ p (tk ((M.θ (a * b) : CharactersWithLocalConditions.G))) = WeilDeligneTheory.iQ p (tk (M.θ a : CharactersWithLocalConditions.G)) + WeilDeligneTheory.iQ p (tk (M.θ b : CharactersWithLocalConditions.G))
    rw [map_mul, Subgroup.coe_mul]
    exact hT.1 _ (hII a ha) _ (hII b hb)
  · exact hT.2.1.comp (continuousOn_model_map_degree_zero _ M) fun b hb => hII b hb
  · obtain ⟨a0, ha0, hne⟩ := hT.2.2
    refine ⟨M.θ.symm ⟨a0, WeilDeligneTheory.localInertiaGroup_le_weilGroup ha0⟩, ?_, ?_⟩
    · rw [← M.deg, MulEquiv.apply_symm_apply]
      exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup ha0
    · show WeilDeligneTheory.iQ p (tk ((M.θ (M.θ.symm ⟨a0, _⟩) : CharactersWithLocalConditions.G))) ≠ 0
      rw [MulEquiv.apply_symm_apply]
      exact hne
theorem gal_of_img {K : DworkFamily.St.Fld} [NumberField K] {v : RamanujanSelberg.Pl K} {i : DworkFamily.St.Qb →+* (LocalCorrespondence.lf v).Kb}
    (hov : RegularReciprocity.St.Over v i) {w : (LocalCorrespondence.lf v).W} {g : DworkFamily.St.AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ DworkFamily.St.Gal K := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  apply i.injective
  rw [h y]
  have e := hov ⟨y, hy⟩
  simp only at e
  rw [e]
  exact w.1.1.commutes _
end ArtinGaloisProofs.F8k_wd

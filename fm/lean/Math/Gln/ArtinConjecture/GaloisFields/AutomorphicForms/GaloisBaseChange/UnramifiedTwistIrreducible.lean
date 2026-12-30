import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

theorem isGalois_of_galQ (K : DworkFamily.St.Fld) (h : ArtinGalois.Top.GalQ K) : IsGalois ℚ K := by
  have hN : @Normal ℚ K _ _ (IntermediateField.algebra' K) := by
    rw [IntermediateField.normal_iff_forall_map_le']
    rintro σ _ ⟨x, hx, rfl⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    have hg : σ⁻¹ * f * σ⁻¹⁻¹ ∈ K.fixingSubgroup := h.2 σ⁻¹ (by
      show σ⁻¹ ∈ (⊥ : IntermediateField ℚ DworkFamily.St.Qb).fixingSubgroup
      rw [IntermediateField.fixingSubgroup_bot]; trivial) f hf
    have e := (IntermediateField.mem_fixingSubgroup_iff K _).1 hg x hx
    simp only [inv_inv, AlgEquiv.mul_apply] at e
    have e2 := congrArg σ e
    simpa using e2
  have e : (IntermediateField.algebra' K : Algebra ℚ K) = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [e] at hN
  haveI := hN
  exact IsGalois.mk

section places
variable {K : Type} [Field K] [NumberField K]

theorem finite_over (v : RamanujanSelberg.Pl ℚ) : {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) = v}.Finite := by
  haveI := v.isMaximal
  refine Set.Finite.subset ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).preimage
    (fun a _ b _ h => HeightOneSpectrum.ext h)) ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  simp only [Set.mem_preimage]
  refine ⟨w.isPrime, ⟨?_⟩⟩
  rw [← hw]; rfl

theorem finite_over_set (S : Set (RamanujanSelberg.Pl ℚ)) (hS : S.Finite) : {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) ∈ S}.Finite := by
  have : {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) ∈ S} = ⋃ v ∈ S, {w | w.under (𝓞 ℚ) = v} := by ext; simp
  rw [this]; exact hS.biUnion fun v _ => finite_over v

theorem exists_over (v : RamanujanSelberg.Pl ℚ) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = v := by
  haveI := v.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hne : P ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [hl.over]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  refine ⟨⟨P, hP.isPrime, hne⟩, HeightOneSpectrum.ext ?_⟩
  exact hl.over.symm

theorem ae_res {a b : Dat ℚ} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  unfold EqAtAlmostAllPlaces at *
  rw [Filter.eventually_cofinite] at *
  refine (finite_over_set _ h).subset ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  intro hgood; apply hw; intro m hm
  haveI := w.isPrime
  simp only [res]
  exact hgood _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)

theorem nonempty_finite_place_rat : Nonempty (RamanujanSelberg.Pl ℚ) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 ℚ)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField ℚ)⟩⟩

end places

theorem datS_single {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  funext v m
  show ∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m = cuspFormDatum f v m
  simp

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  simp only [LocalCorrespondence.LF.q, ne_eq, Nat.cast_eq_zero]
  rw [Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot

theorem irreducible_of_unramified_twist {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) (h : UTw V U) (hV : V.Irr) : U.Irr := by
  obtain ⟨z, hm, j, hr, hj⟩ := h
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  subst hm
  refine ⟨hV.1, fun S hS => ?_⟩
  have hr' : LinearMap.range (j ()).mulVecLin = ⊤ := by simpa using hr
  have hc : ∀ w, LocalCorrespondence.LF.nrm z w ≠ 0 := fun w => by
    simp only [LocalCorrespondence.LF.nrm]; exact Complex.cpow_ne_zero_iff.2 (Or.inl (q_ne_zero x))
  have hsurj : ∀ s, ∃ a, j () *ᵥ a = s := fun s => by
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 hr' s
    exact ⟨a, by simpa using ha⟩
  let S' := S.comap (j ()).mulVecLin
  have hS' : ∀ w, ∀ a ∈ S', V.ρ w *ᵥ a ∈ S' := by
    intro w a ha
    simp only [S', Submodule.mem_comap, Matrix.mulVecLin_apply] at ha ⊢
    have e1 : U.ρ w *ᵥ (j () *ᵥ a) = LocalCorrespondence.LF.nrm z w • (j () *ᵥ (V.ρ w *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, ((hj ()).2 w), Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have e2 : j () *ᵥ (V.ρ w *ᵥ a) = (LocalCorrespondence.LF.nrm z w)⁻¹ • (U.ρ w *ᵥ (j () *ᵥ a)) := by
      rw [e1, smul_smul, inv_mul_cancel₀ (hc w), one_smul]
    rw [e2]; exact S.smul_mem _ (hS w _ ha)
  rcases hV.2 S' hS' with h0 | h1
  · left; rw [eq_bot_iff]; intro s hs
    obtain ⟨a, rfl⟩ := hsurj s
    have ha : a ∈ S' := by simpa [S'] using hs
    rw [h0, Submodule.mem_bot] at ha
    simp [ha]
  · right; rw [eq_top_iff]; intro s _
    obtain ⟨a, rfl⟩ := hsurj s
    have ha : a ∈ S' := by rw [h1]; trivial
    simpa [S'] using ha
end ArtinGaloisProofs.BaseChangeGaloisConductor

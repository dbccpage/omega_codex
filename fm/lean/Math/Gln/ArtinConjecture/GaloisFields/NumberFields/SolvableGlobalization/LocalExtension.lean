import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.KrasnerGlobalisation
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField IsDedekindDomain Polynomial
noncomputable section
namespace ArtinGaloisProofs.gwSol

theorem cs (x : Pt) (Y : LocalCorrespondence.LF) (f : x.K →+* Y.K) (hf : Continuous f) :
    letI := f.toAlgebra; ContinuousSMul x.K Y.K := by
  let _ := f.toAlgebra
  exact ⟨continuous_mul.comp (hf.prodMap continuous_id)⟩

theorem gen (x : Pt) (Y : LocalCorrespondence.LF) (f : x.K →+* Y.K) (hf : Continuous f) :
    let _ := f.toAlgebra
    IsIntegral x.K (algebraMap Y.F Y.K (Field.exists_primitive_element ℚ Y.F).choose) ∧
      IntermediateField.adjoin x.K {algebraMap Y.F Y.K (Field.exists_primitive_element ℚ Y.F).choose} = ⊤ := by
  let _ := f.toAlgebra
  have := cs x Y f hf
  set θ₀ := (Field.exists_primitive_element ℚ Y.F).choose with hθ₀d
  have hθ₀ : IntermediateField.adjoin ℚ {θ₀} = ⊤ := (Field.exists_primitive_element ℚ Y.F).choose_spec
  set θ := algebraMap Y.F Y.K θ₀
  have h0 : IsIntegral ℚ θ₀ := Algebra.IsIntegral.isIntegral θ₀
  have hint : IsIntegral x.K θ := by
    obtain ⟨p, hm, hp⟩ := h0
    refine ⟨p.map (algebraMap ℚ x.K), hm.map _, ?_⟩
    rw [eval₂_map]
    have e1 : (algebraMap x.K Y.K).comp (algebraMap ℚ x.K) = (algebraMap Y.F Y.K).comp (algebraMap ℚ Y.F) :=
      RingHom.ext_rat _ _
    rw [e1, ← hom_eval₂, hp, map_zero]
  refine ⟨hint, ?_⟩
  set L₀ := IntermediateField.adjoin x.K {θ}
  have : FiniteDimensional x.K L₀ := IntermediateField.adjoin.finiteDimensional hint
  have hcl : IsClosed (L₀ : Set Y.K) :=
    Submodule.closed_of_finiteDimensional (L₀.toSubalgebra.toSubmodule)
  have hmem : ∀ a : Y.F, algebraMap Y.F Y.K a ∈ L₀ := by
    intro a
    have ha : a ∈ IntermediateField.adjoin ℚ {θ₀} := hθ₀ ▸ IntermediateField.mem_top
    induction ha using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.1 hc]
      exact IntermediateField.mem_adjoin_simple_self x.K θ
    | algebraMap r =>
      have : algebraMap Y.F Y.K (algebraMap ℚ Y.F r) = algebraMap x.K Y.K (algebraMap ℚ x.K r) := by
        exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap Y.F Y.K).comp (algebraMap ℚ Y.F))
          ((algebraMap x.K Y.K).comp (algebraMap ℚ x.K))) r
      rw [this]
      exact L₀.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact L₀.add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact L₀.inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact L₀.mul_mem ha hb
  rw [eq_top_iff]
  intro b _
  exact (HeightOneSpectrum.denseRange_algebraMap Y.F Y.v).induction_on b hcl hmem

theorem exists_point_isExt_ringEquiv (x : Pt) (Y : LocalCorrespondence.LF) (f : x.K →+* Y.K) (hf : Continuous f) :
    ∃ z : Pt, ∃ _ : x.IsLocalExtension z, ∃ g : x.K →+* z.K, x.IsExt z g ∧ ∃ c : z.K ≃+* Y.K, Continuous c ∧
      (∀ a : x.K, c (g a) = f a) ∧
      (letI := f.toAlgebra; letI := g.toAlgebra; IsGalois x.K Y.K → IsGalois x.K z.K) := by
  let _ := f.toAlgebra
  have := cs x Y f hf
  obtain ⟨hint, htop⟩ := gen x Y f hf
  set θ := algebraMap Y.F Y.K (Field.exists_primitive_element ℚ Y.F).choose
  set P := minpoly x.K θ
  have hm : P.Monic := minpoly.monic hint
  have hP : Irreducible P := minpoly.irreducible hint
  have hn : 0 < P.natDegree := minpoly.natDegree_pos hint
  obtain ⟨z, g, hz, hg, hdeg, α, hα⟩ := SimpleTraceFormula.BrauerLocalSplitting.krasner_pt x hm hP rfl hn
  let _ := g.toAlgebra
  have := cs x (LocalCorrespondence.LF.mk z.k z.v) g hg.1
  have : FiniteDimensional x.K z.K := Module.finite_of_finrank_pos (hdeg ▸ hn)
  have hαi : IsIntegral x.K α := Algebra.IsIntegral.isIntegral α
  have hmα : minpoly x.K α = P := (minpoly.eq_of_irreducible_of_monic hP hα hm).symm
  have htopα : IntermediateField.adjoin x.K {α} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.adjoin.finrank hαi, IntermediateField.finrank_top', hmα, hdeg]
  have hadjα : Algebra.adjoin x.K {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic, htopα,
      IntermediateField.top_toSubalgebra]
  have hadjθ : Algebra.adjoin x.K {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  let pz := PowerBasis.ofAdjoinEqTop hαi hadjα
  let pY := PowerBasis.ofAdjoinEqTop hint hadjθ
  let φ : z.K ≃ₐ[x.K] Y.K := pz.equivOfMinpoly pY (by
    show minpoly x.K α = minpoly x.K θ
    exact hmα)
  have hφ : Continuous φ := φ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  refine ⟨z, hz, g, hg, φ.toRingEquiv, hφ, fun a => φ.commutes a, fun hG => ?_⟩
  exact IsGalois.of_algEquiv φ.symm

end ArtinGaloisProofs.gwSol

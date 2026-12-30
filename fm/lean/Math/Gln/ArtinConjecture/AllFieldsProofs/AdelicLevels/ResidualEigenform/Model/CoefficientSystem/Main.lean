import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Bound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql conjPlace)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [hp : Fact p.Prime]

def modelPadicCoefficientField (ι : Ql p ≃+* ℂ) (k : Type) [Field k] [NumberField k] : LocalLiftingRing.Cf p :=
  IntermediateField.adjoin ℚ_[p] (Set.range fun q : InfinitePlace k × Fin (Module.finrank ℚ k) =>
    modelPadicEmbeddingOfComplex ι q.1.embedding (Module.finBasis ℚ k q.2))

theorem finiteDimensional_modelPadicCoefficientField (ι : Ql p ≃+* ℂ) : FiniteDimensional ℚ_[p] (modelPadicCoefficientField ι k) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem tau_mem (ι : Ql p ≃+* ℂ) (j : InfinitePlace k) (x : k) : modelPadicEmbeddingOfComplex ι j.embedding x ∈ modelPadicCoefficientField ι k := by
  rw [← (Module.finBasis ℚ k).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨(j, i), rfl⟩)

theorem Gm_mem (ι : Ql p ≃+* ℂ) (j : InfinitePlace k) (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) (r s : Fin (2 * n + 1)) :
    (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι j.embedding) g).val r s ∈ modelPadicCoefficientField ι k := by
  rw [Gm_eq]
  exact TameTaylorWilesSystems.UnitaryDatumConstruction₂.ext_mem (modelPadicCoefficientField ι k) (finiteDimensional_modelPadicCoefficientField ι) (modelCompletionExtension _) (continuous_modelCompletionExtension _)
    (fun x => by rw [modelCompletionExtension_algebraMap]; exact tau_mem ι j x) _

theorem Gm_one_of (τ : k →+* Ql p) (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) (h : prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) g.1 = 1) : ModelMatrixAtEmbedding τ g = 1 := by
  rw [Gm_eq, h, map_one, map_one]

theorem conj_conj (τ : k →+* Ql p) : (τ.comp (modelComplexConjRingHom k)).comp (modelComplexConjRingHom k) = τ := by
  refine RingHom.ext fun x => ?_
  show τ (IsCMField.complexConj k (IsCMField.complexConj k x)) = τ x
  rw [IsCMField.complexConj_apply_apply]

theorem over_of (ι : Ql p ≃+* ℂ) (W₀ : Finset (Pl k)) (τ : k →+* Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ τ ∈ W₀) :
    LiesOverPlaceIn ι W₀ (ι.toRingHom.comp τ) :=
  ⟨_, h, fun x => by rw [mem_placeOfEmbedding_asIdeal_iff]; simp⟩

theorem modelExplicitCoefficientSystem_spec (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (ι : Ql p ≃+* ℂ) (κ : ℕ)
    (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ : Finset (Pl k)) (hκ : 0 < κ)
    (ha : ∀ (τ : k →+* ℂ) (j : Fin (2 * n + 1)), LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - (j : ℕ)))
    (hsplit : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) (hW₀ : ∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal)
    (X : ∀ j, GL (Fin (l.d j)) ℂ)
    (hX : ∀ j, ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι (l.ξ j) (l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) (X j)) :
    IsPadicCoefficientSystem unr so ι κ l W₀ (modelPadicCoefficientField ι k) (xiP ι l X) (eIdx l)
      ((DefiniteUnitaryGroup.piHom (Γ := ∀ j, GL (Fin (l.d j)) ℂ) fun j => (Units.coeHom _).comp
        (Pi.evalMonoidHom (fun j => GL (Fin (l.d j)) ℂ) j)).toHomUnits X⁻¹) := by
  let A := UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n
  let Ω : (∀ j, GL (Fin (l.d j)) ℂ) →* Matrix (∀ j, Fin (l.d j)) (∀ j, Fin (l.d j)) ℂ :=
    DefiniteUnitaryGroup.piHom fun j => (Units.coeHom _).comp (Pi.evalMonoidHom (fun j => GL (Fin (l.d j)) ℂ) j)
  have hmem : ∀ (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) r s, xiP ι l X g r s ∈ modelPadicCoefficientField ι k := fun g r s => by
    rw [modelPadicCoefficientRep_apply]
    refine prod_mem fun j _ => ?_
    rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_apply]
    exact (hX j _ _ _).1 _ (Gm_mem ι j g)
  refine ⟨finiteDimensional_modelPadicCoefficientField ι, continuous_modelPadicCoefficientRep so ι l X, fun γ => ?_, fun g hg => ?_, fun u hu r s => ?_, ?_⟩
  · let W : ∀ j, GL (Fin (l.d j)) ℂ := fun j => (l.ξ j).toHomUnits (A.gl j γ.1)
    have hT : xiC ι l X (rationalUnitaryInclusion γ) = Ω (X * W * X⁻¹) := by
      refine Matrix.ext fun a c => ?_
      show ∏ j, _ = ∏ j, _
      refine Finset.prod_congr rfl fun j _ => ?_
      show (TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH (X j)) ((l.ξ j) (Matrix.GeneralLinearGroup.map ι.toRingHom (ModelMatrixAtEmbedding _ (rationalUnitaryInclusion γ)))) (a j) (c j) = _
      rw [Gm_rat]
      rfl
    have hρ : l.ρ γ = Ω W := by
      refine Matrix.ext fun a c => ?_
      rfl
    rw [show Matrix.reindex (eIdx l) (eIdx l) ((xiP ι l X (rationalUnitaryInclusion γ)).map ι) = xiC ι l X (rationalUnitaryInclusion γ) from
      TameTaylorWilesSystems.UnitaryDatumConstruction₂.reindexMap_transport ι (eIdx l) _, hT, hρ]
    show Ω X⁻¹ * Ω (X * W * X⁻¹) = Ω W * Ω X⁻¹
    rw [← map_mul, ← map_mul]
    congr 1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  · have h1 : ∀ j, ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι (A.φ j)) g = 1 := fun j => by
      refine Gm_one_of _ g (hg _ ((mem_placeOfEmbedding_asIdeal_iff _ _).2 ?_))
      simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p)
    calc xiP ι l X g = xiP ι l X 1 := by
          refine Matrix.ext fun r s => ?_
          rw [modelPadicCoefficientRep_apply, modelPadicCoefficientRep_apply]
          exact Finset.prod_congr rfl fun j _ => by rw [h1 j, map_one, map_one (ModelMatrixAtEmbedding (n := n) _), map_one]
      _ = 1 := map_one _
  · refine ⟨hmem u r s, ArtinGaloisProofs.CoefficientPlaceEmbedding.mem_Ol'.2 ?_⟩
    rw [modelPadicCoefficientRep_apply, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_apply]
    refine (hX j _ _ _).2.1 ?_
    rw [Gm_eq]
    exact ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup _ (valued_le_one_iff_norm_modelCompletionExtension_le_one _) _ ((UnitaryBaseChange.MatrixAlgebraFrames.mem_Kw_iff_mem_integralGL _).1 (hu _))
  · intro w₀ hw₀ h₀ kk hkk x hx y hy r s
    have hpw := hW₀ w₀ hw₀
    have hc : cP w₀ ≠ w₀ := hsplit w₀ hpw
    obtain ⟨π, hπ1, hπ2, hπT⟩ := prod_ge (p := p) w₀ hpw
    set g := unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ (2 * n + 1) kk)⁻¹ * y) with hg
    set S := (κ - 1) * kk * (2 * n + 1 - kk) / 2 with hS
    refine ⟨mul_mem (pow_mem (IntermediateField.natCast_mem _ _) _) (hmem g r s), ArtinGaloisProofs.CoefficientPlaceEmbedding.mem_Ol'.2 ?_⟩
    let fl : A.I → Prop := fun j => DefiniteUnitaryGroup.placeOfEmbedding₄ (modelPadicEmbeddingOfComplex ι (A.φ j)) ≠ w₀
    let τ' : A.I → (k →+* Ql p) := fun j =>
      if fl j then (modelPadicEmbeddingOfComplex ι (A.φ j)).comp (modelComplexConjRingHom k) else modelPadicEmbeddingOfComplex ι (A.φ j)
    have hcc : ∀ u : Pl k, cP (cP u) = u := fun u => AutomorphyLiftingStatement.cPl_cPl u
    have hpl : ∀ j, DefiniteUnitaryGroup.placeOfEmbedding₄ (modelPadicEmbeddingOfComplex ι (A.φ j)) = w₀ ∨ DefiniteUnitaryGroup.placeOfEmbedding₄ (modelPadicEmbeddingOfComplex ι (A.φ j)) = cP w₀ → DefiniteUnitaryGroup.placeOfEmbedding₄ (τ' j) = w₀ := by
      intro j hj
      by_cases h : fl j
      · simp only [τ', if_pos h]
        rw [show modelComplexConjRingHom k = (IsCMField.complexConj k).toRingEquiv.toRingHom from rfl, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj]
        rcases hj with hj | hj
        · exact absurd hj h
        · rw [hj]; exact hcc w₀
      · simp only [τ', if_neg h]
        exact not_not.1 h
    have hφ : ∀ j, A.φ j = ι.toRingHom.comp (modelPadicEmbeddingOfComplex ι (A.φ j)) := fun j => RingHom.ext fun x => by simp [modelPadicEmbeddingOfComplex]
    have hcφ : ∀ j, ι.toRingHom.comp ((modelPadicEmbeddingOfComplex ι (A.φ j)).comp (modelComplexConjRingHom k)) =
        ComplexEmbedding.conjugate (A.φ j) := fun j => RingHom.ext fun x => by
      simp [modelPadicEmbeddingOfComplex, modelComplexConjRingHom, IsCMField.complexEmbedding_complexConj]
    let act : Finset A.I := Finset.univ.filter fun j => DefiniteUnitaryGroup.placeOfEmbedding₄ (τ' j) = w₀
    have hfac : ∀ j, ‖ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) (X j) (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι (A.φ j)) g) (eIdx l r j) (eIdx l s j)‖ ≤
        if DefiniteUnitaryGroup.placeOfEmbedding₄ (τ' j) = w₀ then (‖τ' j (π : k)‖⁻¹) ^ S else 1 := by
      intro j
      split_ifs with h
      · have hG : ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι (A.φ j)) g = ArtinGaloisProofs.CoefficientPlaceEmbedding.sg (fl j) (ModelMatrixAtEmbedding (τ' j) g) := by
          unfold ArtinGaloisProofs.CoefficientPlaceEmbedding.sg
          by_cases hfl : fl j
          · simp only [τ', if_pos hfl]
            rw [← Gm_conj, conj_conj]
          · simp only [τ', if_neg hfl]
            rfl
        have ha' : ∀ i, l.a (A.φ j) i = ((κ : ℤ) - 1) * ((n : ℤ) - (i : ℕ)) := by
          intro i
          have hov := over_of ι W₀ (τ' j) (h ▸ hw₀)
          by_cases hfl : fl j
          · simp only [τ', if_pos hfl, hcφ] at hov
            have h2 := ha _ (Fin.rev i) hov
            rw [l.cj, Fin.rev_rev] at h2
            have hr : ((Fin.rev i : ℕ) : ℤ) = 2 * n - (i : ℕ) := by
              rw [Fin.val_rev]
              have := i.2
              omega
            rw [hr] at h2
            linear_combination -h2
          · simp only [τ', if_neg hfl, ← hφ] at hov
            exact ha _ i hov
        rw [hG, ← ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_tw]
        exact factor_bound unr so (τ' j) w₀ h h₀ hc ι (hX j) (fl j) κ hκ ha' π hπ1 hπ2 kk hkk x y hx hy _ _
      · have hne : ¬ (DefiniteUnitaryGroup.placeOfEmbedding₄ (modelPadicEmbeddingOfComplex ι (A.φ j)) = w₀ ∨ DefiniteUnitaryGroup.placeOfEmbedding₄ (modelPadicEmbeddingOfComplex ι (A.φ j)) = cP w₀) := fun hh => h (hpl j hh)
        rw [not_or] at hne
        rw [Gm_one_of _ g ((unitaryElementAtSplitPlace_components _ w₀ h₀ hc _).2 _ hne.1 hne.2), map_one, Matrix.one_apply]
        split_ifs <;> simp
    have hinj : Function.Injective τ' := fun a b hab => by
      have hm : ∀ j, InfinitePlace.mk (ι.toRingHom.comp (τ' j)) = j := fun j => by
        by_cases hfl : fl j
        · simp only [τ', if_pos hfl, hcφ]
          rw [InfinitePlace.mk_conjugate_eq]
          exact InfinitePlace.mk_embedding j
        · simp only [τ', if_neg hfl, ← hφ]
          exact InfinitePlace.mk_embedding j
      rw [← hm a, ← hm b, hab]
    have hP := hπT (act.image τ')
    rw [Finset.prod_image fun a _ b _ hab => hinj hab] at hP
    have hπ0 : π ≠ 0 := fun h => hπ2 (h ▸ zero_mem _)
    have hPpos : 0 < ∏ j ∈ act, ‖τ' j (π : k)‖ := Finset.prod_pos fun j _ =>
      norm_pos_iff.2 ((map_ne_zero _).2 (by simpa using hπ0))
    rw [norm_mul, norm_pow, modelPadicCoefficientRep_apply, norm_prod]
    calc ‖(Ideal.absNorm w₀.asIdeal : Ql p)‖ ^ S *
          ∏ j, ‖ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) (X j) (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι (A.φ j)) g) (eIdx l r j) (eIdx l s j)‖
        ≤ ‖(Ideal.absNorm w₀.asIdeal : Ql p)‖ ^ S *
          ∏ j, (if DefiniteUnitaryGroup.placeOfEmbedding₄ (τ' j) = w₀ then (‖τ' j (π : k)‖⁻¹) ^ S else 1) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hfac j)
            (pow_nonneg (norm_nonneg _) _)
      _ = (‖(Ideal.absNorm w₀.asIdeal : Ql p)‖ / ∏ j ∈ act, ‖τ' j (π : k)‖) ^ S := by
          rw [← Finset.prod_filter, Finset.prod_pow, Finset.prod_inv_distrib, ← mul_pow, div_eq_mul_inv]
      _ ≤ 1 := pow_le_one₀ (div_nonneg (norm_nonneg _) hPpos.le) ((div_le_one hPpos).2 hP)

end ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem

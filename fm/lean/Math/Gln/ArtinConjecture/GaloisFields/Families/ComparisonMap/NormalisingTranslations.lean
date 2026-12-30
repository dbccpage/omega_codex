import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.TranslateIdentities
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientComparisonOperators
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

section ops
variable {U : Subgroup (FiniteAdelicGL₁₁ D)} {M Mp : Type} [AddCommGroup M] [Module ℂ M] [Nontrivial M]
  [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
  {σ : Representation ℂ (GL (Fin D.N) D.K) M}

theorem orbit_finite {t : FiniteAdelicGL₁₁ D} {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (hψ : IsDoubleCosetHeckeOperator₃ D U σ t ψ) :
    (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite := by
  by_contra hinf
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  set O := MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) with hO
  let q0 : FiniteAdelicGL₁₁ D ⧸ U := t
  let f0 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U := ⟨fun _ => m, fun _ _ _ => rfl⟩
  let f1 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U := ind U m q0
  have key := fun F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U => hψ F 1
  simp only [one_mul] at key
  have h0 : ((ψ.hom f0 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) 1 = 0 := by
    rw [key]
    refine finsum_mem_eq_zero_of_infinite ?_
    refine Set.Infinite.mono ?_ hinf
    intro q hq
    exact ⟨hq, hm⟩
  have hval : ∀ q : FiniteAdelicGL₁₁ D ⧸ U, (f1 : FiniteAdelicGL₁₁ D → M) (Quotient.out q) = if q = q0 then m else 0 := fun q => by
    show (if ((Quotient.out q : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = q0 then m else 0) = _
    rw [QuotientGroup.out_eq']
  have h1 : ((ψ.hom f1 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) 1 = m := by
    rw [key, finsum_mem_congr rfl (fun q _ => hval q)]
    refine (finsum_mem_eq_sum_of_subset (t := {q0}) _ ?_ ?_).trans ?_
    · intro q hq
      have := hq.2
      simp at this ⊢
      exact this.1
    · intro q hq
      simp at hq
      subst hq
      exact MulAction.mem_orbit_self _
    · simp
  have h2 : ((ψ.hom (f0 - f1) : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) 1 = 0 := by
    rw [key]
    refine finsum_mem_eq_zero_of_infinite ?_
    refine Set.Infinite.mono ?_ (Set.Infinite.sdiff (show O.Infinite from hinf) (Set.finite_singleton q0))
    intro q hq
    refine ⟨hq.1, ?_⟩
    show m - (f1 : FiniteAdelicGL₁₁ D → M) (Quotient.out q) ≠ 0
    have hne : q ≠ q0 := hq.2
    rw [hval, if_neg hne, sub_zero]
    exact hm
  refine hm ?_
  have hs : ψ.hom (f0 - f1) = ψ.hom f0 - ψ.hom f1 := map_sub _ _ _
  rw [hs] at h2
  change ((ψ.hom f0 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) 1 - ((ψ.hom f1 : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) 1 = 0 at h2
  rw [h0, h1, zero_sub, neg_eq_zero] at h2
  exact h2

theorem exists_isHeckeOperatorOverRing {t : FiniteAdelicGL₁₁ D} {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (hψ : IsDoubleCosetHeckeOperator₃ D U σ t ψ) :
    ∃ ψp, IsHeckeOperatorOverRing D U σp t ψp := by
  have hfin := orbit_finite hψ
  have hc : ∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₁ D), ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) g =
      ∑ h ∈ hfin.toFinset, (F : FiniteAdelicGL₁₁ D → M) (g * Quotient.out h) := fun F g => by
    rw [hψ, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine ⟨mkOp U σp hfin.toFinset (fun _ => 1) Quotient.out (fun F u hu g => ?_), fun F g => ?_⟩
  · refine transfer (M := M) _ _ _ _ (fun h => g * u * Quotient.out h) (fun h => g * Quotient.out h) (fun G => ?_) F
    simp only [map_one, one_smul]
    exact ((hc G (g * u)).symm.trans ((ψ.hom G : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U).2 u hu g)).trans (hc G g)
  · rw [mkOp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [one_smul]

theorem exists_padic_isHeckeElementOperator {c : Coef B} {W0 : BasicWeightData D} {hh : RamifiedHeckeFunction D c W0} {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (hψ : IsHeckeElementOperator D U σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ) :
    ∃ ψp, IsHeckeElementOperator D U σp (fun a : c.O => (a : Ql B.p)) hh ψp := by
  by_cases hR : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D
  · obtain ⟨R0, hR1, hR2⟩ := hR
    refine ⟨mkOp U σp R0 (fun x => (hh.h x : Ql B.p)) id (fun F u hu g => ?_), fun Rs h1 h2 F g => ?_⟩
    · refine transfer (M := M) _ _ _ _ (fun x => g * u * x) (fun x => g * x) (fun G => ?_) F
      exact ((hψ R0 hR1 hR2 G (g * u)).symm.trans ((ψ.hom G : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U).2 u hu g)).trans (hψ R0 hR1 hR2 G g)
    · rw [mkOp_apply]
      refine transfer (M := M) _ _ _ _ (fun x => g * x) (fun x => g * x) (fun G => ?_) F
      exact (hψ R0 hR1 hR2 G g).symm.trans (hψ Rs h1 h2 G g)
  · exact ⟨0, fun Rs h1 h2 => absurd ⟨Rs, h1, h2⟩ hR⟩
end ops

theorem exists_isRightTranslationOverRing {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    (σ : Representation R (GL (Fin D.N) D.K) M) (u : FiniteAdelicGL₁₁ D) (hu : ∀ x ∈ U, u⁻¹ * x * u ∈ U) :
    ∃ ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ), IsRightTranslationOverRing D U σ u ψ := by
  refine ⟨mkOp U σ {()} (fun _ => 1) (fun _ => u) (fun F v hv g => ?_), fun F g => ?_⟩
  · simp only [Finset.sum_singleton, one_smul]
    rw [show g * v * u = g * u * (u⁻¹ * v * u) by simp [mul_assoc]]
    exact F.2 _ (hu v hv) _
  · rw [mkOp_apply]
    simp

section coh
variable {R G : Type} [CommRing R] [Group G]

theorem groupCohomology_map_comp_apply {A A' A'' : Rep R G} (a : A ⟶ A') (b : A' ⟶ A'') (i : ℕ)
    (x : groupCohomology A i) : ((groupCohomology.functor R G i).map (a ≫ b)).hom x =
      ((groupCohomology.functor R G i).map b).hom (((groupCohomology.functor R G i).map a).hom x) := by
  rw [Functor.map_comp]; rfl

theorem groupCohomology_map_smul_apply {A A' : Rep R G} (a : A ⟶ A') (r : R) (i : ℕ) (x : groupCohomology A i) :
    ((groupCohomology.functor R G i).map (r • a)).hom x = r • ((groupCohomology.functor R G i).map a).hom x := by
  have h1 : (groupCohomology.cochainsFunctor R G).map (r • a) = r • (groupCohomology.cochainsFunctor R G).map a := by
    ext n v
    rfl
  change (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor R G).map (r • a)) i).hom x =
    r • (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor R G).map a) i).hom x
  rw [h1]
  have h2 : HomologicalComplex.homologyMap (r • (groupCohomology.cochainsFunctor R G).map a) i =
      r • HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor R G).map a) i := by
    have h3 : (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) i).map
        (r • (groupCohomology.cochainsFunctor R G).map a) = r • (HomologicalComplex.shortComplexFunctor (ModuleCat R)
        (ComplexShape.up ℕ) i).map ((groupCohomology.cochainsFunctor R G).map a) := by ext <;> rfl
    show ShortComplex.homologyMap _ = r • ShortComplex.homologyMap _
    rw [h3, ShortComplex.homologyMap_smul]
    rfl
  rw [h2]; rfl

theorem subsingleton_groupCohomology (A : Rep R G) [Subsingleton A] (i : ℕ) : Subsingleton (groupCohomology A i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h : 𝟙 A = 0 := Rep.hom_ext (DFunLike.ext _ _ fun v => Subsingleton.elim _ _)
  have h1 := groupCohomology_map_smul_apply (𝟙 A) (0 : R) i x
  rw [zero_smul, zero_smul, ← h, CategoryTheory.Functor.map_id] at h1
  exact h1
end coh
end ArtinGaloisProofs.CoefficientComparisonOperators

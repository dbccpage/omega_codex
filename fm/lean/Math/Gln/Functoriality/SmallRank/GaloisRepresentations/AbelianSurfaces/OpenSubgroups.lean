import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace TorsionOpenStabilizers

variable {R : Subalgebra ℤ ℚ}

theorem en {g : ℕ} (A : AV R g) (β : SchemeHomOver (A.fK Qb) (A.fK Qb)) :
    ∃ (N : Fld) (_ : Algebra R N) (_ : IsScalarTower R N Qb),
    FiniteDimensional ℚ N ∧ ∃ β₀ : SchemeHomOver (A.fK N) (A.fK N), ∀ π : baseChangeScheme (AV.sp R Qb) A.f ⟶
      baseChangeScheme (AV.sp R N) A.f, π ≫ pullback.fst _ _ = pullback.fst _ _ →
      π ≫ A.fK N = A.fK Qb ≫ AV.sp N Qb → β.1 ≫ π = π ≫ β₀.1 := by
  haveI := A.ab.smooth
  haveI := A.ab.proper
  obtain ⟨T, hT, -, g₀, h₀, hq⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation A.f A.f β.1 β.2 ∅
  obtain ⟨N, hN, hTN⟩ := fld R T hT
  let e : T →+* N := T.val.toRingHom.codRestrict N (fun t => hTN _ t.2)
  obtain ⟨m, hm, hj⟩ : ∃ m : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of T),
      m ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) = Spec.map (CommRingCat.ofHom (algebraMap R N)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap N Qb)) ≫ m = specMapSubalgebraVal T := by
    refine ⟨Spec.map (CommRingCat.ofHom e), ?_, ?_⟩
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun r => Subtype.ext rfl)
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun r => rfl)
  have c : pullback.fst A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) ≫ A.f =
      (pullback.snd _ _ ≫ m) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [Category.assoc, hm]; exact pullback.condition
  obtain ⟨q, hq1, hq2⟩ : ∃ q : pullback A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) ⟶
      pullback A.f (Spec.map (CommRingCat.ofHom (algebraMap R T))),
      q ≫ pullback.fst _ _ = pullback.fst _ _ ∧ q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ m :=
    ⟨pullback.lift _ _ c, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have c' : (q ≫ g₀ ≫ pullback.fst _ _) ≫ A.f =
      pullback.snd A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) ≫ Spec.map (CommRingCat.ofHom (algebraMap R N)) := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc g₀, h₀, ← Category.assoc, hq2,
      Category.assoc, hm]
  obtain ⟨b₀, hb1, hb2⟩ : ∃ b₀ : pullback A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) ⟶
      pullback A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))),
      b₀ ≫ pullback.fst _ _ = q ≫ g₀ ≫ pullback.fst _ _ ∧ b₀ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨pullback.lift _ _ c', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨N, inferInstance, IsScalarTower.of_algebraMap_eq (fun r => rfl), hN, ⟨b₀, hb2⟩, fun π h1 h2 => ?_⟩
  have h1' : π ≫ pullback.fst A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) =
      pullback.fst A.f (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) := h1
  have h2' : π ≫ pullback.snd A.f (Spec.map (CommRingCat.ofHom (algebraMap R N))) =
      pullback.snd A.f (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap N Qb)) := h2
  have a : (π ≫ q) ≫ pullback.fst _ _ = pullback.fst _ _ := by rw [Category.assoc, hq1, h1']
  have b : (π ≫ q) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMapSubalgebraVal T := by
    rw [Category.assoc, hq2, ← Category.assoc, h2', Category.assoc, hj]
  have key := hq (π ≫ q) (π ≫ q) a b a b
  apply pullback.hom_ext
  · have := congrArg (· ≫ pullback.fst A.f (Spec.map (CommRingCat.ofHom (algebraMap R T)))) key
    simp only [Category.assoc, hq1, h1'] at this
    change (β.1 ≫ π) ≫ _ = (π ≫ b₀) ≫ _
    rw [Category.assoc, Category.assoc, h1', hb1]
    exact this.symm
  · change (β.1 ≫ π) ≫ _ = (π ≫ b₀) ≫ _
    rw [Category.assoc, Category.assoc, h2', hb2, h2', ← Category.assoc]
    exact congrArg (· ≫ _) β.2

end TorsionOpenStabilizers

theorem opn : T.DefinedOverNumberFields := fun _ _ A => ⟨TorsionOpenStabilizers.pt A, TorsionOpenStabilizers.en A⟩

end AbelianSurfaceModularity

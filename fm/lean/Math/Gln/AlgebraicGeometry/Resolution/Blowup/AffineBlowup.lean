import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.ReesGrading

open CategoryTheory AlgebraicGeometry

namespace Hironaka

universe u

variable {R : Type u} [CommRing R]

private theorem reesGen_coe_C_mul_X (I : Ideal R) (a : ↥I) :
    ((reesGen I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [reesGen_coe, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem loc_mk_eq_zero_iff {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def affineBlowup (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (reesGrading I)

theorem affineBlowup_eq (I : Ideal R) :
    affineBlowup I = AlgebraicGeometry.Proj (reesGrading I) := rfl

namespace AffineBlowup

noncomputable def toSpec (I : Ideal R) :
    affineBlowup I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (reesGrading I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((reesDegZeroEquiv I : R ≃+* ↥(reesGrading I 0)) : R →+* ↥(reesGrading I 0)))

theorem toSpec_eq (I : Ideal R) :
    toSpec I =
      AlgebraicGeometry.Proj.toSpecZero (reesGrading I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((reesDegZeroEquiv I : R ≃+* ↥(reesGrading I 0)) : R →+* ↥(reesGrading I 0))) := rfl

end AffineBlowup

noncomputable def affineBlowupChart (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGen I a))) ⟶
      affineBlowup I :=
  AlgebraicGeometry.Proj.awayι (reesGrading I) (reesGen I a) (reesGen_mem_reesGrading I a)
    Nat.one_pos

theorem affineBlowupChart_eq (I : Ideal R) (a : ↥I) :
    affineBlowupChart I a =
      AlgebraicGeometry.Proj.awayι (reesGrading I) (reesGen I a) (reesGen_mem_reesGrading I a)
        Nat.one_pos := rfl

instance instIsOpenImmersionAffineBlowupChart (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (affineBlowupChart I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (reesGrading I) (reesGen I a) (reesGen_mem_reesGrading I a)
      Nat.one_pos))

theorem opensRange_affineBlowupChart (I : Ideal R) (a : ↥I) :
    (affineBlowupChart I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (reesGrading I) (reesGen I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem iSup_proj_basicOpen_reesGen_eq_top (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (reesGrading I) (reesGen I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact reesGrading_irrelevant_le_span I

private theorem exists_mem_range_affineBlowupChart (I : Ideal R) (x : ↥(affineBlowup I)) :
    ∃ a : ↥I, x ∈ Set.range (affineBlowupChart I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesGrading I) (reesGen I a) :
          (AlgebraicGeometry.Proj (reesGrading I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesGrading I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, iSup_proj_basicOpen_reesGen_eq_top]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesGrading I) (reesGen I a) :
          (AlgebraicGeometry.Proj (reesGrading I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesGrading I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (affineBlowupChart I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (reesGrading I) (reesGen I a) :
          (AlgebraicGeometry.Proj (reesGrading I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesGrading I))) :=
    congrArg (fun U : (affineBlowup I).Opens => (U : Set ↥(affineBlowup I)))
      (opensRange_affineBlowupChart I a)
  rw [hs]
  exact ha

noncomputable def affineBlowupAffineOpenCover (I : Ideal R) : (affineBlowup I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGen I a))
  f a := affineBlowupChart I a
  idx x := (exists_mem_range_affineBlowupChart I x).choose
  covers x := (exists_mem_range_affineBlowupChart I x).choose_spec
  map_prop a := instIsOpenImmersionAffineBlowupChart I a

noncomputable def chartRingHom (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (reesGrading I) (reesGen I a) :=
  (HomogeneousLocalization.fromZeroRingHom (reesGrading I)
      (Submonoid.powers (reesGen I a))).comp
    ((reesDegZeroEquiv I : R ≃+* ↥(reesGrading I 0)) : R →+* ↥(reesGrading I 0))

theorem chartRingHom_apply (I : Ideal R) (a : ↥I) (r : R) :
    chartRingHom I a r =
      HomogeneousLocalization.fromZeroRingHom (reesGrading I) (Submonoid.powers (reesGen I a))
        (reesDegZeroEquiv I r) := rfl

private theorem val_chartRingHom (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (chartRingHom I a r) =
      Localization.mk ((reesDegZeroEquiv I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (reesGen I a))) := rfl

noncomputable instance AffineBlowup.instAlgebraChart (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :=
  RingHom.toAlgebra (chartRingHom I a)

theorem algebraMap_chart_eq (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
        (AffineBlowup.instAlgebraChart I a) =
      chartRingHom I a := rfl

theorem algebraMap_chart_apply (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
        (AffineBlowup.instAlgebraChart I a) r =
      chartRingHom I a r := rfl

theorem affineBlowupChart_comp_toSpec (I : Ideal R) (a : ↥I) :
    affineBlowupChart I a ≫ AffineBlowup.toSpec I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
            (AffineBlowup.instAlgebraChart I a))) := by
  show AlgebraicGeometry.Proj.awayι (reesGrading I) (reesGen I a) (reesGen_mem_reesGrading I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (reesGrading I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((reesDegZeroEquiv I : R ≃+* ↥(reesGrading I 0)) : R →+* ↥(reesGrading I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
            (AffineBlowup.instAlgebraChart I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem reesGen_pow_one_mem (I : Ideal R) (a : ↥I) :
    reesGen I a ^ 1 ∈ reesGrading I 1 := by
  rw [pow_one]
  exact reesGen_mem_reesGrading I a

private theorem reesGen_pow_one_mem_powers (I : Ideal R) (a : ↥I) :
    reesGen I a ^ 1 ∈ Submonoid.powers (reesGen I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def chartFrac (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (reesGrading I) (reesGen I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨reesGen I b, reesGen_mem_reesGrading I b⟩
      den := ⟨reesGen I a ^ 1, reesGen_pow_one_mem I a⟩
      den_mem := reesGen_pow_one_mem_powers I a }

theorem chartFrac_eq (I : Ideal R) (a b : ↥I) :
    chartFrac I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨reesGen I b, reesGen_mem_reesGrading I b⟩
          den := ⟨reesGen I a ^ 1, reesGen_pow_one_mem I a⟩
          den_mem := reesGen_pow_one_mem_powers I a } := rfl

theorem chartRingHom_coe_eq_chartFrac_mul (I : Ideal R) (a b : ↥I) :
    chartRingHom I a (b : R) = chartFrac I a b * chartRingHom I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    val_chartRingHom, val_chartRingHom, chartFrac_eq, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [reesGen_coe_C_mul_X, reesDegZeroEquiv_coe_coe]
  ring

theorem algebraMap_coe_eq_chartFrac_mul (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
        (AffineBlowup.instAlgebraChart I a) (b : R) =
      chartFrac I a b *
        @algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
          (AffineBlowup.instAlgebraChart I a) (a : R) :=
  chartRingHom_coe_eq_chartFrac_mul I a b

theorem map_ideal_chartRingHom (I : Ideal R) (a : ↥I) :
    Ideal.map (chartRingHom I a) I = Ideal.span {chartRingHom I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨chartFrac I a ⟨x, hx⟩, (chartRingHom_coe_eq_chartFrac_mul I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem map_ideal_algebraMap (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
          (AffineBlowup.instAlgebraChart I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
          (AffineBlowup.instAlgebraChart I a) (a : R)} :=
  map_ideal_chartRingHom I a

theorem chartRingHom_mem_nonZeroDivisors (I : Ideal R) (a : ↥I) :
    chartRingHom I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a),
      chartRingHom I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (chartRingHom I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, val_chartRingHom,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      loc_mk_eq_zero_iff] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, reesGen I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : reesGen I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [reesGen_coe_C_mul_X, reesDegZeroEquiv_coe_coe] at h1
      push_cast [reesGen_coe_C_mul_X]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, loc_mk_eq_zero_iff]
    exact ⟨⟨reesGen I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (chartRingHom I a (a : R)) z).trans hz)⟩

theorem algebraMap_mem_nonZeroDivisors (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
        (AffineBlowup.instAlgebraChart I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :=
  chartRingHom_mem_nonZeroDivisors I a

end Hironaka

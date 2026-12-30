import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.MonomialIndependence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingStatements

noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections.G

theorem derivative_minpoly_mul_mem_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] (t θ : L)
    [IsIntegrallyClosed (Algebra.adjoin K ({t} : Set L))]
    (hgen : Algebra.adjoin (IntermediateField.adjoin K ({t} : Set L)) ({θ} : Set L) = ⊤)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set L)) L]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set L)) L]
    (hθ : IsIntegral (Algebra.adjoin K ({t} : Set L)) θ) {z : L}
    (hz : IsIntegral (Algebra.adjoin K ({t} : Set L)) z) :
    aeval θ (derivative (minpoly (Algebra.adjoin K ({t} : Set L)) θ)) * z ∈
      Algebra.adjoin (Algebra.adjoin K ({t} : Set L)) ({θ} : Set L) := by
  set A := Algebra.adjoin K ({t} : Set L)
  set E := IntermediateField.adjoin K ({t} : Set L)
  have hD := traceForm_dualSubmodule_adjoin (A := A) (K := E) (L := L) hgen hθ
  have hzmem : z ∈ (Algebra.traceForm E L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have hyi : IsIntegral A y := adjoin_le_integralClosure hθ hy
    have := Algebra.isIntegral_trace (R := A) (L := E) (F := L) (hz.mul hyi)
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact Submodule.mem_one.mpr ⟨c, by simpa [Algebra.traceForm_apply] using hc⟩
  rw [hD] at hzmem
  obtain ⟨y, hy, hyz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hzmem
  have hmin : minpoly E θ = (minpoly A θ).map (algebraMap A E) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' E hθ
  have hsep : (minpoly E θ).Separable := Algebra.IsSeparable.isSeparable E θ
  have hne : aeval θ (derivative (minpoly E θ)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval E θ)
  have heq : aeval θ (derivative (minpoly E θ)) = aeval θ (derivative (minpoly A θ)) := by
    rw [hmin, derivative_map, aeval_map_algebraMap]
  rw [← heq, ← hyz, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact hy

theorem aeval_derivative_mul_mem_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] (t θ : L)
    [IsIntegrallyClosed (Algebra.adjoin K ({t} : Set L))]
    (hgen : IntermediateField.adjoin (IntermediateField.adjoin K ({t} : Set L)) ({θ} : Set L) = ⊤)
    (hθ : IsIntegral (Algebra.adjoin K ({t} : Set L)) θ)
    (p : (Algebra.adjoin K ({t} : Set L))[X]) (hp : aeval θ p = 0)
    (hp' : aeval θ (derivative p) ≠ 0)
    {z : L} (hz : IsIntegral (Algebra.adjoin K ({t} : Set L)) z) :
    aeval θ (derivative p) * z ∈ Algebra.adjoin (Algebra.adjoin K ({t} : Set L)) ({θ} : Set L) := by
  have hthE : IsIntegral (IntermediateField.adjoin K ({t} : Set L)) θ := hθ.tower_top
  have hgenA : Algebra.adjoin (IntermediateField.adjoin K ({t} : Set L)) ({θ} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hthE.isAlgebraic, hgen]; rfl
  have : FiniteDimensional (IntermediateField.adjoin K ({t} : Set L)) L := by
    have h1 : FiniteDimensional (IntermediateField.adjoin K ({t} : Set L)) (IntermediateField.adjoin (IntermediateField.adjoin K ({t} : Set L)) ({θ} : Set L)) :=
      IntermediateField.adjoin.finiteDimensional hthE
    have h3 : FiniteDimensional (IntermediateField.adjoin K ({t} : Set L)) (⊤ : IntermediateField (IntermediateField.adjoin K ({t} : Set L)) L) := hgen ▸ h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := (IntermediateField.adjoin K ({t} : Set L))) (E := L)).toLinearEquiv
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hθ hp
  have hder : aeval θ (derivative p) = aeval θ (derivative (minpoly (Algebra.adjoin K ({t} : Set L)) θ)) * aeval θ r := by
    simp [hr, derivative_mul, minpoly.aeval]
  have hm' : aeval θ (derivative (minpoly (Algebra.adjoin K ({t} : Set L)) θ)) ≠ 0 := by
    intro h; apply hp'; rw [hder, h, zero_mul]
  have hmin : minpoly (IntermediateField.adjoin K ({t} : Set L)) θ = (minpoly (Algebra.adjoin K ({t} : Set L)) θ).map (algebraMap (Algebra.adjoin K ({t} : Set L)) (IntermediateField.adjoin K ({t} : Set L))) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin K ({t} : Set L)) hθ
  have : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set L)) L := by
    have hs : IsSeparable (IntermediateField.adjoin K ({t} : Set L)) θ := by
      unfold IsSeparable
      rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hthE)]
      intro h0; apply hm'
      have := congrArg (aeval θ) h0
      rwa [hmin, derivative_map, aeval_map_algebraMap, map_zero] at this
    have h2 : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set L)) (IntermediateField.adjoin (IntermediateField.adjoin K ({t} : Set L)) ({θ} : Set L)) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hs
    have h3 : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set L)) (⊤ : IntermediateField (IntermediateField.adjoin K ({t} : Set L)) L) := hgen ▸ h2
    exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := (IntermediateField.adjoin K ({t} : Set L))) (E := L))
  have hd := derivative_minpoly_mul_mem_adjoin t θ hgenA hθ hz
  rw [hder, mul_comm (aeval θ (derivative (minpoly (Algebra.adjoin K ({t} : Set L)) θ))), mul_assoc]
  exact Subalgebra.mul_mem _ (aeval_mem_adjoin_singleton (Algebra.adjoin K ({t} : Set L)) θ) hd


theorem transcendental_algebraMap_of_constantFieldExtension {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L] (hE : PadicSections.V.IsConstantFieldExtension κ F K L) (s : F)
    (hs : Transcendental κ s) : Transcendental K (algebraMap F L s) := by
  classical
  apply PadicSections.G.AdditionalMarkingTuples.transcendental_of_linearIndependent_pow_fin
  intro N
  have hv := PadicSections.G.AdditionalMarkingTuples.linearIndependent_pow_fin_of_transcendental₂ hs N
  have hS : LinearIndependent κ
      (fun x : (Finset.univ.image (fun m : Fin N => s ^ (m : ℕ)) : Finset F) => (x : F)) :=
    by
      have hR := (linearIndepOn_id_range_iff hv.injective).mpr hv
      have hset : ((Finset.univ.image (fun m : Fin N => s ^ (m : ℕ)) : Finset F) : Set F) =
          Set.range (fun m : Fin N => s ^ (m : ℕ)) := by simp
      rw [← hset] at hR
      exact hR
  have hSK := hE.2 _ hS
  let g : Fin N → (Finset.univ.image (fun m : Fin N => s ^ (m : ℕ)) : Finset F) :=
    fun m => ⟨s ^ (m : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  have hg : Function.Injective g := fun a b h => hv.injective (congrArg Subtype.val h)
  have h2 := hSK.comp g hg
  convert h2 using 1
  funext m
  simp [g, map_pow]

theorem isIntegrallyClosed_adjoin_transcendental {K L : Type} [Field K] [Field L] [Algebra K L] (t : L)
    (ht : Transcendental K t) : IsIntegrallyClosed (Algebra.adjoin K ({t} : Set L)) :=
  IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental K t ht).toRingEquiv

theorem algebraMap_mem_adjoin_singleton {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L]
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) (s : F) :
    ∀ c ∈ Algebra.adjoin κ ({s} : Set F),
      algebraMap F L c ∈ Algebra.adjoin K ({algebraMap F L s} : Set L) := by
  intro c hmem
  induction hmem using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Algebra.self_mem_adjoin_singleton K _
  | algebraMap r => rw [hc]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem adjoin_adjoin_mem_span_range {F K L : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra F L]
    (s θ : F) : ∀ y ∈ Algebra.adjoin (Algebra.adjoin K ({algebraMap F L s} : Set L))
      ({algebraMap F L θ} : Set L), y ∈ Submodule.span K (Set.range (algebraMap F L)) := by
  intro y hy
  have hmul : ∀ a b : L, a ∈ Submodule.span K (Set.range (algebraMap F L)) →
      b ∈ Submodule.span K (Set.range (algebraMap F L)) →
      a * b ∈ Submodule.span K (Set.range (algebraMap F L)) := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u * v, map_mul _ _ _⟩
  have hA : ∀ a ∈ Algebra.adjoin K ({algebraMap F L s} : Set L),
      a ∈ Submodule.span K (Set.range (algebraMap F L)) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span ⟨s, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, map_one _⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact hmul x y hx hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span ⟨θ, rfl⟩
  | algebraMap r => exact hA r r.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy


theorem exists_integral_separable_primitive_element {κ F : Type} [Field κ] [Field F] [Algebra κ F] (s : F)
    [IsIntegrallyClosed (Algebra.adjoin κ ({s} : Set F))]
    [FiniteDimensional (IntermediateField.adjoin κ ({s} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin κ ({s} : Set F)) F] :
    ∃ θ : F, IsIntegral (Algebra.adjoin κ ({s} : Set F)) θ ∧
      IntermediateField.adjoin κ ({s, θ} : Set F) = ⊤ ∧
      aeval θ (derivative (minpoly (Algebra.adjoin κ ({s} : Set F)) θ)) ≠ 0 := by
  obtain ⟨θ0, h0⟩ := Field.exists_primitive_element (IntermediateField.adjoin κ ({s} : Set F)) F
  have halg : IsAlgebraic (Algebra.adjoin κ ({s} : Set F)) θ0 :=
    (Algebra.IsAlgebraic.isAlgebraic θ0 :
      IsAlgebraic (IntermediateField.adjoin κ ({s} : Set F)) θ0).restrictScalars _
  obtain ⟨y, hy0, hyi⟩ := halg.exists_integral_multiple
  refine ⟨y • θ0, hyi, ?_, ?_⟩
  · have hyF : (y : F) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have hyM : (y : F) ∈ IntermediateField.adjoin κ ({s} : Set F) :=
      IntermediateField.algebra_adjoin_le_adjoin κ _ y.2
    have h1 : IntermediateField.adjoin (IntermediateField.adjoin κ ({s} : Set F))
        ({y • θ0} : Set F) = ⊤ := by
      rw [eq_top_iff, ← h0, IntermediateField.adjoin_simple_le_iff]
      have hm : (y : F) ∈ IntermediateField.adjoin (IntermediateField.adjoin κ ({s} : Set F))
          ({y • θ0} : Set F) :=
        IntermediateField.algebraMap_mem _
          (⟨(y : F), hyM⟩ : IntermediateField.adjoin κ ({s} : Set F))
      have hθ := IntermediateField.mem_adjoin_simple_self
        (IntermediateField.adjoin κ ({s} : Set F)) (y • θ0)
      have he : θ0 = (y : F)⁻¹ * (y • θ0) := by
        show θ0 = (y : F)⁻¹ * ((y : F) * θ0)
        rw [← mul_assoc, inv_mul_cancel₀ hyF, one_mul]
      have hin := mul_mem (inv_mem hm) hθ
      rwa [← he] at hin
    rw [← IntermediateField.adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  · have hmin := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin κ ({s} : Set F)) hyi
    have hsep : (minpoly (IntermediateField.adjoin κ ({s} : Set F)) (y • θ0)).Separable :=
      Algebra.IsSeparable.isSeparable (IntermediateField.adjoin κ ({s} : Set F)) (y • θ0)
    have := hsep.aeval_derivative_ne_zero
      (minpoly.aeval (IntermediateField.adjoin κ ({s} : Set F)) (y • θ0))
    rwa [hmin, derivative_map, aeval_map_algebraMap] at this

theorem adjoin_adjoin_algebraMap_eq_top {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F]
    [Algebra κ K] [Algebra K L] [Algebra F L]
    (hE1 : IntermediateField.adjoin K (Set.range (algebraMap F L)) = ⊤)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (s θ : F) (hF : IntermediateField.adjoin κ ({s, θ} : Set F) = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
      ({algebraMap F L θ} : Set L) = ⊤ := by
  let I : IntermediateField κ F :=
    { Subfield.comap (algebraMap F L)
        (IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
          ({algebraMap F L θ} : Set L)).toSubfield with
      algebraMap_mem' := fun c => by
        show algebraMap F L (algebraMap κ F c) ∈
          IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
            ({algebraMap F L θ} : Set L)
        rw [hc]
        have := (IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
          ({algebraMap F L θ} : Set L)).algebraMap_mem
          (algebraMap K (IntermediateField.adjoin K ({algebraMap F L s} : Set L)) (algebraMap κ K c))
        rwa [← IsScalarTower.algebraMap_apply] at this }
  have hI : ⊤ ≤ I := by
    rw [← hF, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · show algebraMap F L x ∈
        IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L x} : Set L))
          ({algebraMap F L θ} : Set L)
      exact IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.mem_adjoin_simple_self K _⟩ :
          IntermediateField.adjoin K ({algebraMap F L x} : Set L))
    · exact IntermediateField.mem_adjoin_simple_self _ _
  have hall : ∀ y : F, algebraMap F L y ∈
      IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
        ({algebraMap F L θ} : Set L) := fun y => hI IntermediateField.mem_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap F L)) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin K ({algebraMap F L s} : Set L))
        ({algebraMap F L θ} : Set L)).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨y, rfl⟩; exact hall y
  rw [hE1] at hle
  rw [eq_top_iff]
  intro z _
  exact hle IntermediateField.mem_top


end PadicSections.G

namespace PadicSections.G.LocalCurveModels

theorem integralMultiplierIntoSpan_holds : IntegralMultiplierIntoSpan := by
  intro κ F K L _ _ _ _ _ _ _ _ _ _ _ _ hE hc s hs hfd hsep
  classical
  have ht : Transcendental K (algebraMap F L s) := PadicSections.G.transcendental_algebraMap_of_constantFieldExtension hE s hs
  have := PadicSections.G.isIntegrallyClosed_adjoin_transcendental (algebraMap F L s) ht
  have := PadicSections.G.isIntegrallyClosed_adjoin_transcendental s hs
  have := hfd
  have := hsep
  obtain ⟨θ, hθi, hgenF, hne⟩ := PadicSections.G.exists_integral_separable_primitive_element (κ := κ) s
  let φ : Algebra.adjoin κ ({s} : Set F) →+* Algebra.adjoin K ({algebraMap F L s} : Set L) :=
    ((algebraMap F L).comp (algebraMap (Algebra.adjoin κ ({s} : Set F)) F)).codRestrict _
      (fun c => PadicSections.G.algebraMap_mem_adjoin_singleton hc s c c.2)
  have hcomp : (algebraMap (Algebra.adjoin K ({algebraMap F L s} : Set L)) L).comp φ =
      (algebraMap F L).comp (algebraMap (Algebra.adjoin κ ({s} : Set F)) F) :=
    RingHom.ext fun c => rfl
  have hev : ∀ Q : Polynomial (Algebra.adjoin κ ({s} : Set F)),
      aeval (algebraMap F L θ) (Q.map φ) = algebraMap F L (aeval θ Q) := by
    intro Q
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂, hcomp]
  refine ⟨aeval θ (derivative (minpoly (Algebra.adjoin κ ({s} : Set F)) θ)), hne, ?_⟩
  intro x hx
  have hθ'i : IsIntegral (Algebra.adjoin K ({algebraMap F L s} : Set L)) (algebraMap F L θ) :=
    ⟨(minpoly (Algebra.adjoin κ ({s} : Set F)) θ).map φ, (minpoly.monic hθi).map φ, by
      rw [← aeval_def, hev, minpoly.aeval, map_zero]⟩
  have hgenL := PadicSections.G.adjoin_adjoin_algebraMap_eq_top hE.1 hc s θ hgenF
  have hmem := PadicSections.G.aeval_derivative_mul_mem_adjoin (algebraMap F L s) (algebraMap F L θ) hgenL hθ'i
    ((minpoly (Algebra.adjoin κ ({s} : Set F)) θ).map φ)
    (by rw [hev, minpoly.aeval, map_zero])
    (by rw [derivative_map, hev]; exact (_root_.map_ne_zero _).mpr hne) hx
  rw [derivative_map, hev] at hmem
  exact PadicSections.G.adjoin_adjoin_mem_span_range s θ _ hmem

end PadicSections.G.LocalCurveModels

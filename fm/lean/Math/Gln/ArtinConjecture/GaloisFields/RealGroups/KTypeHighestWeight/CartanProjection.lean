import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

theorem conjEmbedding_conjEmbedding_eq₂ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem conjEmbedding_ne_self₂ (ι : D.K →+* ℂ) : cj D ι ≠ ι := by
  intro h
  let e : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  apply IsTotallyComplex.complexEmbedding_not_isReal e
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have := congrArg (fun f : D.K →+* ℂ => f (IntermediateField.inclusion D.hEK x)) h
  simpa [cj, e, NumberField.ComplexEmbedding.conjugate_coe_eq] using this

def pp : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D where
  toFun X := fun ι => (1/2 : ℂ) • (X ι - X (cj D ι))
  map_add' X Y := by funext ι; simp only [Pi.add_apply, smul_sub, smul_add]; abel
  map_smul' c X := by funext ι; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm c]

theorem pp_apply_eq_half_smul_sub (X : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) : pp D X ι = (1/2 : ℂ) • (X ι - X (cj D ι)) := rfl

theorem cartanProjection_eq_zero_of_conj_invariant (X : ComplexLieAlgebraCoordinates D) (h : ∀ ι, X (cj D ι) = X ι) : pp D X = 0 := by
  funext ι; simp [pp_apply_eq_half_smul_sub, h]

theorem cartanProjection_comp_adjoint (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) :
    pp D ∘ₗ adL D k = adL D k ∘ₗ pp D := by
  apply LinearMap.ext; intro X; funext ι
  simp only [LinearMap.comp_apply, pp_apply_eq_half_smul_sub, adL, LinearMap.coe_mk, AddHom.coe_mk, ad, (hk ι).1]
  simp [Matrix.mul_sub, Matrix.sub_mul]

theorem pp_rv_eq_self (j : DworkFamily.St.Qb →+* ℂ) (p : PositiveRootIndex₂ D j) : pp D (rv D j p) = rv D j p := by
  obtain ⟨⟨q, a, b⟩, hq⟩ := p
  funext ι
  have hne := conjEmbedding_ne_self₂ D q
  have hq2 : cj D (cj D q) = q := conjEmbedding_conjEmbedding_eq₂ D q
  rw [pp_apply_eq_half_smul_sub]
  by_cases h1 : ι = q
  · subst h1
    simp only [rv, if_true, if_neg hne, if_neg (Ne.symm hne)]
    module
  · by_cases h2 : ι = cj D q
    · subst h2
      simp only [rv, if_neg h1, if_true, hq2, if_neg hne]
      module
    · have h3 : cj D ι ≠ q := by
        intro h; apply h2; rw [← h, conjEmbedding_conjEmbedding_eq₂]
      have h4 : cj D ι ≠ cj D q := by
        intro h; apply h1; have := congrArg (cj D) h; rwa [conjEmbedding_conjEmbedding_eq₂, conjEmbedding_conjEmbedding_eq₂] at this
      simp only [rv, if_neg h1, if_neg h2, if_neg h3, if_neg h4, sub_zero, smul_zero]

theorem pp_nvec_eq_self (j : DworkFamily.St.Qb →+* ℂ) (m : Fin D.β) : pp D (positiveRootVector D j m) = positiveRootVector D j m := by
  unfold positiveRootVector; split_ifs
  · exact pp_rv_eq_self D j _
  · exact map_zero _

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

def Core : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D),
  ∃ L : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) →ₗ[ℂ] ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D),
    L (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j)) =
      exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)) ∧
    ∀ k, InUnitaryCompactSubgroup D k → L ∘ₗ exteriorPower.map D.β (adL D k) = exteriorPower.map (D.β + 1) (adL D k) ∘ₗ L

theorem exteriorPower_map_pp_eq_zero_of_mem_Kid {B : Base} (D : Datum B) (m : ℕ) (y : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D)) (hy : y ∈ Kid D m) :
    exteriorPower.map m (pp D) y = 0 := by
  have : Kid D m ≤ LinearMap.ker (exteriorPower.map m (pp D)) := by
    unfold Kid
    rw [Submodule.span_le]
    rintro _ ⟨X, ⟨i, hi⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, exteriorPower.map_apply_ιMulti]
    apply AlternatingMap.map_coord_zero _ i
    simp [cartanProjection_eq_zero_of_conj_invariant D (X i) hi]
  exact this hy

theorem wedgeRaisingMap_of_core (h : Core) : WedgeRaisingMap := by
  unfold WedgeRaisingMap
  intro B D j t
  obtain ⟨L1, h1, h2⟩ := h D j t
  refine ⟨L1 ∘ₗ exteriorPower.map D.β (pp D), ?_, ?_, ?_⟩
  · have : (pp D) ∘ positiveRootVector D j = positiveRootVector D j := funext (pp_nvec_eq_self D j)
    simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, this, h1]
  · intro k hk
    rw [LinearMap.comp_assoc, ← exteriorPower.map_comp, cartanProjection_comp_adjoint D k hk, exteriorPower.map_comp,
      ← LinearMap.comp_assoc, h2 k hk, LinearMap.comp_assoc]
  · intro y hy
    simp only [LinearMap.comp_apply, exteriorPower_map_pp_eq_zero_of_mem_Kid D _ y hy, map_zero]
    exact Submodule.zero_mem _

end ArtinGaloisProofs.KTypeHighestWeight

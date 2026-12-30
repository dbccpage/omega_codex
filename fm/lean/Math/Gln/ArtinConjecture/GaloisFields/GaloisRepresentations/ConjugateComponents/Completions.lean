import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.HomOfRestrictions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open LocalCorrespondence (lf WD)

section loc
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def sig {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) : K →+* (lf v).Kb :=
  e.b.symm.toRingHom.comp ((algebraMap (lf w).K (lf w).Kb).comp (algebraMap K (lf w).K))

theorem sig_comp {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) :
    (sig e).comp (algebraMap F K) = (algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K) := by
  ext a
  show e.b.symm (algebraMap (lf w).K (lf w).Kb (algebraMap K (lf w).K (algebraMap F K a))) = _
  rw [← he a, ← e.comm, RingEquiv.symm_apply_apply]
  rfl

theorem span_mem {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) (z : (lf w).K) :
    e.b.symm (algebraMap (lf w).K (lf w).Kb z) ∈ Submodule.span (lf v).K (Set.range (sig e)) := by
  let _ : Module (lf v).K (lf w).K := Module.compHom (lf w).K e.f
  have _ : ContinuousSMul (lf v).K (lf w).K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  let b := Module.finBasis F K
  let S := Submodule.span (lf v).K (Set.range fun i => algebraMap K (lf w).K (b i))
  have _ : FiniteDimensional (lf v).K S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hS : IsClosed (S : Set (lf w).K) := S.closed_of_finiteDimensional
  have hsub : Set.range (algebraMap K (lf w).K) ⊆ S := by
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : algebraMap K (lf w).K (b.repr y i • b i) =
        (algebraMap F (lf v).K (b.repr y i)) • algebraMap K (lf w).K (b i) := by
      show _ = e.f _ * _
      rw [he, Algebra.smul_def, map_mul]
    rw [this]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz : z ∈ S := closure_minimal hsub hS (HeightOneSpectrum.denseRange_algebraMap K w z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
  rw [← hc, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : e.b.symm (algebraMap (lf w).K (lf w).Kb (c i • algebraMap K (lf w).K (b i))) = c i • sig e (b i) := by
    have h1 : c i • algebraMap K (lf w).K (b i) = e.f (c i) * algebraMap K (lf w).K (b i) := rfl
    rw [h1, map_mul, ← e.comm, map_mul, RingEquiv.symm_apply_apply, Algebra.smul_def]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, rfl⟩)

omit [Algebra F K] in
theorem in_L {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (z : (lf v).Kb)
    (hz : z ∈ Submodule.span (lf v).K (Set.range (sig e))) :
    ∃ t : (lf w).K, e.b.symm (algebraMap (lf w).K (lf w).Kb t) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact ⟨algebraMap K _ y, rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by simp⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨e.f r * a, ?_⟩
    rw [map_mul, map_mul, ← e.comm, RingEquiv.symm_apply_apply, Algebra.smul_def]

theorem exists_algebraMap_eq_of_over (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) (z : (lf w').K) :
    ∃ t : (lf w).K, e.b (e'.b.symm (algebraMap (lf w').K (lf w').Kb z)) = algebraMap (lf w).K (lf w).Kb t := by
  have := hG
  have h2 : Submodule.span (lf v).K (Set.range (sig e')) ≤ Submodule.span (lf v).K (Set.range (sig e)) := by
    apply Submodule.span_le.2
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := range_sub _ (sig e) (sig e') (sig_comp e he) (sig_comp e' he') y
    exact Submodule.subset_span ⟨z, hz⟩
  obtain ⟨t, ht⟩ := in_L e _ (h2 (span_mem e' he' z))
  exact ⟨t, by rw [← ht, RingEquiv.apply_symm_apply]⟩

example (hG : IsGalois F K) : IsGaloisGroup (K ≃ₐ[F] K) (𝓞 F) (𝓞 K) := by
  have := hG
  infer_instance
end loc
end ArtinGaloisProofs.e_conj

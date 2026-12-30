import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertObjects
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

instance borelK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

theorem sig_delta : Q.σ Q.δv = -Q.δv := by
  unfold QL.δv
  rw [Q.ext, G.δσ, map_neg]

theorem conj_embedding_eq (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem nonsplitDelta_ne_zero : Q.δv ≠ 0 := by
  unfold QL.δv
  exact (map_ne_zero _).2 G.δne

theorem two_ne : (2 : Q.x.K) ≠ 0 := by
  have h : algebraMap k Q.x.K 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
  rwa [map_ofNat] at h

theorem decomp (z : Q.x.K) : ∃ a b : Q.y.K, Q.e.f a + Q.δv * Q.e.f b = z := by
  letI := Q.e.f.toAlgebra
  have hd : Module.finrank Q.y.K Q.x.K = 2 := Q.deg2
  have li : LinearIndependent Q.y.K ![(1 : Q.x.K), Q.δv] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
    change Q.e.f s + Q.e.f t * Q.δv = 0 at h
    by_cases ht : t = 0
    · subst ht
      simp only [map_zero, zero_mul, add_zero] at h
      exact ⟨(map_eq_zero_iff _ Q.e.f.injective).1 h, rfl⟩
    · exfalso
      have het : Q.e.f t ≠ 0 := (map_ne_zero_iff _ Q.e.f.injective).2 ht
      have hδ : Q.δv = Q.e.f (-s / t) := by
        rw [map_div₀, map_neg]
        field_simp
        linear_combination h
      have h1 := conj_embedding_eq Q (-s / t)
      rw [← hδ, sig_delta] at h1
      have : (2 : Q.x.K) * Q.δv = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact two_ne Q h2
      · exact nonsplitDelta_ne_zero Q h2
  have hsp : Submodule.span Q.y.K (Set.range ![(1 : Q.x.K), Q.δv]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp [hd])
  have hz : z ∈ Submodule.span Q.y.K (Set.range ![(1 : Q.x.K), Q.δv]) := hsp ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
    Submodule.mem_span_pair] at hz
  obtain ⟨a, b, hab⟩ := hz
  refine ⟨a, b, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hab
  rw [← hab]
  change Q.e.f a + Q.δv * Q.e.f b = Q.e.f a + Q.e.f b * Q.δv
  ring

end ArtinGaloisProofs.QuadraticExtensionCoordinates

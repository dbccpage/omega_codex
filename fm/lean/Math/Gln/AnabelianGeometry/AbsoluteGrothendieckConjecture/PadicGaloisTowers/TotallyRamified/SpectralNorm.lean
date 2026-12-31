import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem inv_prime_mem_and_one_lt_norm : (p : ℂ_[p])⁻¹ ∈ completedMaxUnramified p ∧ 1 < ‖(p : ℂ_[p])⁻¹‖ := by
  refine ⟨inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, padicComplex_norm_prime₄, inv_inv]
  exact_mod_cast hp.out.one_lt

theorem norm_eq_spectralNorm_completedMaxUnramified (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    (y : E) : ‖(y : ℂ_[p])‖ = spectralNorm (completedMaxUnramified p) E y := by
  let : NontriviallyNormedField (completedMaxUnramified p) :=
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ (completedMaxUnramified p) _ inv_prime_mem_and_one_lt_norm.1 inv_prime_mem_and_one_lt_norm.2
  have : CompleteSpace (completedMaxUnramified p) := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed _ (completedMaxUnramified_closed p)
  have : IsUltrametricDist (completedMaxUnramified p) := IsUltrametricDist.subtype _
  have : Algebra.IsAlgebraic (completedMaxUnramified p) E := Algebra.IsAlgebraic.of_finite _ E
  have h := spectralNorm_unique_field_norm_ext (K := completedMaxUnramified p) (L := E)
    (f := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue (algebraMap E ℂ_[p])) (fun x => rfl) y
  exact h

theorem norm_minpoly_coeff_le_one (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    (y : E) (hy : ‖(y : ℂ_[p])‖ ≤ 1) (n : ℕ) :
    ‖(((minpoly (completedMaxUnramified p) y).coeff n : completedMaxUnramified p) : ℂ_[p])‖ ≤ 1 := by
  have hm : (minpoly (completedMaxUnramified p) y).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
  rw [norm_eq_spectralNorm_completedMaxUnramified E y] at hy
  exact (spectralValue_le_one_iff hm).1 hy n

theorem exists_norm_pow_finrank_eq_norm (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    (y : E) (hy : y ≠ 0) :
    ∃ x ∈ completedMaxUnramified p, x ≠ 0 ∧ ‖(y : ℂ_[p])‖ ^ Module.finrank (completedMaxUnramified p) E = ‖x‖ := by
  have hi : IsIntegral (completedMaxUnramified p) y := Algebra.IsIntegral.isIntegral y
  obtain ⟨m, hm⟩ := minpoly.degree_dvd hi
  set c := (minpoly (completedMaxUnramified p) y).coeff 0 with hc
  have hc0 : c ≠ 0 := minpoly.coeff_zero_ne_zero hi hy
  have hd : 0 < (minpoly (completedMaxUnramified p) y).natDegree := minpoly.natDegree_pos hi
  have h1 : ‖(y : ℂ_[p])‖ ^ (minpoly (completedMaxUnramified p) y).natDegree = ‖(c : ℂ_[p])‖ := by
    let : NontriviallyNormedField (completedMaxUnramified p) :=
      AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ (completedMaxUnramified p) _ inv_prime_mem_and_one_lt_norm.1 inv_prime_mem_and_one_lt_norm.2
    have : CompleteSpace (completedMaxUnramified p) := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed _ (completedMaxUnramified_closed p)
    have : IsUltrametricDist (completedMaxUnramified p) := IsUltrametricDist.subtype _
    have : Algebra.IsAlgebraic (completedMaxUnramified p) E := Algebra.IsAlgebraic.of_finite _ E
    have h2 := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (completedMaxUnramified p) E y
    have h3 : ‖(y : ℂ_[p])‖ = ‖c‖ ^ (1 / (minpoly (completedMaxUnramified p) y).natDegree : ℝ) :=
      (norm_eq_spectralNorm_completedMaxUnramified E y).trans h2
    rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    rw [one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
    rfl
  refine ⟨(c : ℂ_[p]) ^ m, pow_mem c.2 m, pow_ne_zero _ (by exact_mod_cast hc0), ?_⟩
  rw [hm, pow_mul, h1, norm_pow]

theorem normPowFinrankMemValueGroup_holds : normPowFinrankMemValueGroup p := by
  intro E hE z hz hz0
  have h := exists_norm_pow_finrank_eq_norm E ⟨z, hz⟩ (fun h => hz0 (congrArg Subtype.val h))
  exact h

end AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

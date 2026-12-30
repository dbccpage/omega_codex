import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.MeasureRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {u : D.B.PrimesAboveP D.K.K}

theorem point_lift (R B K : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field K] [IsAlgClosed K] [Algebra R B] [Algebra R K] [FaithfulSMul R B] [FaithfulSMul R K]
    [Algebra.IsIntegral R B] : Nonempty (B →ₐ[R] K) := ⟨IsAlgClosed.lift⟩

theorem point_integral {B : Type} [IsLocalRing R] [CommRing B] [IsCNL B] [Algebra R B] [Algebra.IsIntegral R B] {C : CompleteFieldOverPadicComplex p} {ι : R →+* C}
    (ker : RingHom.ker (algebraMap R B) ≤ RingHom.ker ι) (pt : IsPoint ι) : ∃ ι' : B →+* C, IsPoint ι' ∧ ι'.comp (algebraMap R B) = ι := by
  obtain ⟨f, e⟩ : ∃ f : B →+* C, f.comp (algebraMap R B) = ι := by
    have := RingHom.ker_isPrime ι
    obtain ⟨Q, -, _, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ι) (⊥ : Ideal B) ker
    have : Q.LiesOver (RingHom.ker ι) := ⟨e.symm⟩
    let _ := ι.kerLift.toAlgebra
    have := (faithfulSMul_iff_algebraMap_injective (R ⧸ RingHom.ker ι) C).2 ι.kerLift_injective
    obtain ⟨g⟩ := point_lift (R ⧸ RingHom.ker ι) (B ⧸ Q) C
    exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => g.commutes (Ideal.Quotient.mk _ r)⟩
  obtain ⟨M, ρ, h0, h1, bd⟩ := pt
  have le (a) : ‖ι a‖ ≤ 1 := not_lt.1 fun h => (pow_unbounded_of_one_lt M h).elim fun k l => l.not_ge (by simpa using bd 0 (a ^ k))
  have lt (a) (m : a ∈ maximalIdeal R) : ‖ι a‖ < 1 := by
    obtain ⟨k, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := 1) (by simp)).exists
    exact lt_of_pow_lt_pow_left₀ k zero_le_one (by simpa using (bd k _ (Ideal.pow_mem_pow m k)).trans_lt l)
  have one (b) : ‖f b‖ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral
    ((Algebra.IsIntegral.isIntegral (R := R) b).map_of_comp_eq (ι.codRestrict (NormedField.valuation (K := C)).integer le) f e.symm)
  let P := (maximalIdeal _).comap (f.codRestrict (NormedField.valuation (K := C)).integer one)
  have mem (b) : b ∈ P ↔ ‖f b‖ < 1 := Valuation.Integer.not_isUnit_iff_valuation_lt_one
  have mx : P.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R) P <| by
    rw [← (maximalIdeal.isMaximal R).eq_of_le (J := P.comap (algebraMap R B)) (Ideal.IsPrime.ne_top inferInstance) fun a m => (mem _).2 (by subst e; exact lt a m)]
    infer_instance
  exact ⟨f, isPoint_of_norm one fun b m => (mem b).1 ((eq_maximalIdeal mx).ge m), e⟩

theorem exists_point_finite {R' : Type} [IsCNL R] [CommRing R'] [IsCNL R'] [IsAlgClosed (ResidueField R)] (j : R →+* R') [IsLocalHom j] (fin : j.Finite)
    {C : CompleteFieldOverPadicComplex p} {ι : 𝕆 R →+* C} (pt : IsPoint ι) (le : RingHom.ker j ≤ RingHom.ker (restrictToBase ι)) :
    ∃ ι' : 𝕆 R' →+* C, IsPoint ι' ∧ ι'.comp (𝕆.map j) = ι := by
  have i : RingHom.ker (𝕆.map j) ≤ RingHom.ker ι := fun x (e : _ = _) => Ideal.map_le_of_le_comap (f := algebraMap R (𝕆 R)) (K := RingHom.ker ι) le <|
    𝕆.mem_map_iff.2 fun k => by rw [RingHom.mem_ker, ← 𝕆.coeff_map, e, (𝕆.isLinear_coeff k).map_zero]
  obtain ⟨m, b, h⟩ := RankInduction₂.Purity₃.FaceLemmas.MeasureRelations.span_ser j fin
  let _ := (𝕆.map j).toAlgebra
  have : Module.Finite (𝕆 R) (𝕆 R') := .of_surjective (Fintype.linearCombination (𝕆 R) fun i => algebraMap R' (𝕆 R') (b i)) fun x => (h x).imp fun y e => by
    rw [e, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  exact point_integral i pt

end ArtinAllFields.EF.Companions₂

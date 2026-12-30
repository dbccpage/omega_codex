import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbeddingData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerMaxNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerQuotientNormCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNormPullback

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

abbrev gaussNontriviallyNormedField : NontriviallyNormedField (polydiscGaussField S) :=
  { (inferInstance : NormedField (polydiscGaussField S)) with
    non_trivial := by
      refine ⟨(polyToGaussField S (MvPolynomial.C (p : Cp)))⁻¹, ?_⟩
      rw [norm_inv, norm_φ_C, S.norm_p, inv_inv]
      exact_mod_cast hp.out.one_lt }

theorem kummerFieldEmbedding_j (hW : W4Norm S) (n : ℕ) (y : AddMonoidAlgebra (S.PolydiscTateAlgebra ⊤) ↥(S.lat n))
    (h : groupRingToLimitAlgebra S ⊤ n y ∈ S.A n ⊤) :
    kummerFieldEmbedding S n hW ⟨groupRingToLimitAlgebra S ⊤ n y, h⟩ =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.mapRingHom _ (tateToGaussField S) y) :=
  kummerQuotientEmbedding_j S ⊤ (smallSubgroupInLattice S n) (tateToGaussField S) (expLin_lin_mem_OP_top S n) (gaussExpCharacter S n) hW
    (hTg_closure S) (kummer_unit_eq_psi_expInTateRing S n) y h

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem supNormMultiplicative_holds : KummerSupNormMultiplicative S := by
  intro hW
  refine supNormMultiplicative_of_embedding S hW (fun n hT => ?_) hW
  let := gaussNontriviallyNormedField S
  have hF : IsField (AddMonoidAlgebra (polydiscGaussField S) ↥(S.lat n) ⧸ kummerRelationIdeal S (smallSubgroupInLattice S n) (gaussExpCharacter S n)) :=
    isField_quotient_gaussKummerIdeal S hW n
  have : Finite (↥(S.lat n) ⧸ smallSubgroupInLattice S n) := finite_lat_quotient_closure_small S n
  refine ⟨polydiscGaussField S, AddMonoidAlgebra (polydiscGaussField S) ↥(S.lat n) ⧸ kummerRelationIdeal S (smallSubgroupInLattice S n) (gaussExpCharacter S n),
    inferInstance, inferInstance, inferInstance, hF.toField, inferInstance,
    finiteDimensional_quotient_kummerRelationIdeal S (smallSubgroupInLattice S n) (gaussExpCharacter S n),
    kummerMaxNorm S (smallSubgroupInLattice S n) (gaussExpCharacter S n) (norm_gaussExpCharacter S n), kummerFieldEmbedding S n hW,
    kummerMaxNorm_one S (smallSubgroupInLattice S n) (gaussExpCharacter S n) (norm_gaussExpCharacter S n),
    isNonarchimedean_kummerMaxNorm S (smallSubgroupInLattice S n) (gaussExpCharacter S n) (norm_gaussExpCharacter S n),
    kummerMaxNorm_smul S (smallSubgroupInLattice S n) (gaussExpCharacter S n) (norm_gaussExpCharacter S n),
    kummerFieldEmbedding_injective S n hW, fun x => ?_⟩
  have hxr : (x : S.Ainf) ∈ (groupRingToLimitAlgebra S ⊤ n).range := by rw [groupRingToLimitAlgebra_range]; exact x.2
  obtain ⟨y, hy⟩ := hxr
  have hx : x = ⟨groupRingToLimitAlgebra S ⊤ n y, hy ▸ x.2⟩ := Subtype.ext hy.symm
  rw [hx, kummerFieldEmbedding_j, kummerMaxNorm_mk]
  exact qnorm_groupRingToLimitAlgebra_eq_sup S hW (tateToGaussField S) (norm_ψ S) (expLin_lin_mem_OP_top S n) (gaussExpCharacter S n) (kummer_unit_eq_psi_expInTateRing S n) y

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

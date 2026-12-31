import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Pointwise
namespace ArtinAllFieldsLemmas.KatzMeasureStandardData
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime] (B : Base p)

theorem gal_fieldE : (fieldE B).fixingSubgroup = B.E.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨B.E.toSubgroup, B.E.isClosed⟩

theorem alg (h : B.IsStd) :
    ∃ j : ℂ ≃+* PadicAlgCl p, B.ι = (algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom := by
  let a := algebraMap (PadicAlgCl p) ℂ_[p]
  exact ⟨(B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr (SetLike.ext' h.range))).trans
    a.rangeRestrictFieldEquiv.symm,
    RingHom.ext fun z => (a.rangeRestrictFieldEquiv_apply_symm_apply
      ((B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr (SetLike.ext' h.range))) z)).symm⟩

theorem quad : Module.finrank ℚ (fieldE B) = 2 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, gal_fieldE, B.index]

theorem embOf_ne (g : GQ) : K.embOf (fieldE B) (Qb.conj * g) ≠ K.embOf (fieldE B) g := fun e => by
  have m : (Qb.conj * g)⁻¹ * g ∈ B.E.toSubgroup := (gal_fieldE B).le (ArtinSoluble.Z.Std.embOf_eq.1 e)
  have hm := (Subgroup.mul_mem_iff_of_index_two B.index).1 m
  rw [inv_mem_iff] at hm
  exact iff_not_self (hm.symm.trans (ArtinSoluble.Z.Std.conj_mul B g))

theorem imag [NumberField (fieldE B)] : IsTotallyComplex (fieldE B) :=
  ⟨fun w => InfinitePlace.isComplex_iff.2 fun hr => by
    obtain ⟨g, hg⟩ := ArtinSoluble.Z.Std.embOf_surjective (k := fieldE B) w.embedding
    rw [← hg, ComplexEmbedding.isReal_iff, ArtinSoluble.Z.Std.conjugate_embOf] at hr
    exact embOf_ne B g hr⟩

theorem norm_mem (g : GQ) (x : AlgebraicIntegers₃) : x ∈ (B.inducedPlace g).ideal ↔ ‖B.ι (Qb.toC (g (x : Qb)))‖ < 1 := by
  rw [← B.coe_emb, UniformSpace.Completion.norm_coe]
  exact B.ind_inducedPlace g x

theorem under_ne :
    ¬ (B.inducedPlace 1).ideal.under (𝓞 (fieldE B)) ≤ (B.inducedPlace Qb.conj).ideal.under (𝓞 (fieldE B)) := by
  intro le
  have m1 := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 (fieldE B)) (B.inducedPlace 1).ideal
  have m2 := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 (fieldE B)) (B.inducedPlace Qb.conj).ideal
  obtain ⟨g, hg, e⟩ := FrobeniusInertiaGalois₂.trans_primes (fieldE B) (B.inducedPlace 1).ideal (B.inducedPlace Qb.conj).ideal
    (m1.eq_of_le m2.ne_top le)
  have eg : g • B.inducedPlace 1 = Qb.conj⁻¹ • B.inducedPlace 1 := by
    rw [← B.inducedPlace_mul, one_mul]
    exact (QPlace.ext e).symm
  have hD : Qb.conj * g ∈ (B.inducedPlace 1).D :=
    QPlace.mem_D.2 (by rw [mul_smul, eg, smul_inv_smul])
  exact (ArtinSoluble.Z.Std.conj_mul B g).1 (B.split _ (B.char_inducedPlace 1) hD) ((gal_fieldE B).le hg)

theorem split [NumberField (fieldE B)] : ∃ x : 𝓞 (fieldE B), ‖B.ι (embE B x)‖ < 1 ∧
    1 ≤ ‖B.ι (ComplexEmbedding.conjugate (embE B) x)‖ := by
  by_contra! hx
  refine under_ne B fun x hm => ?_
  have h1 : ‖B.ι (embE B x)‖ < 1 := (norm_mem B 1 _).1 (Ideal.mem_comap.1 hm)
  refine Ideal.mem_comap.2 ((norm_mem B _ _).2 ?_)
  have h2 := hx x h1
  rw [ComplexEmbedding.conjugate_coe_eq] at h2
  rw [Qb.toComplex_conj]
  exact h2

end ArtinAllFieldsLemmas.KatzMeasureStandardData

open ArtinAllFieldsLemmas.KatzMeasureStandardData in
theorem ArtinAllFieldsProofs.Z.G.stdOfBaseAll_holds : ArtinAllFieldsProofs.Z.G.StdOfBaseAll := by
  unfold ArtinAllFieldsProofs.Z.G.StdOfBaseAll ArtinAllFieldsProofs.Z.G.StdOfBase
  intro p _ B _ h
  exact ⟨alg B h, B.odd, quad B, imag B, split B⟩

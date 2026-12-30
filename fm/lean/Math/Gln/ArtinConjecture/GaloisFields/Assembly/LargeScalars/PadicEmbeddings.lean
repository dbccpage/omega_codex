import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LargeCoefficientField
open DworkFamily.St (Fld Qb AbsGaloisRat Gal Ql Rep IsRep)
open ArtinGalois.Data

lemma psi_fin {p : ℕ} [Fact p.Prime] (k : Fld) (ψ : Rep p 1) (h : IsRep k ψ) :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ Gal k, (ψ g).val 0 0 ∈ E := by
  obtain ⟨E, hE, hv⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := k) (ρ := ψ) h
  exact ⟨E, hE, fun g hg => hv g hg 0 0⟩

lemma emb_fin {p : ℕ} [Fact p.Prime] (K : Fld) [FiniteDimensional ℚ K] :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ τ : Qb →+* Ql p, ∀ x ∈ K, τ x ∈ E := by
  let b := Module.finBasis ℚ K
  let S : Set (Ql p) := ⋃ i, ((minpoly ℚ ((b i : K) : Qb)).rootSet (Ql p) : Set (Ql p))
  have hS : S.Finite := Set.finite_iUnion fun i => Polynomial.rootSet_finite _ _
  have : Finite S := hS.to_subtype
  let E := IntermediateField.adjoin ℚ_[p] S
  have hE : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, hE, fun τ x hx => ?_⟩
  have hb : ∀ i, τ ((b i : K) : Qb) ∈ E := fun i => by
    apply IntermediateField.subset_adjoin
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    have h0 := minpoly.aeval ℚ ((b i : K) : Qb)
    rw [show τ ((b i : K) : Qb) = τ.toRatAlgHom ((b i : K) : Qb) from rfl, Polynomial.aeval_algHom_apply, h0,
      map_zero]
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : K) : Qb) := by
    calc x = ((⟨x, hx⟩ : K) : Qb) := rfl
      _ = ((∑ i, b.repr ⟨x, hx⟩ i • b i : K) : Qb) := by rw [b.sum_repr]
      _ = _ := by simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
  rw [hx', map_sum]
  refine sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact E.mul_mem (SubfieldClass.ratCast_mem E _) (hb i)

lemma fd_F {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8) : FiniteDimensional ℚ d9.F := by
  obtain ⟨h0, hs⟩ := d9.tower
  unfold I9.F
  obtain h | ⟨k, hk⟩ : d9.m = 0 ∨ ∃ k, d9.m = k + 1 := by cases d9.m <;> simp
  · rw [h, h0]
    have := d7.st2.1.2.1
    have := d7.st3.1.2.1
    have := d1.fdQ
    unfold I7.frakKPlus
    infer_instance
  · rw [hk]
    exact (hs k (by rw [hk]; omega)).1.2.1

lemma fd_K {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8) : FiniteDimensional ℚ d9.K := by
  have := fd_F d9
  have := d1.fdL
  have := ArtinGaloisProofs.b1_b21.fd_cyc p (Fact.out : p.Prime).pos
  unfold I9.K Kf
  infer_instance

end ArtinGaloisProofs.LargeCoefficientField

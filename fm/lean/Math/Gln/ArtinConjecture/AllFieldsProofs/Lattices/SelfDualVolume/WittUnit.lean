import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.VolumeConstantIntegral
import Gln.ArtinConjecture.AllFieldsProofs.Lattices.SelfDualVolume.DualLatticeVolume
import Gln.ArtinConjecture.AllFieldsProofs.Lattices.SelfDualVolume.WittSquareRoot
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.PadicEmbeddingProduct
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ImaginaryQuadraticField
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Topology
open ArtinSoluble.X.Katz
open ArtinSoluble.C.Zeta.Flip.ThetaClass (HaarVolumes.ab)
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open scoped Classical
namespace ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n]

theorem head (hs : Std ι E ιE) {X : ArtinSoluble.Z.K.CMTypeData E p} (hX : IsStdX ι E ιE X) (B : MatrixCoordinates₂.Bases E K n 1) :
    w0 ι ιE B X ∈ ArtinSoluble.Z.K.Witt p ∧ cA ιE B X * B.vol (EmbeddingInducedPlaces ι E ιE) ≠ 0 := by
  obtain ⟨hι, hΦ, -⟩ := hX
  obtain ⟨j, hj⟩ := hs.alg
  have : IsTotallyComplex E := hs.imag
  obtain ⟨x, hx1, hx2⟩ := hs.split
  obtain ⟨ne, two⟩ := ArtinAllFieldsLemmas.KatzImaginaryQuadraticField.two_emb hs.quad ιE
  have unr : ¬ (p : ℤ) ∣ NumberField.discr E := by
    subst hj; exact ArtinAllFieldsLemmas.KatzImaginaryQuadraticField.not_dvd_discr j ιE hs.quad x hx1 hx2
  obtain ⟨w, hw, uniq⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι ιE
  set P : Finset (RamanujanSelberg.Pl E) := {w} with hP
  have hPE : EmbeddingInducedPlaces ι E ιE = (P : Set (RamanujanSelberg.Pl E)) := by
    ext v
    simp only [hP, Finset.coe_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨σ, hσ, hi⟩ => ?_, fun e => ⟨ιE, Finset.mem_singleton_self _, e ▸ hw⟩⟩
    obtain rfl := Finset.mem_singleton.1 hσ
    exact uniq v hi
  have hconn : X.conn = (P : Set (RamanujanSelberg.Pl E)) := by
    rw [← hPE]; unfold ArtinSoluble.Z.K.CMTypeData.conn EmbeddingInducedPlaces places; rw [hι, hΦ]
  have hmix : X.mixed = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨⟨σ, hσ, hi⟩, τ, hτ, hi'⟩ := hv
    rw [hι] at hi hi'; rw [hΦ] at hσ hτ
    have h1 : σ = ιE := Finset.mem_singleton.1 hσ
    have h2 : τ = ComplexEmbedding.conjugate ιE := (two τ).resolve_left fun h => hτ (Finset.mem_singleton.2 h)
    subst h1; subst h2
    exact absurd ((hi' x).1 ((hi x).2 hx1)) (not_lt.2 hx2)
  have hp : ∀ v ∈ P, (p : 𝓞 E) ∈ v.asIdeal := fun v hv => by
    rw [Finset.mem_singleton.1 hv]; exact (ArtinSoluble.Z.K.Ad.exists_induces ι w).1 ⟨ιE, hw⟩
  have fin : (MatrixCoordinates₂.above K (P : Set (RamanujanSelberg.Pl E))).Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simp [(Fact.out : p.Prime).ne_zero])).subset fun v hv => ?_
    have := hp _ hv
    exact Ideal.dvd_span_singleton.2 (by simpa using this)
  obtain ⟨r, hr, hr2⟩ := vol_sq B P fin.toFinset (fun v => fin.mem_toFinset.trans Iff.rfl) unr hp
  set δ := B.disc with hδ
  have δ0 : δ ≠ 0 := disc_ne B
  have hd : Algebra.discr E (dK B) = δ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [hδ, disc_eq]; exact discr_dualBasis_mul_discr_basis B)
  rw [hd, eq_inv_of_mul_eq_one_left (show HaarVolumes.ab P δ⁻¹ * HaarVolumes.ab P δ = 1 by rw [← map_mul, inv_mul_cancel₀ δ0, map_one])] at hr2
  set A : ℝ := HaarVolumes.ab P δ with hA
  have A0 : 0 < A := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.ab_pos P δ0
  have hn := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.norm_ab X hmix hconn δ0
  rw [hι, hΦ, Finset.prod_singleton, ← hA] at hn
  have hc := cA_sq_mul_disc B ιE X hΦ
  rw [hPE, hr]
  have key : w0 ι ιE B X ^ 2 = (ι (A : ℂ) * ι (ιE δ))⁻¹ := by
    rw [w0, hPE, hr, ← map_pow, ← map_mul, ← map_inv₀]
    congr 1
    rw [mul_pow, ← Complex.ofReal_pow, hr2, Complex.ofReal_inv, mul_inv, mul_comm, eq_inv_of_mul_eq_one_left hc]
  have n1 : ‖w0 ι ιE B X‖ = 1 := by
    have h2 := congrArg norm key
    rw [norm_pow, norm_inv, norm_mul, hn, inv_one] at h2
    exact (sq_eq_one_iff.1 h2).resolve_right fun h => by have := norm_nonneg (w0 ι ιE B X); linarith
  obtain ⟨q, hq⟩ := ArtinAllFieldsLemmas.LinearFormBound.range_split hs δ
  let a : ℚ := ∏ v ∈ P, (v.asIdeal.absNorm : ℚ) ^ (-(ArtinSoluble.C.Zeta.ord v δ))
  have ha : (A : ℂ) = (a : ℂ) := by
    rw [hA, ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.ab_eq P δ0]; simp [a]
  refine ⟨ArtinAllFieldsLemmas.CompletionEmbeddings.sqrt_mem_witt hs.odd (r := ((a : ℚ_[p]) * q)⁻¹) ?_ n1, fun h => ?_⟩
  · rw [key, map_inv₀, map_mul, hq, ha, map_ratCast, map_ratCast]
  · have h0 : w0 ι ιE B X = 0 := by rw [w0, hPE, hr, h, map_zero]
    rw [h0, norm_zero] at n1
    exact zero_ne_one n1

end ArtinAllFieldsLemmas.SelfDualVolumeWittUnit

theorem ArtinAllFieldsProofs.Z.X.headUnit_holds : ArtinAllFieldsProofs.Z.X.HeadUnit := by
  unfold ArtinAllFieldsProofs.Z.X.HeadUnit
  intro p _ ι E _ _ ιE hs X hX K _ _ _ n _ _ B
  exact ArtinAllFieldsLemmas.SelfDualVolumeWittUnit.head hs hX B

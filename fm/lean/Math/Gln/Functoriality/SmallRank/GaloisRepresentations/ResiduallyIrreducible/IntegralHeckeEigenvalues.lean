import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.IntegralHeckeEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.ClassSet
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeCocompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Crystallinity
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.ResidueFieldComparison
section
open scoped Classical
open NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.IntegralHeckeEigenvalues₂
namespace DefiniteQuaternionHeckeIntegrality

section gen
variable {G : Type} [Group G] {Δ K : Subgroup G} {X : Finset G}

theorem int_of_classes (hX : ∀ x, ∃ γ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k) {f : G → ℂ}
    (hΔ : ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x) (hK : ∀ k ∈ K, ∀ x, f (x * k) = f x) (f0 : f ≠ 0)
    {ι : Type} [Fintype ι] (t : ι → G) {a : ℂ} (h : ∀ x, ∑ i, f (x * t i) = a * f x) : IsIntegral ℤ a := by
  have hc : ∀ x, ∃ y : X, f y.1 = f x := fun x => by
    obtain ⟨γ, hγ, y, hy, k, hk, rfl⟩ := hX x
    exact ⟨⟨y, hy⟩, by rw [hK k hk, hΔ γ hγ]⟩
  choose p hp using hc
  refine HilbertGaloisRepresentation.HeckeMaximumPrinciple.int_of_eig (v := fun y : X => f y.1) (m := Matrix.of fun y y' =>
    ((Finset.univ.filter fun i => p (y.1 * t i) = y').card : ℤ)) (fun e => f0 (funext fun x => ?_)) ?_
  · rw [← hp x]; exact congrFun e (p x)
  refine funext fun y => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_natCast, Pi.smul_apply,
    smul_eq_mul, ← h y.1]
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← hp (y.1 * t _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (p (y.1 * t i)) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp
end gen

theorem int_of_form {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : QuaternionJacquetLanglands.Quat F) {f : QuaternionJacquetLanglands.FiniteAdelicGL2 F → ℂ}
    (hf : f ∈ QuaternionJacquetLanglands.FormsOfOpenLevel Q.Γ ℂ) (f0 : f ≠ 0) {ι : Type} [Fintype ι] (t : ι → QuaternionJacquetLanglands.FiniteAdelicGL2 F) {a : ℂ}
    (h : ∀ x, ∑ i, f (x * t i) = a * f x) : IsIntegral ℤ a := by
  obtain ⟨K, hK, hfK⟩ := QuaternionJacquetLanglands.exists_open_level_of_mem_formsOfOpenLevel _ _ hf
  obtain ⟨X, hX⟩ := QuaternionJacquetLanglands.Cl.cl1 QuaternionJacquetLanglands.U.alg Q K hK
  exact int_of_classes hX hfK.1 hfK.2 f0 t h


theorem inj_of_irred {F : Type} [Field F] [NumberField F] {v : Pl F} {ρ : Rp (GLv (Fin 2) v)} (hi : SymplecticTransfer.Irred ρ.π) {j : ρ.Y →ₗ[ℂ] (QuaternionJacquetLanglands.FiniteAdelicGL2 F → ℂ)} (j0 : j ≠ 0)
    (hj : ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v g) (j y)) {y : ρ.Y} (hy : j y = 0) : y = 0 := by
  rcases hi.2 (LinearMap.ker j) (fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hj, hx]; rfl) with h | h
  · simpa [h] using (LinearMap.mem_ker.2 hy)
  · exact absurd (LinearMap.ker_eq_top.1 h) j0

theorem int_loc {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : QuaternionJacquetLanglands.Quat F) {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 F → ℂ)} (hσ : σ ≤ QuaternionJacquetLanglands.FormsOfOpenLevel Q.Γ ℂ) {π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)}
    (hu : π'.Unitary) {v : Pl F} (hL : QuaternionJacquetLanglands.Loc σ v (π'.loc v)) {α : Fin 2 → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM (π'.loc v) α) :
    IsIntegral ℤ (((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * (α 0 + α 1)) := by
  obtain ⟨hc, hun, -, ⟨-, hr⟩, -⟩ := GT.locF F v
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hb := hr
  have hϖ : GT.Unif (SymplecticTransfer.unif v) := (hun _).1.2 (SymplecticTransfer.norm_unif v)
  have hloc : π'.IsLoc v (π'.loc v) := (LocalHarmonicAnalysis.locAll.1 F 2 π' v).1
  have adm : SymplecticTransfer.Admis (π'.loc v).π := ((RankinSelbergTheory.Main.facEx F 2 π' true two_pos hu).1 v).2.1
  obtain ⟨y, a, y0, hy, hT⟩ := GT.HeckeCosetMatrices.eig (π'.loc v) hb hϖ adm hα.1
  have e1 : GT.UOp (π'.loc v) (SymplecticTransfer.unif v) (fun i : 𝓞 F ⧸ v.asIdeal => algebraMap (𝓞 F) (Fv F v) i.out) y +
      (π'.loc v).π (GT.diag 1 (SymplecticTransfer.unif v)) y = a • y := by
    rw [← hT]; simp [GT.HeckeCosetMatrices.TT, Fintype.sum_option, GT.HeckeCosetMatrices.al, GT.UOp, add_comm]
  obtain ⟨-, z, hsq, -⟩ := id hα
  have e2 := HilbertGaloisRepresentation.UnramifiedPrincipalSeriesConstituent.cen_all (HilbertGaloisRepresentation.UnramifiedPrincipalSeriesConstituent.subquotient_principalSeries_of_induced hsq) (SymplecticTransfer.unif v) y
  obtain ⟨h1, -⟩ := HilbertGaloisRepresentation.UnramifiedPrincipalSeriesConstituent.hecke_T hα hloc.1.1 (GT.noF F π' v _ hloc) hb hϖ y0 hy e1 e2
  rw [hc _ _ hb] at h1
  obtain ⟨j, j0, hjσ, hj⟩ := hL.2
  rw [← h1]
  refine int_of_form Q (hσ (hjσ y)) (fun e => y0 (inj_of_irred hL.1.2 j0 hj e))
    (fun o => QuaternionJacquetLanglands.localToFiniteAdelicGL2 v (GT.HeckeCosetMatrices.al (SymplecticTransfer.unif v) (fun i : 𝓞 F ⧸ v.asIdeal => algebraMap (𝓞 F) (Fv F v) i.out) o))
    fun x => ?_
  have := congrFun (congrArg j hT) x
  simpa [GT.HeckeCosetMatrices.TT, map_sum, hj, SymplecticTransfer.rt] using this
end DefiniteQuaternionHeckeIntegrality
end TotallyRealModularity.IntegralHeckeEigenvalues₂
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TotallyRealModularity.IntegralHeckeEigenvalues₂
namespace HeckeEigenvalueIntegrality₃

theorem ex_prime {K : Type} [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  refine ⟨ringChar (𝓞 K ⧸ w.asIdeal), CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

theorem add_eq_add_of_ms_eq {α β : Fin 2 → ℂ} (h : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms β) : α 0 + α 1 = β 0 + β 1 := by
  have := congrArg Multiset.sum h
  simpa [AutomorphicRepresentationsGL.ms, Fin.sum_univ_two] using this

theorem int_fld (bC : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (jI : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) {k : Fld} [NumberField k] [IsTotallyReal k] (π : AutomorphicRepresentationsGL.Cusp k (Fin 2)) (hπ : QuaternionJacquetLanglands.IsWeightTwo π)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) {α : Fin 2 → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM (π.loc v) α) :
    IsIntegral ℤ (((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * (α 0 + α 1)) := by
  obtain ⟨p, hp, hpv⟩ := ex_prime v
  obtain ⟨P, hP, rfl⟩ := CMBaseChange.exists_maximal_ideal_place_eq v
  obtain ⟨d, hF, -, -, -, hsp⟩ := HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ k p {p} hp (by simp [hp])
  have hD : Dec P ⊓ Gal k ≤ Gal d.K := hsp P hP ⟨p, Finset.mem_singleton_self p, (PolarisedDeformation.kc.mem_pt p hP).1 hpv⟩
  have hD1 : Dec P ⊓ Gal k ≤ Gal d.F := hD.trans (Gal_anti d.le)
  obtain ⟨e₂, he₂⟩ := HilbertGaloisRepresentation.HilbertFormLemmas.iso_dec hF P hP hD1
  have s₂ : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl hF) (PolarisedDeformation.pt k P hP).v (PolarisedDeformation.pt d.F P hP).v e₂ := he₂
  have f₂ := BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso s₂
  have u₂ := BaseChangeAndInduction.placeUnder_eq_of_splE s₂
  have tp₂ : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e₂ := BaseChangeAndInduction.splE_incl s₂ f₂
  obtain ⟨π', hπ', -, -, hs, -⟩ := bC k d.F hF π hπ
  obtain ⟨σ, hc, -, hj⟩ := jI d.F d.Q d.one_lt π' hπ'
  obtain ⟨ps, es⟩ := hs (PolarisedDeformation.pt d.F P hP).v (by rw [u₂]; exact hα.1)
  rw [u₂, f₂] at es
  simp only [pow_one, Multiset.map_id'] at es
  obtain ⟨α', hα'⟩ := RankinSelbergTheory.hecke_ex (LocalHarmonicAnalysis.locAll.1 d.F 2 π' _).1.1 ps
  have hsum : α' 0 + α' 1 = α 0 + α 1 :=
    add_eq_add_of_ms_eq (by rw [← AutomorphicTensorProduct.sat_of_hecke hα', ← AutomorphicTensorProduct.sat_of_hecke hα, es])
  have hq : ((Ideal.absNorm (PolarisedDeformation.pt d.F P hP).v.asIdeal : ℕ) : ℝ) = (Ideal.absNorm (PolarisedDeformation.pt k P hP).v.asIdeal : ℝ) :=
    tp₂.q.symm
  have := DefiniteQuaternionHeckeIntegrality.int_loc d.Q hc.1 hπ'.1 (hj.2 _) hα'
  rw [hsum] at this
  exact (congrArg (fun t : ℝ => IsIntegral ℤ (((√t : ℝ) : ℂ) * (α 0 + α 1))) hq).mp this

theorem jFin_diag_eq_scalar {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) :
    ∃ z : (GT.Ad F)ˣ, GT.jFin v (GT.diag ϖ ϖ) = GT.diag z z := by
  set J := GT.jFin v (GT.diag ϖ ϖ)
  have e01 : J.val 0 1 = 0 := by simp [J, GT.jFin, GT.emb, GT.diag]
  have e10 : J.val 1 0 = 0 := by simp [J, GT.jFin, GT.emb, GT.diag]
  have e11 : J.val 1 1 = J.val 0 0 := by simp [J, GT.jFin, GT.emb, GT.diag]
  have f01 : (J⁻¹).val 0 1 = 0 := by simp [J, ← map_inv, GT.jFin, GT.emb, GT.diag]
  have m1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GT.Ad F) => M 0 0) J.mul_inv
  have m2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GT.Ad F) => M 0 0) J.inv_mul
  simp only [Matrix.mul_apply, Fin.sum_univ_two, e01, f01, Matrix.one_apply_eq] at m1 m2
  refine ⟨⟨J.val 0 0, (J⁻¹).val 0 0, by simpa using m1, by simpa using m2⟩, Units.ext <| Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [GT.diag, e01, e10, e11]

theorem cen_at {F : Type} [Field F] [NumberField F] {φ : GT.G F → ℂ} (h : GT.IsCusp φ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) :
    ∃ s : ℂ, ∀ g, φ (g * GT.jFin v (GT.diag ϖ ϖ)) = s * φ g := by
  obtain ⟨z, hz⟩ := jFin_diag_eq_scalar v ϖ
  obtain ⟨s, hs⟩ := h.cen z
  refine ⟨s, fun g => ?_⟩
  have c : g * GT.diag z z = GT.diag z z * g := Units.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [GT.diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  calc φ (g * GT.jFin v (GT.diag ϖ ϖ)) = φ (g * GT.diag z z) := by rw [hz]
    _ = s * φ g := by rw [c, hs]
theorem int_type (bA : HilbertGaloisRepresentation.WeightTwoConstituentExists) (bC : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (jI : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {φ : GT.G F → ℂ} (hφ : TotallyRealModularity.IsWeightTwoCuspFormWithCharacter φ) (v : HeightOneSpectrum (𝓞 F)) {c : ℂ}
    (hc : TotallyRealModularity.IsSphericalHeckeEigenvector φ v c) : IsIntegral ℤ c := by
  obtain ⟨cu, w2, -⟩ := hφ
  obtain ⟨π, hπ, hH⟩ := bA F φ cu fun w hw => ⟨(w2 w hw).1.1, (w2 w hw).1.2.1, (w2 w hw).1.2.2, (w2 w hw).2⟩
  obtain ⟨L, nf, e, -, -⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair F
  have : IsTotallyReal L := IsTotallyReal.ofRingEquiv e
  obtain ⟨π', hπ', hT⟩ := HilbertGaloisRepresentation.brT F L e.symm π hπ
  obtain ⟨-, hun, -, -, -⟩ := GT.locF F v
  have hϖ : Valued.v (SymplecticTransfer.unif v).val = WithZero.exp (-1 : ℤ) := ((hun _).2).1 (((hun _).1).2 (SymplecticTransfer.norm_unif v))
  obtain ⟨s, hs⟩ := cen_at cu v (SymplecticTransfer.unif v)
  obtain ⟨α, hα, ha, -⟩ := hH v (SymplecticTransfer.unif v) c s hϖ hc.1 (hc.2 _ hϖ) hs
  have hN : Ideal.absNorm (AutomorphicRepresentationsGL.plE e.symm v).asIdeal = Ideal.absNorm v.asIdeal :=
    ArtinSatoTate.Tr.norm_tr e (HilbertGaloisRepresentation.ContragredientRepresentation.placeEquiv_eq_mapRingEquiv e.symm v)
  have := int_fld bC jI π' hπ' _ (hT v α hα)
  rw [ha]
  exact (congrArg (fun t : ℕ => IsIntegral ℤ (((√(t : ℝ) : ℝ) : ℂ) * (α 0 + α 1))) hN).mp this
end HeckeEigenvalueIntegrality₃
end TotallyRealModularity.IntegralHeckeEigenvalues₂
end
end
section
namespace TotallyRealModularity

theorem eigenIntegral (bA : HilbertGaloisRepresentation.WeightTwoConstituentExists) (bC : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (jI : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : TotallyRealModularity.ResiduallyIrreducible.SerreEigenvalueIntegrality.EigenIntegral :=
  fun _ _ _ _ _ hφ _ => Filter.Eventually.of_forall fun v _ hc => TotallyRealModularity.IntegralHeckeEigenvalues₂.HeckeEigenvalueIntegrality₃.int_type bA bC jI hφ v hc
end TotallyRealModularity
end

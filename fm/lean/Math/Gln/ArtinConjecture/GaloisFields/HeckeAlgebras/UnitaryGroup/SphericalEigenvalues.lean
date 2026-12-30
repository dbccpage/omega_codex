import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.SplitPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AdicWeight
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange
open NumberField Finset
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection act)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues

theorem reps_conv {G : Type} [Group G] (K : Subgroup G) {t t' : G} {J : Finset G} {k1 k2 : G} (h1 : k1 ∈ K)
    (h2 : k2 ∈ K) (e : t = k1 * t' * k2) (h : DefiniteUnitaryGroup.IsReps K t J) : DefiniteUnitaryGroup.IsReps K t' J := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj
    exact ⟨u * k1, mul_mem hu h1, k2 * v, mul_mem h2 hv, by rw [e]; group⟩
  · have e2 : u * t' * v = (u * k1⁻¹) * t * (k2⁻¹ * v) := by rw [e]; group
    rw [e2]
    exact h.2 _ (mul_mem hu (inv_mem h1)) _ (mul_mem (inv_mem h2) hv)

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem heckeElement_eq_cocharacter₂ (j : ℕ) : UnitaryTraceFormula.tk w N j = SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂ N j)) := by
  unfold UnitaryTraceFormula.tk; congr 1; funext a; simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂]

theorem dn_eq {j : ℕ} (hj : j ≤ N) : ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) : ℝ) : ℂ) =
    (SymplecticTransfer.qv w : ℂ) ^ (((j * (N - j) : ℕ) : ℂ) / 2) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ (v := w)
  have key : SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) = SymplecticTransfer.qv w ^ ((j : ℝ) * ((N : ℝ) - j) / 2) := by
    rw [SymplecticTransfer.δnh, ← Real.rpow_sum_of_pos q0]
    congr 1
    have s := UnitarySimilitudeShimura.HeckePolynomialTransfer.sum_lastIndices_mul_two hj
    have c := UnitarySimilitudeShimura.HeckePolynomialTransfer.card_Lj hj
    have e1 : ∑ i : Fin N, -(((N : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) * ((LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j) i : ℤ) : ℝ) =
        ∑ i ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j, (((i : ℕ) : ℝ) - ((N : ℝ) - 1) / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)]
      have a1 : univ.filter (· ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j) = UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j := by ext; simp
      rw [a1, Finset.sum_eq_zero (s := univ.filter (· ∉ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) (fun i hi => by
        simp only [Finset.mem_filter] at hi; simp [LocalHarmonicAnalysis.Sph.ind, hi.2]), add_zero]
      exact Finset.sum_congr rfl fun i hi => by simp [LocalHarmonicAnalysis.Sph.ind, hi]
    rw [e1, Finset.sum_sub_distrib, Finset.sum_const, c, nsmul_eq_mul]
    linarith
  rw [key, Complex.ofReal_cpow q0.le]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

theorem cT_eq_ev_ms {j : ℕ} (hj : j ≤ N) (α : Fin N → ℂ) : UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α j = UnitaryTraceFormula.ev w N j (AutomorphicRepresentationsGL.ms α) := by
  rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.cT, UnitaryTraceFormula.ev, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, dn_eq hj]

theorem esymm_inv {j : ℕ} (hj : j ≤ N) (α : Fin N → ℂ) (h0 : ∀ i, α i ≠ 0) :
    (AutomorphicRepresentationsGL.ms α).esymm (N - j) = (∏ i, α i) * ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)).esymm j := by
  rw [AutomorphicRepresentationsGL.ms, Multiset.map_map, Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun T => Tᶜ) (fun S hS => ?_) (fun T hT => ?_)
    (fun S _ => compl_compl S) (fun T _ => compl_compl T) (fun S hS => ?_)
  · rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hS.2, Fintype.card_fin]; omega
  · rw [Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hT.2, Fintype.card_fin]
  · rw [← Finset.prod_mul_prod_compl S α, mul_assoc]
    simp only [Function.comp_apply]
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => mul_inv_cancel₀ (h0 i)), Finset.prod_const_one,
      mul_one]
end loc

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem hc_eq (F : DefiniteUnitaryGroup.Frame N B C S) {w : Pl k} (hw : w ∉ S) (J : Finset (GLv (Fin N) w)) (f : FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) :
    ArtinGalois.DC.LocalHeckeSum F w hw J f = ∑ c ∈ J, act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw c) f := by
  funext x
  simp [ArtinGalois.DC.LocalHeckeSum, DefiniteUnitaryGroup.act, Matrix.one_mulVec, Finset.sum_apply]

theorem sum_act_reps_eq_eigenvalue_smul (F : DefiniteUnitaryGroup.Frame N B C S) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hirr : DefiniteUnitaryGroup.Irr (act UnitaryBaseChange.t1) π) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w)
    {σ : Rp (GLv (Fin N) w)} (hσ : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α)
    {f : FiniteAdelicUnitaryGroup₄ B C → κ → ℂ} (hf : f ∈ π) (hK : ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act UnitaryBaseChange.t1 u f = f) {j : ℕ} (hj : j ≤ N)
    {J : Finset (GLv (Fin N) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j))) J) :
    ∑ c ∈ J, act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw c) f = UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α j • f := by
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  have hK' : ∀ u ∈ UnitarySimilitudeShimura.Kw C (F.ψ w hw), act UnitaryBaseChange.t1 u f = f :=
    fun u hu => hK u ((UnitarySimilitudeShimura.Cl.mem_Kw_iff₂ F hw hc u).1 hu)
  have inj : Set.InjOn (ArtinGalois.DC.jw F w hw) J := fun a _ b _ e => by
    have := congrArg (splitPlaceProjection C (F.ψ w hw)) e
    rwa [splitPlaceEmbedding_leftInverse F hw hc, splitPlaceEmbedding_leftInverse F hw hc] at this
  rw [← Finset.sum_image (f := fun a => act UnitaryBaseChange.t1 a f) inj]
  refine UnitarySimilitudeShimura.HeckePolynomialTransfer.eig_unique FF hirr hc _ hσ hα hf hK' hj ?_ ?_
  · intro a ha
    obtain ⟨c, hcJ, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨splitPlaceEmbedding_mem F hw hc c, ?_⟩
    rw [splitPlaceEmbedding_leftInverse F hw hc]
    obtain ⟨u, hu, v, hv, e⟩ := hJ.1 c hcJ
    exact (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_Tset_iff_doubleCoset_Lj hj c).2 ⟨u, hu, v, hv, e⟩
  · intro g hg ht
    obtain ⟨u, hu, v, hv, e⟩ := (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_Tset_iff_doubleCoset_Lj hj _).1 ht
    obtain ⟨c, ⟨hcJ, hcK⟩, huniq⟩ := hJ.2 u hu v hv
    refine ⟨ArtinGalois.DC.jw F w hw c, ⟨Finset.mem_image_of_mem _ hcJ, ?_⟩, ?_⟩
    · refine ⟨mul_mem (inv_mem (splitPlaceEmbedding_mem F hw hc c)) hg, ?_⟩
      show splitPlaceProjection C (F.ψ w hw) ((ArtinGalois.DC.jw F w hw c)⁻¹ * g) ∈ UnitarySimilitudeShimura.IntegralGLSet w N
      rw [map_mul, map_inv, splitPlaceEmbedding_leftInverse F hw hc, e]
      exact (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_integralGLSet_iff_mem_integralGL _).2 hcK
    · rintro a ⟨ha, haK⟩
      obtain ⟨c', hc'J, rfl⟩ := Finset.mem_image.1 ha
      have h2 : splitPlaceProjection C (F.ψ w hw) ((ArtinGalois.DC.jw F w hw c')⁻¹ * g) ∈ UnitarySimilitudeShimura.IntegralGLSet w N := haK.2
      rw [map_mul, map_inv, splitPlaceEmbedding_leftInverse F hw hc, e] at h2
      rw [huniq c' ⟨hc'J, (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_integralGLSet_iff_mem_integralGL _).1 h2⟩]
end glob
end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues

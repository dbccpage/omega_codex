import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.PoincareSeries
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.ChangeOfTestFunction
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.OrbitSums
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SizeDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Smoothness
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.ArchimedeanPart
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sv
set_option synthInstance.maxHeartbeats 400000

def SizedSliceRegularity : Prop := ForLargeUniformSystems fun k _ _ _ _ _ _ _ _ _ _ g _ n _ _ _ S M r => ∀ D : FiniteLocalData g n, Sized D →
  ∀ (t : ValuationSlice k) (T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (H : GT T r → ℂ),
    ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) r (S.Φa * D.Φ) M t = (fun a => h₀ a * H (prT T a)) →
    (∀ w ∈ T, ∀ y a, h₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ a) → (∃ y, H y ≠ 0) → ∃ Sg, BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z r) M Sg T h₀

theorem sizedSliceRegularity_of_bounds (hPt : SD.IntegrandPointwiseDifferentiable) (hC : SD.IntegrandPointwiseContinuous) (hN : SD.NeighbourhoodMajorantIntegral) (hAR : Th.ArchReg) (hU : Unimod) (hc : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd)
    (hSup : SliceSupportBound) (hDec : SliceDecayBound) (hT : SliceThetaMajorantBound) (hLvl : LocalSlicePieces.SlLvl) (hψ : PsiLoc) : SizedSliceRegularity := by
  intro k _ _ k' L K' _ _ hS Tw gc hk g R
  obtain ⟨K, hK, hθ⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Finset.Icc 1 R, ∀ R : ℕ, 0 < R →
      eLpNorm (SliceThetaMajorant (g.Z r) K R) 2 ((g.Z r).μ.restrict (g.Z r).D) ≠ ⊤ := by
    refine ((eventually_ge_atTop 0).and ((eventually_all_finset _).2 fun r hr => ?_)).exists
    obtain ⟨K₀, O, h⟩ := hT hU k r (g.Z r) (Finset.mem_Icc.1 hr).1
    exact eventually_atTop.2 ⟨K₀, fun K hK R hR => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((h K hK).choose_spec R hR)⟩
  refine ⟨R, fun n hn O => ?_⟩
  obtain ⟨M1, a1⟩ := ArtinGaloisProofs.SliceDerivativeRegularity.sliceArchimedeanSmoothness_K hPt hC hN hAR hU hc k g n hk
  obtain ⟨_, M2, a2⟩ := hDec k g n hk K
  obtain ⟨_, M3, a3⟩ := hSup k g n hk
  obtain ⟨_, M4, a4⟩ := hLvl k g n hk
  refine ⟨max 0 (max M1 (max M2 (max M3 M4))), fun M₀ h => ?_⟩
  simp only [ge_iff_le, max_le_iff] at h
  obtain ⟨κ1, a1⟩ := a1 M₀ h.2.1
  obtain ⟨κ2, a2⟩ := a2 M₀ h.2.2.1
  obtain ⟨κ3, a3⟩ := a3 M₀ h.2.2.2.1
  obtain ⟨κ4, a4⟩ := a4 M₀ h.2.2.2.2
  refine ⟨κ1 + κ2 + κ3 + κ4, ?_⟩
  rintro κ hκ Tw - S M - m1 m2 r hr D ⟨B, Lv, y, hB, sz⟩ t T h₀ H e off ⟨y₀, hy⟩
  have r1 := (Finset.mem_Icc.1 hr).1
  have rn := Finset.Icc_subset_Icc_right hn hr
  have M0 : ((0 : ℕ) : ℝ) ≤ M := by simpa using h.1.trans m1.le
  have fin (s s' : RamanujanSelberg.G k (2 * n + 1)) (_ : g.InAdelicSymmetricSpace s) (_ : g.InAdelicSymmetricSpace s') (h : ∀ w, cpt w s = cpt w s') : D.Φ s = D.Φ s' := by
    simp only [FiniteLocalData.Φ, h]
  obtain ⟨S₁, sch⟩ : ∃ S₁, ∀ Sg, S₁ ⊆ Sg → ∀ j : ℕ, (j : ℝ) ≤ M → IsSchwartzSlice K j Sg (ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) r (S.Φa * D.Φ) M t) := by
    by_cases ht : ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) r (S.Φa * D.Φ) M t = 0
    · have z (d : List (LieAlgebraBasisIndex k r)) : der d (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
        induction d with
        | nil => rfl
        | cons a d ih => funext x; rw [ArtinGaloisProofs.SliceDerivativeRegularity.der_cons, ih]; exact deriv_const _ (0 : ℂ)
      rw [ht]
      exact ⟨∅, fun Sg _ j _ => ⟨fun d _ => by rw [z]; exact ⟨continuous_const, fun _ _ _ => differentiableAt_const (0 : ℂ)⟩,
        ⟨0, fun d _ a => by simp [z]⟩, ⟨1, one_pos, fun _ h => (h rfl).elim⟩, ⟨1, one_pos, fun _ _ _ _ => rfl⟩,
        fun _ _ _ _ _ => rfl, fun _ _ _ h => (h rfl).elim⟩⟩
    obtain ⟨R', hR, -, su⟩ := (a3 κ (by omega) _ _ S.arch M m1 m2).choose_spec _ B Lv y hB fin sz r rn t ht
    obtain ⟨L', S₁, hL, -, lv, sp⟩ := (a4 κ (by omega) _ _ S.arch M m1 m2 0 M0).choose_spec _ B Lv y hB fin sz r rn t ht
    obtain ⟨S₂, un⟩ := ArtinGaloisProofs.SlicePoincareMembership.exists_finset_boundedDenominator (k := k) r R' hR
    exact ⟨S₁ ∪ S₂, fun Sg sub j hj => ⟨a1 κ (by omega) _ _ S.arch M m1 m2 j hj _ B Lv y hB fin sz r rn t ht,
      ⟨_, (a2 κ (by omega) _ _ S.arch M m1 m2 j hj).choose_spec _ B Lv y hB fin sz r rn t ht⟩, ⟨R', hR, su⟩, ⟨L', hL, lv⟩,
      fun v hv => sp v fun h => hv (sub (Finset.mem_union_left _ h)),
      fun v hv a ha => un v (fun h => hv (sub (Finset.mem_union_right _ h))) a (su a ha)⟩⟩
  rw [e] at sch
  obtain ⟨S₀, unr⟩ := (hψ k r (g.Z r)).2
  obtain ⟨Sg, s0, s1, sT⟩ := ((eventually_ge_atTop S₀).and ((eventually_ge_atTop S₁).and (eventually_ge_atTop T))).exists
  refine ⟨Sg, sT, unr Sg s0, ((sch Sg s1 0 M0).swap sT off hy).1, fun j hj f lc cs => ?_,
    fun u => ArtinGaloisProofs.ArchimedeanRegularity.left_inv h₀ T off u.1⟩
  have hF := ((sch Sg s1 j hj).swap sT off hy).2 f lc cs
  obtain ⟨L', hL, lv⟩ := hF.lev
  obtain ⟨B', hB', sob⟩ := hF.sobolev_bound_poincareSeries _ r1 hK (hθ r hr)
  exact ⟨L', B', hL, hB', hF.inH _ r1 hK (hθ r hr), fun u u1 u2 => poincareSeries_right_invariant _ (lv u u1 u2), sob, hF.orbit _ r1 hK (hθ r hr)⟩
end ArtinSoluble.X.L7

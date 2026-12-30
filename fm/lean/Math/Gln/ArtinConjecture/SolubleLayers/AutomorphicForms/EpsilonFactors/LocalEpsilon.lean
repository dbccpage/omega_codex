import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.InertComponent
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SplitComponent
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.ConjugatePlaceComponent
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.EpsilonValue
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.EpsilonTransport
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FamilyMember
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
theorem EpsLocG_holds (hG : LocalMeanUniquenessFixedData.ParGen) (hI : GammaParameterIsobaric.ParIso) (hTG : UnramifiedEpsilonTempered.TemperedIsGeneric) (hψ : LocalAveragingPieces.AddCharLocalComponents) : EpsLocG := by
  intro llc hP hE _ hTS k _ _ k' L K _ _ hS T gc hk g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw hN Sy M _ _ _ r hr un on i c v t => ?_⟩⟩⟩
  obtain ⟨r0, rR⟩ := Finset.mem_Icc.1 hr
  have rN : r < 2 * n + 1 := by omega
  obtain ⟨a, ε, rr, hL⟩ := llc.2.2.1
  have ex : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := ArtinGaloisProofs.EllipticSupercuspidalDual.mem_ex Tw i
  simp only [localEpsilonDesignatedMember, dif_pos ex]
  have hm := ex.choose_spec.2.choose_spec
  have ht := ex.choose_spec.1
  generalize ex.choose_spec.2.choose = f at hm ⊢
  obtain ⟨N, pos, φ, hφ⟩ := f
  obtain rfl : N = 2 * n + 1 := hm.1.1.trans hN
  obtain ⟨S, pt, hσ⟩ := hE k k' L K hS T r c t a ε rr hL
  by_cases h : (places k).split v
  · have hy : ∃ y, EpsPartS T gc g n r Tw i M v h c t y := by
      by_cases hv : v ∈ (W0 T Tw n gc).S
      exacts [on.1 i v c t hv h, (un.1 i v c t).1 h hv]
    obtain ⟨σ₁, σb, σ₂, s1, sb, s2⟩ := hσ (g.Qs v h).w
    have key := hy.choose_spec a ε rr hL S pt σ₁ σb σ₂ s1 sb s2
    obtain ⟨τ, lo, tp, key⟩ : ∃ τ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), ArtinGalois.Aut.Loc (g.Qs v h).w φ τ ∧ (rr _ _ τ).IsTemperedParameter ∧
        ∀ τ₂, (rr _ _ τ₂).IsTemperedParameter → τ.IsDual τ₂ →
        rankinSelbergEpsilon (g.Qs v h).D τ σ₁ (1 / 2 + M) * rankinSelbergEpsilon (g.Qs v h).Dm τ₂ σ₂ (1 / 2 + M) = hy.choose := by
      by_cases hv : v ∈ (W0 T Tw n gc).S
      · obtain ⟨-, τ, tp, lo⟩ := hTS k k' L K hS T gc hk g n Tw hN i v h hv a ε rr hL
        exact ⟨τ, lo _ ht φ hφ hm, tp, fun τ₂ t2 d => key τ τ₂ tp t2 d (by rw [if_pos hv]; exact lo)⟩
      · obtain ⟨τ, lo, tp, u⟩ := member_split T gc g hP hk hL hN ht hm v h hv
        exact ⟨τ, lo, tp, fun τ₂ t2 d => key τ τ₂ tp t2 d (by rw [if_neg hv]; exact u)⟩
    obtain ⟨τb, τ₂, lb, tr, t2, d⟩ := member_dual g hP hk hL hN ht hm v h lo tp
    obtain ⟨D, hD, e⟩ := rankinSelbergEpsilon_transport g hP hL v h r0 rN tr (hTG a ε rr hL _ _ τ₂ pos t2) s2
      ((hG k k' L K hS T r c t S pt a ε rr hL _).2 σb σ₂ sb s2).1
    obtain ⟨ne, ps, -⟩ := (hψ k g r v).1 h
    rw [familyEpsilonPart, dif_pos h, dif_pos hy, ← key τ₂ t2 d, e, ← (g.hs v h).1, Finset.prod_pair ne]
    exact congrArg₂ (· * ·) (rankinSelbergEpsilon_eq_prod T g hP hG hI hL hm r0 rN pt lo s1 ps M)
      (rankinSelbergEpsilon_eq_prod T g hP hG hI hL hm r0 rN pt lb sb hD M)
  · have hy := (un.1 i v c t).2 h
    obtain ⟨σ, -, -, s1, -⟩ := hσ (g.Qi v h).w
    obtain ⟨τ, lo, tp, u⟩ := member_inert g hP hk hL hN ht hm v h
    rw [familyEpsilonPart, dif_neg h, dif_pos hy, ← hy.choose_spec a ε rr hL S pt σ s1 τ tp u, show conjOf v.1 = v.1 from not_not.1 h,
      Finset.pair_eq_singleton, Finset.prod_singleton, ← (g.hi v h).1]
    exact rankinSelbergEpsilon_eq_prod T g hP hG hI hL hm r0 rN pt lo s1 ((hψ k g r v).2 h) M
end ArtinSoluble.X.L7

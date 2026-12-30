import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.Dimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.WeightOneForms

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (chi Qb)
noncomputable section

theorem formSpaceDimEqGenus_holds₂ (p : ℕ) [Fact p.Prime] : DimensionStatement p := by
  classical
  intro X A V hV
  obtain ⟨hfd, hd⟩ := finrank_span_weightOne_eq_genus A V hV
  rw [← hd]
  obtain ⟨f, hfS, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] (dmS A V 1)
  generalize Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (dmS A V 1)) = m at f hfS hsp hli ⊢
  let w : Fin m → X.F → ℂ_[p] := fun j v => if h : v ∈ V then (f j : V → ℂ_[p]) ⟨v, h⟩ else 0
  have hw : ∀ j (v : X.F) (h : v ∈ V), w j v = (f j : V → ℂ_[p]) ⟨v, h⟩ := fun j v h => dif_pos h
  have hind : ∀ d : Fin m → ℂ_[p], (∀ v ∈ V, ∑ j, d j * w j v = 0) → d = 0 := fun d h => by
    funext j
    refine Fintype.linearIndependent_iff.1 hli d (Subtype.ext (funext fun v => ?_)) j
    have := h v v.2
    simp only [hw _ _ v.2] at this
    simpa [Submodule.coe_sum, Finset.sum_apply] using this
  choose U hUo hUa using hfS
  have hwa : ∀ j (u : A.G1), (u : padicAbsGaloisGroup p) ∈ U j → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w j (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w j v := fun j u hu v hv => by
    obtain ⟨h1, h2⟩ := hUa j u hu ⟨v, hv⟩
    refine ⟨h1, ?_⟩
    rw [hw j _ h1, hw j _ hv, h2, zpow_one]
  refine ⟨w, ⟨fun j => ⟨?_, fun v hv v' hv' => ?_, U j, hUo j, hwa j⟩, fun u hu => ?_⟩, fun c hc => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (V : Set X.F).domRestrict (w j) = (f j : V → ℂ_[p]) := funext fun v => hw j v v.2
    rw [e]; exact (f j).2.1
  · rw [hw j _ (V.mul_mem hv hv'), hw j _ hv, hw j _ hv']
    exact (f j).2.2 ⟨v, hv⟩ ⟨v', hv'⟩
  · obtain ⟨huc, hua, U1, hU1, hU1a⟩ := hu
    let φ : ContinuousPadicComplexHoms p V := ⟨fun v => u v, huc.comp_continuous continuous_subtype_val (fun v => v.2),
      fun v v' => hua v v.2 v' v'.2⟩
    have hφ : φ ∈ dmS A V 1 := ⟨U1, hU1, fun σ hσ v => ⟨(hU1a σ hσ v v.2).1, by
      rw [zpow_one]; exact (hU1a σ hσ v v.2).2⟩⟩
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hsp ▸ Submodule.subset_span hφ)
    have hwb : ∀ v ∈ V, u v = ∑ j, b j * w j v := fun v hv => by
      have := congrFun (congrArg Subtype.val hb) ⟨v, hv⟩
      simp only [hw _ _ hv]
      simpa [Submodule.coe_sum, Finset.sum_apply, φ] using this.symm
    let W : Subgroup (padicAbsGaloisGroup p) := U1 ⊓ (⨅ j, U j) ⊓ A.G1
    have hWo : IsOpen (W : Set (padicAbsGaloisGroup p)) := by
      simp only [W, Subgroup.coe_inf, Subgroup.coe_iInf]
      exact (hU1.inter (isOpen_iInter_of_finite hUo)).inter A.G1_open
    have hfix : ∀ s ∈ W, ∀ j, s⁻¹ • b j = b j := by
      intro s hs
      let g : A.G1 := ⟨s, hs.2⟩
      have hgu : (g : padicAbsGaloisGroup p) = s := rfl
      have hd : ∀ v ∈ V, ∑ j, (s⁻¹ • b j - b j) * w j v = 0 := by
        intro v hv
        obtain ⟨hρV, hwρ⟩ := hU1a g hs.1.1 v hv
        have hfρ := fun j => (hwa j g (Subgroup.mem_iInf.1 hs.1.2 j) v hv).2
        rw [hwb _ hρV, hwb v hv] at hwρ
        simp only [hfρ, hgu, padicAbsGalois_smul_def, map_sum, map_mul] at hwρ
        have e1 : chi p s * ∑ j, (b j - galoisExtendCompletion s (b j)) * (galoisExtendCompletion s (w j v)) = 0 := by
          rw [Finset.mul_sum]
          rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hwρ
          rw [← hwρ]
          exact Finset.sum_congr rfl fun j _ => by ring
        have e1' := (mul_eq_zero.1 e1).resolve_left (AbsoluteGrothendieck.TowerFormsPoints.CU.chi_ne_zero₃ s)
        have hinv : ∀ x : ℂ_[p], galoisExtendCompletion s⁻¹ (galoisExtendCompletion s x) = x := fun x => by
          rw [← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
          exact inv_smul_smul s x
        have e2 := congrArg (galoisExtendCompletion s⁻¹) e1'
        simp only [map_sum, map_mul, map_sub, hinv, map_zero] at e2
        simp only [padicAbsGalois_smul_def]
        exact e2
      intro j
      exact sub_eq_zero.1 (congrFun (hind _ hd) j)
    choose a ha using fun j => AbsoluteGrothendieck.TowerFormsPoints.CU.exists_algebraMap_eq_of_fixed_by_open₂ W hWo (b j) (fun s hs => by
      have := hfix s⁻¹ (W.inv_mem hs) j
      rwa [inv_inv] at this)
    refine ⟨a, fun v hv => ?_⟩
    rw [hwb v hv]
    exact Finset.sum_congr rfl fun j _ => by rw [ha j]
  · funext j
    exact (algebraMap (Qb p) ℂ_[p]).injective ((congrFun (hind _ hc) j).trans (map_zero _).symm)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension

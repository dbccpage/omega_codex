import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open CharactersWithLocalConditions
variable {K : Fld} [NumberField K] [IsCMField K]

theorem nml {s h : G} (hs : s ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K)) (hh : h ∈ Gal K) : s * h * s⁻¹ ∈ Gal K := by
  have hn : ((Gal K).subgroupOf (Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K))).Normal :=
    Subgroup.normal_of_index_eq_two (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two K)
  have hle : Gal K ≤ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) := Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K)
  exact hn.conj_mem ⟨h, hle hh⟩ hh ⟨s, hs⟩

theorem degreeOne_conj_place {w : AutomorphicTensorProduct.Pl K} (h : IsDegreeOneUnramified w) : IsDegreeOneUnramified (AutomorphicTensorProduct.cv w) := by
  obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over w
  obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s K
  have := WeilDeligneTheory.max_smul s hP
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place K P hs hk]
  refine deg1_of (s • P) fun d hd => ?_
  have h1 := h P ⟨hP, _, rfl, rfl⟩ (Dec_smul s P hd)
  simpa [mul_assoc] using nml hs h1

theorem exists_v0 (S : Finset (AutomorphicTensorProduct.Pl K)) : ∃ v₀, v₀ ∉ S ∧ IsDegreeOneUnramified v₀ ∧ IsDegreeOneUnramified (AutomorphicTensorProduct.cv v₀) := by
  obtain ⟨B', hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B S one_ne_zero
  obtain ⟨Q, hQ, hQB, hQD, -⟩ := exists_t1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (le_refl K) B' hB 0
  exact ⟨placeUnderMaximalIdeal₃ K Q, (hB' Q hQB).1, deg1_of Q hQD, degreeOne_conj_place (deg1_of Q hQD)⟩

theorem conjSelfDual_of_conj_eq_inv₂ {ψ : AutomorphicRepresentationsGL.Hecke K} (hu : BaseChangeAndInduction.UH ψ) (h : ∀ x, ψ.χ (AutomorphicRepresentationsGL.cjI (AutomorphicRepresentationsGL.cc0 K) x) = (ψ.χ x)⁻¹) :
    PolarisedDeformation.IsUnitaryConjSelfDual ψ.cusp := by
  refine ⟨(AutomorphicRepresentationsGL.Hecke.unitary_iff _).2 hu, inferInstance, ?_⟩
  rw [LocalCoefficients.Lift.cusp_dual, LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp]
  refine congrArg AutomorphicRepresentationsGL.Hecke.cusp (AutomorphicRepresentationsGL.Hecke.ext' fun x => ?_)
  simp [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.heckeConj_apply, h, AutomorphicRepresentationsGL.Hecke.pow]
end LocalLanglandsCorrespondence.ch
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open PolarisedDeformation (IsUnitaryConjSelfDual)
variable {K : Fld} [NumberField K] [IsCMField K]

theorem chars_th (T : Finset (AutomorphicTensorProduct.Pl K)) (χ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w))
    (hT : ∀ w ∈ T, cv w ∉ T ∧ Continuous (χ w) ∧ IsOfFinOrder (χ w))
    (m : (K →+* ℂ) → ℤ) (hm : ∀ φ, m (ComplexEmbedding.conjugate φ) = -m φ) :
    ∃ θ : Hecke K, UH θ ∧ IsUnitaryConjSelfDual θ.cusp ∧ (∀ φ, θ.cusp.inf φ = {(m φ : ℂ)}) ∧
      (∀ w ∈ T, ∀ u : (ptV K w).Kˣ, ‖(u : (ptV K w).K)‖ = 1 → lch θ w u = χ w u) ∧
      ∀ w ∉ T, cv w ∉ T → θ.Unr w ∨ IsDegreeOneUnramified w := by
  obtain ⟨v₀, hv₀, d0, d1⟩ := exists_v0 (K := K) (T ∪ T.image cv)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_th (K := K) v₀ T (fun w => χ w) (fun w hw => (hT w hw).2.1)
    (fun w => m w.1.embedding) (fun w => mapPlace_complexConj_complexConj w)
  have hu : UH ψ := (Hecke.unitary_iff _).1 (ψ.unitary_of (by
    rw [aI, h2, Finset.prod_eq_one fun w _ => ?_]
    · simp
    · rw [div_eq_one.2 (Units.ext (by simp [unitsConj_val, ← Complex.exp_conj])), one_zpow]))
  have alg : LocalCoefficients.Alg ψ fun τ => -m τ := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    show (ψ.χ ((1, Pi.mulSingle w z), 1) : ℂ) = _
    rw [h2, Finset.prod_eq_single w (fun w' _ h => by simp [h]) (by simp)]
    simp only [Pi.mulSingle_eq_same, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, unitsConj_val, hm,
      neg_neg]
    rw [div_zpow, zpow_neg, div_eq_mul_inv]
  have wt : ψ.cusp.Wt fun τ _ => -m τ := LocalCoefficients.Lift.wt_of alg
  refine ⟨ψ, hu, conjSelfDual_of_conj_eq_inv₂ hu h1, fun φ => ?_, fun w hw u hu' => ?_, fun w hw hcw => ?_⟩
  · rw [(wt φ).2]; simp [AutomorphicRepresentationsGL.rhoB]
  · have := h3 w u (fun e => hv₀ (e ▸ Finset.mem_union_left _ hw))
      (by rw [mapPlace_complexConj]; exact fun e => hv₀ (e ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))
      (by rw [mapPlace_complexConj]; exact (hT w hw).1) hu'
    rw [if_pos hw] at this; exact this
  · by_cases e0 : w = v₀
    · exact .inr (e0 ▸ d0)
    by_cases e1 : cv w = v₀
    · right; rw [← conjPlace_conjPlace₂ w, e1]; exact d1
    left; intro u hu'
    have := h3 w u e0 (by rw [mapPlace_complexConj]; exact e1) (by rw [mapPlace_complexConj]; exact hcw) hu'
    rwa [if_neg hw] at this
end LocalLanglandsCorrespondence.ch
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open PolarisedDeformation (IsUnitaryConjSelfDual)
variable {K : Fld} [NumberField K] [IsCMField K]

theorem chars_xi (h : ChevalleyDegreeOnePlaces) (T : Finset (AutomorphicTensorProduct.Pl K)) (χ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w))
    (hT : ∀ w ∈ T, cv w ∉ T ∧ Continuous (χ w) ∧ IsOfFinOrder (χ w)) :
    ∃ ξ : Hecke K, Fin0 ξ ∧ UH ξ ∧ IsUnitaryConjSelfDual ξ.cusp ∧ (∀ w ∈ T, lch ξ w = χ w) ∧
      ∀ w ∉ T, cv w ∉ T → ξ.Unr w ∨ IsDegreeOneUnramified w := by
  let S := T ∪ T.image cv
  let N := ∏ w ∈ T, orderOf (χ w)
  have hN : 0 < N := Finset.prod_pos fun w hw => (hT w hw).2.2.orderOf_pos
  have ho : ∀ w ∈ T, ∀ y, χ w y ^ N = 1 := fun w hw y => by
    obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem (fun w => orderOf (χ w)) hw
    show χ w y ^ (∏ w ∈ T, orderOf (χ w)) = 1
    rw [e, pow_mul, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply, one_pow]
  obtain ⟨T', hd, hdeg, hch⟩ := h K S S N hN
  have hcS : ∀ w ∈ S, plE (cc0 K) w ∈ S := fun w hw => by
    rw [mapPlace_complexConj]
    rcases Finset.mem_union.1 hw with hw | hw
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
      rw [conjPlace_conjPlace₂]; exact Finset.mem_union_left _ ht
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_xi (K := K) S T T' Finset.subset_union_left hcS hd
    (fun w => χ w) (fun w hw => (hT w hw).2.1) hN ho (fun w => mapPlace_complexConj_complexConj w) (fun r hr1 hr2 => by
      obtain ⟨b, -, hb⟩ := hch r hr1 hr2
      rw [hb]
      exact Finset.prod_eq_one fun t ht => by
        rw [map_pow]; exact (map_pow (χ t) _ N).trans (ho t ht _))
  have fin : Fin0 ψ := by
    obtain ⟨M, hM, hM'⟩ := h3
    exact ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun x => by
      rw [MonoidHom.pow_apply, hM', MonoidHom.one_apply]⟩, h2⟩
  have hu : UH ψ := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order fin
  refine ⟨ψ, fin, hu, conjSelfDual_of_conj_eq_inv₂ hu h1, fun w hw => MonoidHom.ext fun y =>
    h4 w y hw (by rw [mapPlace_complexConj]; exact (hT w hw).1), fun w hw hcw => ?_⟩
  have wS : w ∉ S := fun hS => by
    rcases Finset.mem_union.1 hS with h' | h'
    · exact hw h'
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h'
      exact hcw (by rw [conjPlace_conjPlace₂]; exact ht)
  by_cases e0 : w ∈ T'
  · exact .inr (hdeg w e0)
  by_cases e1 : cv w ∈ T'
  · right; rw [← conjPlace_conjPlace₂ w]; exact degreeOne_conj_place (hdeg _ e1)
  left; intro u hu'
  exact h5 w u wS e0 (by rw [mapPlace_complexConj]; exact e1) hu'
end LocalLanglandsCorrespondence.ch

namespace LocalLanglandsCorrespondence
theorem chars (h : ChevalleyDegreeOnePlaces) : Chars := fun _ _ _ T χ hT =>
  ⟨fun m hm => ch.chars_th T χ hT m hm, ch.chars_xi h T χ hT⟩
end LocalLanglandsCorrespondence
end
end

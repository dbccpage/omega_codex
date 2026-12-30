import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.ActingAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements

open CharactersWithLocalConditions NumberField IsDedekindDomain Module
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl)
open scoped Classical

noncomputable section
namespace DerivedPatching.ThirdPlaceRootOfUnity

theorem ex_over (k : Fld) [NumberField k] (w : Pl k) : ∃ P : Ideal Zb, P.IsMaximal ∧ Ideal.under (𝓞 k) P = w.asIdeal := by
  have := w.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, hP, hl.over.symm⟩

theorem rank_le {l : ℕ} (hl : l.Prime) (F : Fld) [NumberField F]
    (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) (w₀ : Pl F) (h₀ : (l : 𝓞 F) ∈ w₀.asIdeal)
    (s : Finset (Ideal (𝓞 F))) (hs : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w.asIdeal ∈ s) : finrank ℚ F ≤ s.card := by
  have hv0 : w₀.asIdeal.under (𝓞 ℚ) ≠ ⊥ := fun e => by
    have h1 : (l : 𝓞 ℚ) ∈ w₀.asIdeal.under (𝓞 ℚ) := by simpa [Ideal.under, Ideal.mem_comap] using h₀
    rw [e] at h1
    exact hl.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h1)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨w₀.asIdeal.under (𝓞 ℚ), inferInstance, hv0⟩
  have hlv : (l : 𝓞 ℚ) ∈ v.asIdeal := by
    change _ ∈ w₀.asIdeal.under (𝓞 ℚ)
    simpa [Ideal.under, Ideal.mem_comap] using h₀
  have hq : ∀ q : v.asIdeal.primesOver (𝓞 F), ∃ w : Pl F, w.asIdeal = q.1 ∧ (l : 𝓞 F) ∈ w.asIdeal := fun q => by
    have := q.2.1
    have := q.2.2
    refine ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩, rfl, ?_⟩
    rw [Ideal.over_def q.1 v.asIdeal] at hlv
    simpa [Ideal.under, Ideal.mem_comap] using hlv
  have hone : ∀ q : v.asIdeal.primesOver (𝓞 F), q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ) = 1 := fun q => by
    obtain ⟨w, e, hw⟩ := hq q
    obtain ⟨P, hP, hu⟩ := ex_over F w
    have : P.IsMaximal := hP
    have hd : Dec P ⊓ GaloisFixingSubgroupOfAlgebra ℚ ≤ GaloisFixingSubgroupOfAlgebra F := by
      rw [galoisFixingSubgroupOfAlgebra_eq_gal]
      exact inf_le_left.trans (h P hP ((nat_mem_under F P l).1 (hu ▸ hw)))
    obtain ⟨h1, h2⟩ := (CharactersWithLocalConditions.dict ℚ F P).2.2 hd
    rw [hu, e] at h1 h2
    rw [h1, h2, one_mul]
  have : Finite (v.asIdeal.primesOver (𝓞 F)) := by
    rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot (𝓞 F)]
    exact Finite.of_fintype _
  let : Fintype (v.asIdeal.primesOver (𝓞 F)) := Fintype.ofFinite _
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 F)
  simp only [hone, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [← IsIntegralClosure.rank (𝓞 ℚ) ℚ F (𝓞 F), ← hsum, ← Fintype.card_coe s]
  refine Fintype.card_le_of_injective (fun q => ⟨q.1, ?_⟩) fun a b e => Subtype.ext (congrArg (·.1) e)
  obtain ⟨w, e, hw⟩ := hq q
  exact e ▸ hs w hw

theorem zeta (l : ℕ) [Fact l.Prime] : ∃ ζ : PadicAlgCl l, IsPrimitiveRoot ζ 53 :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) 53

end DerivedPatching.ThirdPlaceRootOfUnity

namespace LocalGlobalTorsion.T.RepresentationGluing

theorem zeta53_holds : Zeta53 := by
  intro l _ E hE
  obtain ⟨ζ, hζ⟩ := DerivedPatching.ThirdPlaceRootOfUnity.zeta l
  have hi : IsIntegral ℚ_[l] ζ := Algebra.IsIntegral.isIntegral ζ
  have := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}, le_sup_left, inferInstance, ?_⟩
  have hm : ζ ∈ LocalLiftingRing.OE (E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}) :=
    ⟨(le_sup_right : _ ≤ E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}) (IntermediateField.mem_adjoin_simple_self ℚ_[l] ζ),
      UnitarySimilitudeShimura.Cl.mem_Ol.2 (TameTaylorWilesSystems.ParahoricCharacters.norm_root (n := 53) (by norm_num) hζ.pow_eq_one).le⟩
  exact ⟨⟨ζ, hm⟩, IsPrimitiveRoot.of_map_of_injective (f := (LocalLiftingRing.OE _).subtype) (hf := Subtype.val_injective) hζ⟩

theorem thirdPlaceExists_holds : ThirdPlaceExists := by
  intro l _ F _ _ hB h w₀ h₀
  by_contra hc
  push Not at hc
  have hr := DerivedPatching.ThirdPlaceRootOfUnity.rank_le (Fact.out : l.Prime) F h w₀ h₀ {w₀.asIdeal, (cP (E := F) w₀).asIdeal} fun w hw => by
    by_cases e : w = w₀
    · simp [e]
    · simp [hc w hw e]
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  have h3 := hB.2.1
  have h4 := Finset.card_le_two (a := w₀.asIdeal) (b := (cP (E := F) w₀).asIdeal)
  norm_num at h3
  have h5 : Fintype.card (AutomorphicRepresentationsGL.CP F) = InfinitePlace.nrComplexPlaces F := by
    unfold InfinitePlace.nrComplexPlaces; convert rfl
  omega

end LocalGlobalTorsion.T.RepresentationGluing

import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Weight
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_form
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

section places
variable {K K' : Fld} [NumberField K] [NumberField K']

theorem ex_lies (w : RamanujanSelberg.Pl K') : ∃ P, Lies P w := by
  have := w.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K') Zb)]; exact bot_le)
  exact ⟨P, hP, e⟩

theorem place_liesOver_placeBelow (h : K ≤ K') (w : RamanujanSelberg.Pl K') : PlaceLiesAbove w (AutomorphicTensorProduct.und h w) := by
  obtain ⟨P, hP⟩ := ex_lies w
  exact ⟨P, hP.1, hP.2, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2⟩

theorem eq_placeBelow_of_liesOver (h : K ≤ K') {w : RamanujanSelberg.Pl K'} {v : RamanujanSelberg.Pl K} (hv : PlaceLiesAbove w v) : v = AutomorphicTensorProduct.und h w := by
  obtain ⟨P, -, h1, h2⟩ := hv
  exact HeightOneSpectrum.ext (h2.symm.trans (AutomorphicTensorProduct.under_eq_placeUnder_of_under h1))

theorem exists_liesOverWithResidueDegree_below (h : K ≤ K') (w : RamanujanSelberg.Pl K') : ∃ f, LiesOverWithResidueDegree w (AutomorphicTensorProduct.und h w) f := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w.asIdeal.LiesOver (AutomorphicTensorProduct.und h w).asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm⟩
  have e := Ideal.absNorm_pow_inertiaDeg (AutomorphicTensorProduct.und h w).asIdeal w.asIdeal
  exact ⟨_, place_liesOver_placeBelow h w, e.symm⟩

theorem exists_intermediate_liesOver {F F' : Fld} [NumberField F] [NumberField F'] (hFK : F ≤ K) (hF'K' : F' ≤ K') (hK : K ≤ K')
    {w' : RamanujanSelberg.Pl K'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v) :
    ∃ v' : RamanujanSelberg.Pl F', PlaceLiesAbove w' v' ∧ PlaceLiesAbove v' v := by
  obtain ⟨P, hP⟩ := ex_lies w'
  have hPK : P.under (𝓞 K) = (AutomorphicTensorProduct.und hK w').asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2
  obtain ⟨Q, -, hQ1, hQ2⟩ := hv
  have e1 : P.under (𝓞 F) = (AutomorphicTensorProduct.und hFK (AutomorphicTensorProduct.und hK w')).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hPK
  have e2 : Q.under (𝓞 F) = (AutomorphicTensorProduct.und hFK (AutomorphicTensorProduct.und hK w')).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hQ1
  refine ⟨AutomorphicTensorProduct.und hF'K' w', ⟨P, hP.1, hP.2, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2⟩, ⟨P, hP.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2, ?_⟩⟩
  rw [e1, ← e2, hQ2]
end places

variable {B : Base}

theorem out_of {D D' : Datum B} (hS : ContainsBadPlacesAbove D D') (hK : D.K ≤ D'.K) (n : ℕ)
    (hR : n ≠ 0 → ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) (w' : RamanujanSelberg.Pl D'.K)
    (hw : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w') : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (AutomorphicTensorProduct.und hK w') := by
  rintro ⟨v, hv, hov⟩
  obtain ⟨v', h1, h2⟩ := exists_intermediate_liesOver D.hFK D'.hFK hK hov
  apply hw
  refine ⟨v', ?_, h1⟩
  rcases hv with hv | hv
  · exact Or.inl (hS v' v h2 hv)
  · right
    unfold Datum.AuxiliaryPlaceSet₂ at hv ⊢
    by_cases hn : n = 0
    · simp [hn] at hv
    · simp only [hn, if_false, Set.mem_range] at hv ⊢
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨i', e⟩ := hR hn i v' h2
      exact ⟨i', e.symm⟩

end ArtinGaloisProofs.F8T_form

import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
import Gln.AnabelianGeometry.HilbertianFields.Proofs.GaloisAndHenselianExamples
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open IntermediateField GaloisAndHenselianExamples

theorem hilbertianExamplesAndCounterexamples_of_tied_of_henselian (hIFF : HilbertianFields.HilbertianIffRootlessHilbertian) (hBAS : HilbertianFields.RootlessHilbertianRatAndRatFunc) (hTIE : HilbertianFields.HilbertianOfTied) (hDIA : HilbertianFields.TiedOfDiamondCommutation) (hFIN : HilbertianFields.TiedOfFiniteDeterminingSet) (hGAL : HilbertianFields.GaloisGroupCompactOpenStabilizers) (hQTR : HilbertianFields.TotallyRealNumbersGaloisPythagorean)
    (hNEG : HilbertianFields.NonsquaresOfRootlessHilbertian) (hMVN : HilbertianFields.RootlessSpecializationsManyVariables) (hHen : HilbertianFields.HenselianNotHilbertian) : HilbertianFields.HilbertianExamplesAndCounterexamples := by
  have hQ : Hilbertian ℚ := (hIFF ℚ).2 hBAS.1
  have g : IsGalois ℚ RatAlgebraicClosure₄ := isGalois_rat_algebraicClosure₃
  have ob := fun x => ((hGAL ℚ RatAlgebraicClosure₄).2 x).2
  refine ⟨hTIE ℚ RatAlgebraicClosure₄ _ hQ ?_, hTIE ℚ RatAlgebraicClosure₄ _ hQ ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun k _ _ h => ?_,
    fun p _ => hHen ℤ_[p] ℚ_[p] (henselianRing_padicInt_and_not_isField p).1 (henselianRing_padicInt_and_not_isField p).2, fun k _ => hHen (PowerSeries k) (LaurentSeries k) (henselianRing_powerSeries_and_not_isField k).1 (henselianRing_powerSeries_and_not_isField k).2⟩
  · by_cases m : MovesSomePoint (⊤ : Subgroup (RatAlgebraicClosure₄ ≃ₐ[ℚ] RatAlgebraicClosure₄)) (RatMaximalAbelianExtension : Set RatAlgebraicClosure₄)
    · obtain ⟨c, -, hc⟩ := id m
      exact hDIA _ RatAlgebraicClosure₄ _ ⊤ c ob m hc fun L _ _ x hx f _ _ => ⟨1, fun y _ => one_smul _ y, smul_comm_on_adjoin_rootsOfUnity f c hx⟩
    · exact isTiedToConjugates_of_not_movesSomePoint _ m
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : RatAlgebraicClosure₄) two_pos
    have := fixingSubgroup_normal_of_isGalois₂ TotallyRealNumbers hQTR.1
    have mi : i ∈ TotallyRealNumbers ⊔ adjoin ℚ {a : RatAlgebraicClosure₄ | a ^ 2 = -1} := (le_sup_right : _ ≤ TotallyRealNumbers ⊔ adjoin ℚ {a : RatAlgebraicClosure₄ | a ^ 2 = -1}) (subset_adjoin _ _ hi)
    obtain ⟨b, hb, e⟩ := exists_mem_fixingSubgroup_smul_ne TotallyRealNumbers fun x => hQTR.2.1 i x hi
    exact hFIN _ RatAlgebraicClosure₄ _ TotallyRealNumbers.fixingSubgroup {i} ob ⟨b, hb, i, mi, e⟩ (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact mi)
      fun b hb e => smul_eq_on_sup_adjoin_sqrt_neg_one TotallyRealNumbers hi hb (e i (Finset.mem_singleton_self i))
  · obtain ⟨a, ha⟩ := (hNEG _ ((hIFF _).1 h)).2
    obtain ⟨b, mb, e⟩ := hQTR.2.2 a a.2
    exact ha ⟨⟨b, mb⟩, Subtype.ext (e.symm.trans (pow_two b))⟩
  · obtain ⟨a, ha⟩ := (hNEG _ ((hIFF _).1 h)).1
    exact ha (isSquare_solvableByRad a)
  · obtain ⟨a, ha⟩ := (hNEG _ ((hIFF _).1 h)).1
    exact ha (IsAlgClosed.exists_eq_mul_self a)
  · obtain ⟨a, ha⟩ := (hNEG _ ((hIFF _).1 h)).2
    exact ha (real_isSquare_one_add_sq a)
  · have := (hMVN k ((hIFF k).1 h)).1
    exact not_finite k
end HilbertianFields.HilbertianProofs

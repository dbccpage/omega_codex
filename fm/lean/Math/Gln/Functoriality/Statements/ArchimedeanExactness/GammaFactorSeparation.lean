import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.GammaFactorSeparation
open AutomorphicRepresentationsGL hiding WBC
open TotallyRealFunctoriality.RealPlaceInduction (IsQuotientOfEntire IsNonzeroEntire H)
open TotallyRealFunctoriality.Rx (gW)
theorem entire_inv_comp₂ {G g : ℂ → ℂ} (hG : Differentiable ℂ fun s => (G s)⁻¹) (hg : Differentiable ℂ g) (y : ℂ) (hy : G (g y) ≠ 0) :
    IsNonzeroEntire fun s => (G (g s))⁻¹ :=
  ⟨hG.comp hg, y, inv_ne_zero hy⟩
theorem entireQuotient_ratio {G g g' : ℂ → ℂ} (hG : Differentiable ℂ fun s => (G s)⁻¹) (hg : Differentiable ℂ g) (hg' : Differentiable ℂ g')
    (y y' : ℂ) (hy : G (g y) ≠ 0) (hy' : G (g' y') ≠ 0) : IsQuotientOfEntire fun s => G (g s) / G (g' s) :=
  ⟨_, _, entire_inv_comp₂ hG hg' y' hy', entire_inv_comp₂ hG hg y hy, fun s => (inv_div_inv _ _).symm⟩
theorem gc_one : Gammaℂ 1 ≠ 0 := by
  rw [Gammaℂ_one]
  exact one_div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
theorem entireQuotient_gammaReal_ratio (U e : ℂ) : IsQuotientOfEntire fun s => Gammaℝ (1 - s - U + e) / Gammaℝ (s + U + e) := by
  refine entireQuotient_ratio (G := Gammaℝ) (g := fun s => 1 - s - U + e) (g' := fun s => s + U + e) differentiable_Gammaℝ_inv (by fun_prop) (by fun_prop)
    (e - U) (1 - U - e) ?_ ?_
  · rw [show 1 - (e - U) - U + e = 1 by ring]
    exact Gammaℝ_ne_zero_of_re_pos (by simp)
  · rw [show 1 - U - e + U + e = 1 by ring]
    exact Gammaℝ_ne_zero_of_re_pos (by simp)
theorem gammaQuotient_complexFactor (κ U : ℂ) : IsQuotientOfEntire (TotallyRealFunctoriality.Rx.ComplexGammaRatio κ U) := by
  refine entireQuotient_ratio (G := Gammaℂ) (g := fun s => 1 - s - U + κ) (g' := fun s => s + U + κ) differentiable_Gammaℂ_inv (by fun_prop) (by fun_prop)
    (κ - U) (1 - U - κ) ?_ ?_
  · rw [show 1 - (κ - U) - U + κ = 1 by ring]
    exact gc_one
  · rw [show 1 - U - κ + U + κ = 1 by ring]
    exact gc_one
theorem entireQuotient_realGammaFactor (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (j : Bool) : IsQuotientOfEntire (gW φ j) := by
  induction φ using Multiset.induction_on with
  | empty => exact (show (fun _ => (1 : ℂ)) = gW 0 j from funext fun s => (TotallyRealFunctoriality.Rx.weilGammaFactor_zero j s).symm) ▸ TotallyRealFunctoriality.RealPlaceInduction.IsQuotientOfEntire.one
  | cons a φ ih =>
    have e : gW (a ::ₘ φ) j = fun s => gW {a} j s * gW φ j s := funext fun s => by
      rw [← TotallyRealFunctoriality.Rx.gW_add_eq_mul]; rfl
    rw [e]
    refine TotallyRealFunctoriality.RealPlaceInduction.IsQuotientOfEntire.mul ?_ ih
    obtain ⟨c | c, x⟩ := a
    · rw [show gW {(.inl c, x)} j = _ from funext (TotallyRealFunctoriality.Rx.gW_singleton_inl_eq_GammaReal_div c x j)]
      exact entireQuotient_gammaReal_ratio _ _
    · rw [show gW {(.inr c, x)} j = _ from funext (TotallyRealFunctoriality.Rx.weilGammaFactor_inr c x j)]
      exact gammaQuotient_complexFactor _ _
theorem H_sum {ι : Type} (T : Finset ι) (f : ι → Multiset (ℤ × ℂ)) (l s) : H (∑ i ∈ T, f i) l s = ∏ i ∈ T, H (f i) l s :=
  TotallyRealFunctoriality.RealPlaceInduction.H_bind T.val f l s
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem side {I : Type} [Fintype I] (p : I → BaseChangeAndInduction.UnitaryCuspFormPair k) (g : I → ℂ → ℂ) (b : RP k → Bool) (l : CP k → ℤ) (u : RP k → ℂ) (u' : CP k → ℂ)
    (hP : ∀ i, TotallyRealFunctoriality.Rx.IsProportional₂ (g i) fun s => (∏ v, gW (PhR (p i) v) (b v) (s + u v)) * ∏ v, H (PairComplexParameter (p i) v) (l v) (s + u' v)) :
    TotallyRealFunctoriality.Rx.IsProportional₂ (fun s => ∏ i, g i s) fun s => (∏ v, gW (∑ i, PhR (p i) v) (b v) (s + u v)) * ∏ v, H (∑ i, PairComplexParameter (p i) v) (l v) (s + u' v) :=
  (TotallyRealFunctoriality.RealPlaceInduction.IsProportional.finprod Finset.univ fun i _ => hP i).trans (TotallyRealFunctoriality.Rx.IsProportional₂.of_eq fun s => by
    simp only [TotallyRealFunctoriality.RealPlaceInduction.gW_sum_eq_prod, H_sum, Finset.prod_mul_distrib]
    rw [Finset.prod_comm]
    congr 1
    rw [Finset.prod_comm])
theorem meromorphicOrderAt_gamma_eq₂ (h : ArchimedeanGammaFactorByPlaces) {I J : Type} [Fintype I] [Fintype J] (p : I → BaseChangeAndInduction.UnitaryCuspFormPair k) (q : J → BaseChangeAndInduction.UnitaryCuspFormPair k)
    (eul : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v) (b : RP k → Bool) (l : CP k → ℤ) :
    (∀ w y, meromorphicOrderAt (gW (∑ i, PhR (p i) w) (b w)) y = meromorphicOrderAt (gW (∑ j, PhR (q j) w) (b w)) y) ∧
    ∀ w y, meromorphicOrderAt (H (∑ i, PairComplexParameter (p i) w) (l w)) y = meromorphicOrderAt (H (∑ j, PairComplexParameter (q j) w) (l w)) y := by
  refine TotallyRealFunctoriality.RealPlaceInduction.meromorphicOrderAt_eq_of_separation ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (fun w => (b w).toNat, l) (fun w => gW (∑ i, PhR (p i) w) (b w)) (fun w => gW (∑ j, PhR (q j) w) (b w))
    (fun w => H (∑ i, PairComplexParameter (p i) w) (l w)) (fun w => H (∑ j, PairComplexParameter (q j) w) (l w))
    (fun _ => entireQuotient_realGammaFactor _ _) (fun _ => entireQuotient_realGammaFactor _ _) (fun _ => TotallyRealFunctoriality.RealPlaceInduction.gammaQuotient_H _ _) (fun _ => TotallyRealFunctoriality.RealPlaceInduction.gammaQuotient_H _ _) fun t χ uχ iχ => ?_
  have P := fun r : BaseChangeAndInduction.UnitaryCuspFormPair k => h k r χ b _ l _ iχ
  choose d e hd he hP using fun i => P (p i)
  choose d' e' hd' he' hP' using fun j => P (q j)
  obtain ⟨c, c0, ec⟩ := TotallyRealFunctoriality.RealPlaceInduction.gl ArchimedeanWhittakerTheory.cm_exact_gamma_product BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds p q eul χ uχ d e d' e' hd he hd' he'
  have A := side p _ b l _ _ hP
  have B := side q _ b l _ _ hP'
  exact (TotallyRealFunctoriality.RealPlaceInduction.IsProportional.symm A).trans ((show TotallyRealFunctoriality.Rx.IsProportional₂ _ _ from ⟨c, c0, ec⟩).trans B)
end ArchimedeanWeilGroup.GammaFactorSeparation
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
theorem gx (h : ArchimedeanGammaFactorByPlaces) : WeakLiftArchimedeanExactness := by
  intro k _ I J _ _ p q eul
  refine ⟨fun v s => ?_, fun v s => ?_⟩
  · exact TotallyRealFunctoriality.RealPlaceInduction.fin_re (fun a m => s a (Multiset.mem_add.2 (.inl m))) (fun a m => s a (Multiset.mem_add.2 (.inr m))) fun j x =>
      (GammaFactorSeparation.meromorphicOrderAt_gamma_eq₂ h p q eul (fun _ => j) 0).1 v x
  · obtain ⟨L, hL⟩ := TotallyRealFunctoriality.RealPlaceInduction.exL (∑ i, PairComplexParameter (p i) v + ∑ j, PairComplexParameter (q j) v)
    exact TotallyRealFunctoriality.RealPlaceInduction.fin_co (fun a m => s a (Multiset.mem_add.2 (.inl m))) (fun a m => s a (Multiset.mem_add.2 (.inr m))) L
      (fun a m => hL a (Multiset.mem_add.2 (.inl m))) (fun a m => hL a (Multiset.mem_add.2 (.inr m)))
      ((GammaFactorSeparation.meromorphicOrderAt_gamma_eq₂ h p q eul (fun _ => false) fun _ => L).2 v)
end ArchimedeanWeilGroup
end

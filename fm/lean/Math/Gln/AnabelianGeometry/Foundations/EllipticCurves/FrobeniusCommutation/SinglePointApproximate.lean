import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.UnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusAtApproxPowerPoint : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ δ' < (1 : ℝ), ∀ φ : Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ S.C.toCe.G 1 ∧ (p ∈ NearOriginSubgroup E.la.1 ρ → φ p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G δ') →
  (∀ p₀ p₁ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → IsAwayFromConstantTerms S x' e x₀ → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    φ (p₁ - p₀) + S.C.toCe.cl (ep S x' y' x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ') →
  ∃ δ₂ < (1 : ℝ), δ' ≤ δ₂ ∧ ρ ≤ δ₂ ∧ ∀ (j : Fin (0 + 1)) (w : ℂ_[l]), ‖w‖ < 1 →
    ∃ w' : ℂ_[l], ‖w'‖ < 1 ∧ ‖w' - w ^ l ^ (2 * f)‖ ≤ ρ ∧ ∃ u u' : S.K, U1 u ∧ U1 u' ∧
    φ (E.γ (E.C.toCe.cl (E.C.pt j w))) - S.C.toCe.cl u ∈ S.C.toCe.G δ₂ ∧
    φ (E.γ (E.C.toCe.cl (E.C.pt j w'))) - S.C.toCe.cl u' ∈ S.C.toCe.G δ₂ ∧ HasPowerCoefficients S.C (l ^ (2 * f)) δ₂ u u'

def PointsAtApproxPower : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ (j : Fin (0 + 1)) (w : ℂ_[l]), w ≠ 0 → ‖w‖ < 1 →
  ∃ w' : ℂ_[l], ‖w'‖ < 1 ∧ ‖w' - w ^ l ^ (2 * f)‖ ≤ ρ ∧ ∃ (p₀ p₁ p₀' p₁' : Pt E.la.1) (x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]), HasAffineCoordinates₂ p₀ x₀ y₀ ∧ HasAffineCoordinates₂ p₁ x₁ y₁ ∧ HasAffineCoordinates₂ p₀' x₀' y₀' ∧ HasAffineCoordinates₂ p₁' x₁' y₁' ∧
    IsAwayFromConstantTerms S x' e x₀ ∧ IsAwayFromConstantTerms S x' e x₀' ∧ ‖y₀‖ = 1 ∧ ‖y₀'‖ = 1 ∧ ‖x₁ - x₀‖ < 1 ∧ ‖y₁ - y₀‖ < 1 ∧ ‖x₁' - x₀'‖ < 1 ∧ ‖y₁' - y₀'‖ < 1 ∧
    p₁ - p₀ - E.γ (E.C.toCe.cl (E.C.pt j w)) ∈ NearOriginSubgroup E.la.1 ρ ∧ p₁' - p₀' - E.γ (E.C.toCe.cl (E.C.pt j w')) ∈ NearOriginSubgroup E.la.1 ρ ∧
    ‖x₀' - x₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₀' - y₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖x₁' - x₁ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₁' - y₁ ^ l ^ (2 * f)‖ ≤ ρ

theorem pt_power_compat_of_norm_sub_pow_le {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) {q : ℕ} (hq : Odd q) {δ : ℝ} (hδ : 0 ≤ δ) {j : Fin (r + 1)} {w w' : ℂ_[l]} (h : ‖w' - w ^ q‖ ≤ δ) :
    HasPowerCoefficients C q δ (C.pt j w) (C.pt j w') := by
  intro j' i
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [coeff_pt_eq, coeff_pt_eq]
  by_cases hj : j' = j
  · subst hj
    simp only [Pi.single_eq_same]
    by_cases hi1 : i = -1
    · subst hi1
      simp only [Pi.single_eq_same, show ((-1 : ℤ) = 0) = False by simp, if_false, zero_sub, hq.neg_pow]
      rw [show -w' - -w ^ q = -(w' - w ^ q) by ring, norm_neg]; exact h
    · rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi1]
      split_ifs <;> simp [zero_pow hq0, hδ]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    split_ifs <;> simp [zero_pow hq0, hδ]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem frobenius_on_points_of_approxPowerPoint (hN1 : N1) (hW1 : W1) (hF3 : FrobeniusAtApproxPowerPoint) : ChordClassCoefficientPower := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
  obtain ⟨δ₂, hδ₂, hd', hρ, hw⟩ := hF3 l f r k ρ R Ω κ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
  have hp : l.Prime := Fact.out
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hlρ
  have hGa := E.ok.2.2.2.2.2.2
  have hodd : Odd (l ^ (2 * f)) := (hp.odd_of_ne_two E.ok.1).pow
  have hq0 : l ^ (2 * f) ≠ 0 := (pow_pos hp.pos _).ne'
  have hEC1 : ‖(1 : E.K)‖ ≤ 1 := E.C.toCe.um.2.2.1
  have hSC1 : ‖(1 : S.K)‖ ≤ 1 := S.C.toCe.um.2.2.1
  choose! Wf hWf1 hWfq U U' hU1 hU1' hUa hUb hUq using hw
  refine ⟨δ₂, hδ₂, hd', hρ, fun z n => ?_⟩
  have hg : E.toSv.at z n ∈ E.C.toCe.G 1 := (z.1 n).2
  obtain ⟨t, ht, ht1, -, hgt⟩ := (((hN1 _ E.C.toCe).2.2 1 zero_le_one).1 _).1 hg
  obtain ⟨N, hN, hWN⟩ := hW1 0 (IntegerSubring₃ k) E.D
  have hAlg : IsAlgClosed (⊤ : Subfield ℂ_[l]) := IsAlgClosed.of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨y, hy, hprod⟩ := hWN ℂ_[l] E.K E.C ⊤ t hAlg ht ht1 (fun j i => Subfield.mem_top _)
  have hy1 : ∀ j i, ‖y j i‖ < 1 := fun j i => by
    by_contra hc
    push Not at hc
    have h4 := one_le_pow₀ hc (n := N)
    linarith [(hy j i).2]
  have hyq : ∀ j i, ‖Wf j (y j i)‖ < 1 := fun j i => hWf1 _ _ (hy1 j i)
  have hprod' : 1 + t = ∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2) := by
    rw [hprod, Fintype.prod_prod_type]
  have hAU : ∀ ι : Fin (0 + 1) × Fin N, U1 (E.C.pt ι.1 (y ι.1 ι.2)) := fun ι =>
    lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr _ _) (hy1 _ _)
  have hAU' : ∀ ι : Fin (0 + 1) × Fin N, U1 (E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))) := fun ι =>
    lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr _ _) (hyq _ _)
  have hcA := principalUnit_prod_and_class_prod hN1 E.C.toCe Finset.univ _ (fun ι _ => hAU ι)
  have hcA' := principalUnit_prod_and_class_prod hN1 E.C.toCe Finset.univ _ (fun ι _ => hAU' ι)
  have hclG : ∀ w : E.K, U1 w → E.C.toCe.cl w ∈ E.C.toCe.G 1 := fun w hw =>
    AddSubgroup.subset_closure ⟨w, ⟨hw, (show ‖w - 1‖ < 1 from hw).le⟩, rfl⟩
  have hGam := hGa.2.1
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hEb := hEbd 1 zero_le_one
  have hφ1 : ∀ p ∈ NearOriginSubgroup E.la.1 1, ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G δ' :=
    fun p hp p' hp' => (h1 p hp).2.2 p' hp'
  have hγs : E.γ (E.toSv.at z n) = ∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2))) := by
    rw [hgt, hprod', hcA.2]
    exact map_sum_of_additive_on_addSubgroup _ E.γ hGam _ _ fun ι _ => hclG _ (hAU ι)
  have hps := map_sum_sub_sum_mem_of_add_sub_mem (NearOriginSubgroup E.la.1 1) (S.C.toCe.G δ') φ hφ1 Finset.univ
    (fun ι : Fin (0 + 1) × Fin N => E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2)))) (fun ι _ => hEb _ (hclG _ (hAU ι)))
  have hU := principalUnit_prod_and_class_prod hN1 S.C.toCe Finset.univ (fun ι : Fin (0 + 1) × Fin N => U ι.1 (y ι.1 ι.2))
    (fun ι _ => hU1 _ _ (hy1 _ _))
  have hU' := principalUnit_prod_and_class_prod hN1 S.C.toCe Finset.univ (fun ι : Fin (0 + 1) × Fin N => U' ι.1 (y ι.1 ι.2))
    (fun ι _ => hU1' _ _ (hy1 _ _))
  have c1 : φ (E.γ (E.toSv.at z n)) - S.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, U ι.1 (y ι.1 ι.2)) ∈ S.C.toCe.G δ₂ := by
    rw [hγs, hU.2]
    have e1 : φ (∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2)))) - ∑ ι : Fin (0 + 1) × Fin N, S.C.toCe.cl (U ι.1 (y ι.1 ι.2)) =
        (φ (∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2)))) - ∑ ι : Fin (0 + 1) × Fin N, φ (E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2))))) +
        ∑ ι : Fin (0 + 1) × Fin N, (φ (E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2)))) - S.C.toCe.cl (U ι.1 (y ι.1 ι.2))) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [e1]
    exact add_mem (ringClassFiltration_mono S.C.toCe hd' hps) (AddSubgroup.sum_mem _ fun ι _ => hUa _ _ (hy1 _ _))
  have hTq : HasPowerCoefficients E.C (l ^ (2 * f)) ρ (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2))
      (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))) :=
    (hasPowerCoefficients_prod E.C (2 * f) hlρ hEC1 Finset.univ _ _ (fun ι _ => ⟨norm_le_one_of_u1 E.C.toCe (hAU ι), norm_le_one_of_u1 E.C.toCe (hAU' ι),
      pt_power_compat_of_norm_sub_pow_le E.C hodd hρ0 (hWfq _ _ (hy1 _ _))⟩)).2.2
  have hLf : E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))) ∈ E.C.toCe.G ρ :=
    E.V.md.2.2.2.1 z n (1 + t) _ (by rw [hprod']; exact hcA.1) hgt (by rw [hprod']; exact fun j i => hTq j i)
  have hd1 := ringClassFiltration_mono E.C.toCe P.ul.2.2.2.1.le hLf
  have hc1 := hclG _ hcA'.1
  have hsplit : E.toSv.at (E.V.π z) n = (E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))))
      + E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))) := by abel
  have hγ' : E.γ (E.toSv.at (E.V.π z) n) = E.γ (E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))))
      + ∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2)))) := by
    conv_lhs => rw [hsplit]
    rw [hGam _ hd1 _ hc1, hcA'.2, map_sum_of_additive_on_addSubgroup _ E.γ hGam _ _ fun ι _ => hclG _ (hAU' ι)]
  have hγd := hEbd ρ hρ0 _ hLf
  have hφd := (h1 _ (hEb _ hd1)).2.1 hγd
  have hSg : ∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2)))) ∈ NearOriginSubgroup E.la.1 1 :=
    AddSubgroup.sum_mem _ fun ι _ => hEb _ (hclG _ (hAU' ι))
  have hadd := hφ1 _ (hEb _ hd1) _ hSg
  have hps' := map_sum_sub_sum_mem_of_add_sub_mem (NearOriginSubgroup E.la.1 1) (S.C.toCe.G δ') φ hφ1 Finset.univ
    (fun ι : Fin (0 + 1) × Fin N => E.γ (E.C.toCe.cl (E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))))) (fun ι _ => hEb _ (hclG _ (hAU' ι)))
  have c2 : φ (E.γ (E.toSv.at (E.V.π z) n)) - S.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, U' ι.1 (y ι.1 ι.2)) ∈ S.C.toCe.G δ₂ := by
    rw [hγ', hU'.2]
    have h9 : ∑ ι : Fin (0 + 1) × Fin N, (φ (E.γ (E.C.toCe.cl (E.C.pt ι.1 (Wf ι.1 (y ι.1 ι.2))))) - S.C.toCe.cl (U' ι.1 (y ι.1 ι.2))) ∈ S.C.toCe.G δ₂ :=
      AddSubgroup.sum_mem _ fun ι _ => hUb _ _ (hy1 _ _)
    have h8 := add_mem (ringClassFiltration_mono S.C.toCe hd' (add_mem (add_mem hadd hφd) hps')) h9
    convert h8 using 1
    rw [Finset.sum_sub_distrib]
    abel
  have c3 := (hasPowerCoefficients_prod S.C (2 * f) (hlρ.trans hρ) hSC1 Finset.univ (fun ι : Fin (0 + 1) × Fin N => U ι.1 (y ι.1 ι.2))
    (fun ι : Fin (0 + 1) × Fin N => U' ι.1 (y ι.1 ι.2))
    (fun ι _ => ⟨norm_le_one_of_u1 S.C.toCe (hU1 _ _ (hy1 _ _)), norm_le_one_of_u1 S.C.toCe (hU1' _ _ (hy1 _ _)), hUq _ _ (hy1 _ _)⟩)).2.2
  exact ⟨_, _, hU.1, hU'.1, c1, c2, fun j i => c3 j i⟩


theorem frobeniusAtApproxPowerPoint_of (hN1 : N1) (hF3p : PointsAtApproxPower) (hF2t : ChordUnitPowerTransport) : FrobeniusAtApproxPowerPoint := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
  have hp : l.Prime := Fact.out
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hGa := E.ok.2.2.2.2.2.2
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hclG : ∀ w : E.K, U1 w → E.C.toCe.cl w ∈ E.C.toCe.G 1 := fun w hw =>
    AddSubgroup.subset_closure ⟨w, ⟨hw, (show ‖w - 1‖ < 1 from hw).le⟩, rfl⟩
  have hφ0 : φ 0 ∈ S.C.toCe.G δ' := by
    have h := (h1 0 (zero_mem _)).2.2 0 (zero_mem _)
    rw [add_zero, sub_self, zero_sub, neg_mem_iff] at h
    exact h
  have hγ0 : E.γ 0 = 0 := by
    have h := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    have h2 : E.γ 0 + 0 = E.γ 0 + E.γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hGm : ∀ g, g ∈ S.C.toCe.G δ' → g ∈ S.C.toCe.G (max δ' ρ) := fun g hg => ringClassFiltration_mono S.C.toCe (le_max_left δ' ρ) hg
  refine ⟨max δ' ρ, max_lt hδ' hρ1, le_max_left _ _, le_max_right _ _, fun j w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hq0 : (0 : ℂ_[l]) ^ l ^ (2 * f) = 0 := zero_pow (pow_pos hp.pos _).ne'
    refine ⟨0, by simp, by simp only [hq0, sub_zero, norm_zero]; exact (norm_nonneg _).trans hlρ, 1, 1, show ‖(1 : S.K) - 1‖ < 1 by simp, show ‖(1 : S.K) - 1‖ < 1 by simp, ?_, ?_,
      hasPowerCoefficients_one S.C (pow_pos hp.pos _).ne' ((norm_nonneg _).trans (hlρ.trans (le_max_right _ _)))⟩
    · rw [laurent_discPoint_zero, ringClass_one hN1, ringClass_one hN1, hγ0, sub_zero]; exact hGm _ hφ0
    · rw [laurent_discPoint_zero, ringClass_one hN1, ringClass_one hN1, hγ0, sub_zero]; exact hGm _ hφ0
  obtain ⟨w', hw'1, hw'q, p₀, p₁, p₀', p₁', x₀, y₀, x₁, y₁, x₀', y₀', x₁', y₁', hC0, hC1, hC0', hC1', hO, hO', hy0, hy0', hx1, hy1, hx1', hy1',
    hd, hd', a1, a2, a3, a4⟩ := hF3p l f r k ρ R Ω κ P b a ε E S x' y' e hSh j w hw0 hw
  obtain ⟨hep, hep', hT⟩ := hF2t l f r k ρ R Ω κ P b a ε E S x' y' e hSh x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' hO hO' hy0 hy0' hx1 hy1
    hx1' hy1' a1 a2 a3 a4
  have hc := h3 p₀ p₁ x₀ y₀ x₁ y₁ hC0 hC1 hO hy0 hx1 hy1
  have hc' := h3 p₀' p₁' x₀' y₀' x₁' y₁' hC0' hC1' hO' hy0' hx1' hy1'
  obtain ⟨v, hv1, hv, -⟩ := (hN1 _ S.C.toCe).1 _ hep
  obtain ⟨v', hv1', hv', -⟩ := (hN1 _ S.C.toCe).1 _ hep'
  have hvU : U1 v := lt_of_le_of_lt hv1 hep
  have hvU' : U1 v' := lt_of_le_of_lt hv1' hep'
  have hclv : ∀ A B : S.K, U1 A → U1 B → A * B = 1 → S.C.toCe.cl B = -S.C.toCe.cl A := fun A B hA hB hAB => by
    have h := ((hN1 _ S.C.toCe).2.1 _ _ (isUnit_of_principalUnit₃ hN1 S.C.toCe hA) (isUnit_of_principalUnit₃ hN1 S.C.toCe hB)).1
    rw [hAB, ringClass_one hN1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have key : ∀ (q₀ q₁ : Pt E.la.1) (Q : E.C.toCe.Q) (A B : S.K), Q ∈ E.C.toCe.G 1 → q₁ - q₀ - E.γ Q ∈ NearOriginSubgroup E.la.1 ρ →
      φ (q₁ - q₀) + S.C.toCe.cl A ∈ S.C.toCe.G δ' → S.C.toCe.cl B = -S.C.toCe.cl A →
      φ (E.γ Q) - S.C.toCe.cl B ∈ S.C.toCe.G (max δ' ρ) := by
    intro q₀ q₁ Q A B hQ hdd hcc hB
    have hP : E.γ Q ∈ NearOriginSubgroup E.la.1 1 := hEbd 1 zero_le_one Q hQ
    have hd1 : q₁ - q₀ - E.γ Q ∈ NearOriginSubgroup E.la.1 1 := nearOriginSubgroup_mono₂ _ hρ1.le hdd
    have hadd := (h1 _ hP).2.2 _ hd1
    have hφd := (h1 _ hd1).2.1 hdd
    have e : E.γ Q + (q₁ - q₀ - E.γ Q) = q₁ - q₀ := by abel
    rw [e] at hadd
    rw [hB, sub_neg_eq_add]
    have h4 := sub_mem (sub_mem hcc hadd) hφd
    apply hGm
    convert h4 using 1
    abel
  have hpt : U1 (E.C.pt j w) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr j w) hw
  have hpt' : U1 (E.C.pt j w') := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr j _) hw'1
  have hTv := hasPowerCoefficients_inv S.C (2 * f) hlρ (norm_le_one_of_u1 S.C.toCe hep) (norm_le_one_of_u1 S.C.toCe hep') (norm_le_one_of_u1 S.C.toCe hvU)
    (norm_le_one_of_u1 S.C.toCe hvU') hv hv' hT
  exact ⟨w', hw'1, hw'q, v, v', hvU, hvU', key p₀ p₁ _ _ v (hclG _ hpt) hd hc (hclv _ _ hep hvU hv),
    key p₀' p₁' _ _ v' (hclG _ hpt') hd' hc' (hclv _ _ hep' hvU' hv'), fun j i => (hTv j i).trans (le_max_right _ _)⟩


end PadicSections.G.LocalCurveModels

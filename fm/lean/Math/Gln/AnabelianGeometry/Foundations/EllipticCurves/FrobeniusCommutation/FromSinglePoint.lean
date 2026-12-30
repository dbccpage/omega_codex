import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.SinglePoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chordClassCoefficientPower_of_singlePoint (hN1 : N1) (hW1 : W1) (hF2 : SinglePointCoefficientPower) : ChordClassCoefficientPower := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
  obtain ⟨δ₂, hδ₂, hd', hρ, hw⟩ := hF2 l f r k ρ R Ω κ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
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
  choose! U U' hU1 hU1' hUa hUb hUq using hw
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
  have hyq : ∀ j i, ‖y j i ^ l ^ (2 * f)‖ < 1 := fun j i => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hy1 j i) hq0
  have hprod' : 1 + t = ∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2) := by
    rw [hprod, Fintype.prod_prod_type]
  have hAU : ∀ ι : Fin (0 + 1) × Fin N, U1 (E.C.pt ι.1 (y ι.1 ι.2)) := fun ι =>
    lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr _ _) (hy1 _ _)
  have hAU' : ∀ ι : Fin (0 + 1) × Fin N, U1 (E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))) := fun ι =>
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
      (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))) :=
    (hasPowerCoefficients_prod E.C (2 * f) hlρ hEC1 Finset.univ _ _ (fun ι _ => ⟨norm_le_one_of_u1 E.C.toCe (hAU ι), norm_le_one_of_u1 E.C.toCe (hAU' ι),
      fun j i => (hasPowerCoefficients_discPoint E.C hodd _ _ j i).trans hρ0⟩)).2.2
  have hLf : E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))) ∈ E.C.toCe.G ρ :=
    E.V.md.2.2.2.1 z n (1 + t) _ (by rw [hprod']; exact hcA.1) hgt (by rw [hprod']; exact fun j i => hTq j i)
  have hd1 := ringClassFiltration_mono E.C.toCe P.ul.2.2.2.1.le hLf
  have hc1 := hclG _ hcA'.1
  have hsplit : E.toSv.at (E.V.π z) n = (E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))))
      + E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))) := by abel
  have hγ' : E.γ (E.toSv.at (E.V.π z) n) = E.γ (E.toSv.at (E.V.π z) n - E.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))))
      + ∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f)))) := by
    conv_lhs => rw [hsplit]
    rw [hGam _ hd1 _ hc1, hcA'.2, map_sum_of_additive_on_addSubgroup _ E.γ hGam _ _ fun ι _ => hclG _ (hAU' ι)]
  have hγd := hEbd ρ hρ0 _ hLf
  have hφd := (h1 _ (hEb _ hd1)).2.1 hγd
  have hSg : ∑ ι : Fin (0 + 1) × Fin N, E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f)))) ∈ NearOriginSubgroup E.la.1 1 :=
    AddSubgroup.sum_mem _ fun ι _ => hEb _ (hclG _ (hAU' ι))
  have hadd := hφ1 _ (hEb _ hd1) _ hSg
  have hps' := map_sum_sub_sum_mem_of_add_sub_mem (NearOriginSubgroup E.la.1 1) (S.C.toCe.G δ') φ hφ1 Finset.univ
    (fun ι : Fin (0 + 1) × Fin N => E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))))) (fun ι _ => hEb _ (hclG _ (hAU' ι)))
  have c2 : φ (E.γ (E.toSv.at (E.V.π z) n)) - S.C.toCe.cl (∏ ι : Fin (0 + 1) × Fin N, U' ι.1 (y ι.1 ι.2)) ∈ S.C.toCe.G δ₂ := by
    rw [hγ', hU'.2]
    have h9 : ∑ ι : Fin (0 + 1) × Fin N, (φ (E.γ (E.C.toCe.cl (E.C.pt ι.1 (y ι.1 ι.2 ^ l ^ (2 * f))))) - S.C.toCe.cl (U' ι.1 (y ι.1 ι.2))) ∈ S.C.toCe.G δ₂ :=
      AddSubgroup.sum_mem _ fun ι _ => hUb _ _ (hy1 _ _)
    have h8 := add_mem (ringClassFiltration_mono S.C.toCe hd' (add_mem (add_mem hadd hφd) hps')) h9
    convert h8 using 1
    rw [Finset.sum_sub_distrib]
    abel
  have c3 := (hasPowerCoefficients_prod S.C (2 * f) (hlρ.trans hρ) hSC1 Finset.univ (fun ι : Fin (0 + 1) × Fin N => U ι.1 (y ι.1 ι.2))
    (fun ι : Fin (0 + 1) × Fin N => U' ι.1 (y ι.1 ι.2))
    (fun ι _ => ⟨norm_le_one_of_u1 S.C.toCe (hU1 _ _ (hy1 _ _)), norm_le_one_of_u1 S.C.toCe (hU1' _ _ (hy1 _ _)), hUq _ _ (hy1 _ _)⟩)).2.2
  exact ⟨_, _, hU.1, hU'.1, c1, c2, fun j i => c3 j i⟩

end PadicSections.G.LocalCurveModels

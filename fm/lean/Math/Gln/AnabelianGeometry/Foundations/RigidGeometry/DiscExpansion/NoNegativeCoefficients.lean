import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LinearFactorEvaluation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.ValuationCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
  {K : Type} [NormedCommRing K] (L : Lr 0 ℂ_[l] K)
def PSp (x : K) : Prop := ∀ n < (0 : ℤ), L.co x 0 n = 0
theorem ps_form {x : K} (hx : PSp L x) : x = L.of (ps (fun n : ℕ => L.co x 0 (n : ℤ))) ∧ ∃ B : ℝ, ∀ n : ℕ, ‖L.co x 0 (n : ℤ)‖ ≤ B := by
  obtain ⟨⟨B, hB⟩, -⟩ := (L.rg (L.co x)).1 ⟨x, rfl⟩
  refine ⟨coinj L ?_, B, fun n => hB 0 n⟩
  rw [ps_co L _ ⟨B, fun n => hB 0 n⟩]
  funext j i
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  unfold ps
  split_ifs with h
  · show L.co x 0 i = L.co x 0 (i.toNat : ℤ)
    rw [Int.toNat_of_nonneg h]
  · exact hx i (by omega)
theorem psp_mul {x y : K} (hx : PSp L x) (hy : PSp L y) : PSp L (x * y) := by
  obtain ⟨ex, Bx, hBx⟩ := ps_form L hx
  obtain ⟨ey, By, hBy⟩ := ps_form L hy
  intro n hn
  rw [ex, ey, mul_ps L _ _ ⟨Bx, hBx⟩ ⟨By, hBy⟩]
  simp [ps, not_le.2 hn]
theorem psp_prod : ∀ (m : ℕ) (f : Fin m → K), (∀ s, PSp L (f s)) → ‖(1 : K)‖ ≤ 1 → PSp L (∏ s, f s)
  | 0, f, _, _ => by
    intro n hn
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [← map_one L.c, L.cs]
    simp [hn.ne]
  | m + 1, f, hf, h1 => by
    rw [Fin.prod_univ_succ]
    exact psp_mul L (hf 0) (psp_prod m (fun s => f s.succ) (fun s => hf s.succ) h1)
variable (hc : D1LocP M k τ wj tj c)
include hc
theorem expansion_isPowerSeries_of_isRegularOverDisc {y : F} (hy : IsRegularOverDisc M wj y) : PSp L (ph L b c y) := by
  intro n hn
  rw [co_ph_eq_ps_cf L hc hy]
  simp [ps, not_le.2 hn]
theorem unit_off {P : HPlace Ω F} {z zP : Ω} (hvP : Val P tj zP) (hne : zP ≠ z) :
    P.1.valuation (tj - algebraMap Ω F z) = 1 := by
  have e : tj - algebraMap Ω F z = (tj - algebraMap Ω F zP) + algebraMap Ω F (zP - z) := by rw [map_sub]; ring
  have h1 : P.1.valuation (algebraMap Ω F (zP - z)) = 1 := Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ P (sub_ne_zero.2 hne)
  have h2 : P.1.valuation (tj - algebraMap Ω F zP) < P.1.valuation (algebraMap Ω F (zP - z)) := by
    rw [h1]; exact hvP
  rw [e, Valuation.map_add_eq_of_lt_right _ h2, h1]
theorem dv {P : HPlace Ω F} {z : Ω} (hP : M.PlaceReducesTo₂ P wj) (hv : Val P tj z) (hu : IsUnif P (tj - algebraMap Ω F z))
    (huq : ∀ P', M.PlaceReducesTo₂ P' wj → Val P' tj z → P' = P) {y : F} (hy : IsRegularOverDisc M wj y) {h : K} (hh : PSp L h)
    (he : ph L b c y = ph L b c (tj - algebraMap Ω F z) * h) :
    IsRegularOverDisc M wj (y / (tj - algebraMap Ω F z)) ∧ ph L b c (y / (tj - algebraMap Ω F z)) = h := by
  obtain ⟨z', hz', hv', -⟩ := hc.pt P hP
  have hz : ‖b.j z‖ < 1 := by rw [← APEv.val_unique hv' hv]; exact hz'
  obtain ⟨v, hyv⟩ := hc.vl P y hP (hy P hP)
  have hs := hc.ev P z hP hv y v hy hyv
  obtain ⟨hform, B, hB⟩ := ps_form L hh
  have hco : ∀ n : ℕ, b.j (c y n) = cv (lin (b.j z)) (fun n : ℕ => L.co h 0 (n : ℤ)) n := by
    intro n
    have h1 := congrArg (fun x => L.co x 0 (n : ℤ)) he
    rw [co_ph_eq_ps_cf L hc hy, ph_sub_algebraMap L hc, hform, mul_ps L _ _ (lin_bd _) ⟨B, hB⟩] at h1
    simpa [ps, cf] using h1
  have h0 : HasSum (fun n : ℕ => b.j (c y n) * b.j z ^ n) 0 := by
    have h1 := ev_lin hz (fun n : ℕ => L.co h 0 (n : ℤ)) ⟨B, hB⟩
    have e : (fun n : ℕ => b.j (c y n) * b.j z ^ n) = (fun n => cv (lin (b.j z)) (fun n : ℕ => L.co h 0 (n : ℤ)) n * b.j z ^ n) := by
      funext n; rw [hco n]
    rw [e]; exact h1
  have hv0 : v = 0 := by
    have h1 := hs.unique h0
    exact (map_eq_zero_iff b.j b.j.injective).1 h1
  have hyP : P.1.valuation y < 1 := by
    have h1 : P.1.valuation (y - algebraMap Ω F v) < 1 := hyv
    rwa [hv0, map_zero, sub_zero] at h1
  have hne : tj - algebraMap Ω F z ≠ 0 := fun h0 => by
    have h1 := Voc_unif_ne_zero P hu
    rw [h0, map_zero] at h1
    exact h1 rfl
  have hL : IsRegularOverDisc M wj (y / (tj - algebraMap Ω F z)) := by
    intro P' hP'
    by_cases hPP : P' = P
    · subst hPP
      rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
      have h1 := hu.2 y hyP
      have h2 : P'.1.valuation (tj - algebraMap Ω F z) ≠ 0 := Voc_unif_ne_zero P' hu
      calc P'.1.valuation y * (P'.1.valuation (tj - algebraMap Ω F z))⁻¹
          ≤ P'.1.valuation (tj - algebraMap Ω F z) * (P'.1.valuation (tj - algebraMap Ω F z))⁻¹ := mul_le_mul_of_nonneg_right h1 zero_le
        _ = 1 := mul_inv_cancel₀ h2
    · obtain ⟨z2, -, hv2, -⟩ := hc.pt P' hP'
      have hzz : z2 ≠ z := fun h2 => hPP (huq P' hP' (h2 ▸ hv2))
      have hT := unit_off hc hv2 hzz
      have hinv : (tj - algebraMap Ω F z)⁻¹ ∈ P'.1 := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hT, inv_one]
      rw [div_eq_mul_inv]
      exact P'.1.mul_mem _ _ (hy P' hP') hinv
  refine ⟨hL, ?_⟩
  have h1 : ph L b c y = ph L b c (tj - algebraMap Ω F z) * ph L b c (y / (tj - algebraMap Ω F z)) := by
    rw [← disc_expansion_mul L hc (isRegularOverDisc_sub_algebraMap hc z) hL]
    congr 1
    field_simp
  have hunit : ph L b c (tj - algebraMap Ω F z) * L.of (gz (b.j z)) = 1 := by rw [ph_sub_algebraMap L hc]; exact lin_inv L hz
  linear_combination (h - ph L b c (y / (tj - algebraMap Ω F z))) * hunit - L.of (gz (b.j z)) * h1 + L.of (gz (b.j z)) * he
theorem disc_division_induction : ∀ (m : ℕ) (zs : Fin m → Ω), (∀ s, ‖b.j (zs s)‖ < 1) → ∀ y, IsRegularOverDisc M wj y → ∀ h : K, PSp L h →
    ph L b c y = (∏ s, ph L b c (tj - algebraMap Ω F (zs s))) * h →
    ∀ P, M.PlaceReducesTo₂ P wj → y / (∏ s, (tj - algebraMap Ω F (zs s))) ∈ P.1
  | 0, zs, _, y, hy, h, _, _, P, hP => by simpa using hy P hP
  | m + 1, zs, hz, y, hy, h, hh, he, P, hP => by
    obtain ⟨zP, -, hvP, huP, huqP⟩ := hc.pt P hP
    rw [Fin.prod_univ_succ] at he ⊢
    have h1 : ‖(1 : K)‖ ≤ 1 := boundedLaurent_norm_one_le L
    have hrest : PSp L (∏ s : Fin m, ph L b c (tj - algebraMap Ω F (zs s.succ))) :=
      psp_prod L m _ (fun s => expansion_isPowerSeries_of_isRegularOverDisc L hc (isRegularOverDisc_sub_algebraMap hc _)) h1
    by_cases h0 : Val P tj (zs 0)
    · have e0 : zs 0 = zP := APEv.val_unique h0 hvP
      obtain ⟨hL1, hph1⟩ := dv L hc hP h0 (e0 ▸ huP) (fun P' hP' hv' => huqP P' hP' (e0 ▸ hv')) hy
        (psp_mul L hrest hh) (by rw [he, mul_assoc])
      have key := disc_division_induction m (fun s => zs s.succ) (fun s => hz s.succ) _ hL1 h hh hph1 P hP
      rw [div_mul_eq_div_div]
      exact key
    · have hzz : zP ≠ zs 0 := fun h' => h0 (h' ▸ hvP)
      have hT := unit_off hc hvP hzz
      have hinv : (tj - algebraMap Ω F (zs 0))⁻¹ ∈ P.1 := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hT, inv_one]
      have key := disc_division_induction m (fun s => zs s.succ) (fun s => hz s.succ) y hy (ph L b c (tj - algebraMap Ω F (zs 0)) * h)
        (psp_mul L (expansion_isPowerSeries_of_isRegularOverDisc L hc (isRegularOverDisc_sub_algebraMap hc _)) hh) (by rw [he]; ring) P hP
      rw [mul_comm (tj - algebraMap Ω F (zs 0)), div_mul_eq_div_div, div_eq_mul_inv]
      exact P.1.mul_mem _ _ key hinv
variable {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hex
theorem nm2 (a : F) : IsRegularOverDisc M wj a ↔ ∀ n < (0 : ℤ), L.co (ex a) 0 n = 0 := by
  refine ⟨coeff_neg_eq_zero_of_regular L hc hex a, fun h => ?_⟩
  obtain ⟨m, z, hz, hL, he⟩ := hex.2 a
  have hd1 := dU L hc z hz
  have hph : ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a) = (∏ s, ph L b c (tj - algebraMap Ω F (z s))) * ex a := by
    rw [← (isRegularOverDisc_prod_and_ph_prod L hc _ _ (fun s => isRegularOverDisc_sub_algebraMap hc (z s))).2, he]
    linear_combination (-(ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a))) * hd1
  intro P hP
  have key := disc_division_induction L hc m z hz _ hL (ex a) h hph P hP
  rwa [mul_div_cancel_left₀ a (d_ne hc L z hz)] at key
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels

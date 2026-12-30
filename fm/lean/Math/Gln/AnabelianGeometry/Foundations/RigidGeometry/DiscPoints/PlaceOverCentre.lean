import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.CentreStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.OffBadPlaces
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem unique_place_over_centre_holds (hX1 : X1) : UniquePlaceOverCentre := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q hval j Wp hWp
  obtain ⟨-, -, hκac, -, -, hFf, -, -, -⟩ := hX (X.w j).1
  have : IsAlgClosed κ := hκac
  have hle : (X.w j).2.1 ≤ (Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) := by
    intro y hy
    rw [ValuationSubring.mem_comap]
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd (X.w j).1).2.2.1 y
    have hred : M.red (X.w j).1 x = M.R (X.w j).1 ⟨x, hx⟩ := by simp [GaussModel.red, hx]
    rw [← hred] at hy ⊢
    obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hFf (X.w j).2 hy
    obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    have hneg := ((((X.xp.2.2 x).2.2.2 j).2.2 hx c0).1 hc).2
    have hv := hval j 0 (by simp) x hx hneg
    exact (ValuationSubring.valuation_le_one_iff _ _).1 (val_valuation_le_one hv)
  have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have hV : X.ta j ∈ M.V (X.w j).1 := (((X.xp.2.2 (X.ta j)).2.2.2 j).1).2 fun n => by
    rw [hco]; by_cases hn : n = 1
    · subst hn; simp
    · rw [Pi.single_eq_of_ne hn]; simp
  have hneg : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
    rw [hco, Pi.single_eq_of_ne (by omega)]; simp
  have hv := hval j 0 (by simp) (X.ta j) hV hneg
  have hs : (∑' n : ℕ, rd (S.C.co (X.ex (X.ta j)) j n) * (0 : B) ^ n) = rd (S.C.co (X.ex (X.ta j)) j 0) := by
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
  have h0 : rd (S.C.co (X.ex (X.ta j)) j 0) = 0 := by
    rw [hco, Pi.single_eq_of_ne (by omega)]
    have := h1 0
    simpa using this
  rw [hs, h0] at hv
  have hu : IsUnif (X.w j).2 (M.red _ (X.ta j)) := (X.pl.2.2.2.2 j).2.2.1
  have hne : M.red (X.w j).1 (X.ta j) ≠ 0 := fun h0 => Voc_unif_ne_zero (X.w j).2 hu (by rw [h0, map_zero])
  have hlt : (Q j 0).1.valuation (algebraMap _ (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) < 1 := by
    have := hv; unfold ArtinSchreierPicard.Val PadicSections.V.IsValueAtPlace at this; simpa using this
  have htop : (Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) ≠ ⊤ := by
    intro htop
    have hmem : (M.red (X.w j).1 (X.ta j))⁻¹ ∈ (Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap, map_inv₀] at hmem
    have h1' := (ValuationSubring.valuation_le_one_iff _ _).2 hmem
    rw [map_inv₀] at h1'
    have hne' : (Q j 0).1.valuation (algebraMap _ (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero]; exact hne
    have := mul_lt_one_of_lt_of_le hlt h1'
    rw [mul_inv_cancel₀ hne'] at this
    exact lt_irrefl _ this
  let W0 : HPlace κ (M.Fb (X.w j).1) := ⟨(Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)),
    fun c => hle ((X.w j).2.2.1 c), htop⟩
  have hW0 := place_eq_of_le₄ hFf (X.w j).2 W0 hle
  have hQ0 : (Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) = (X.w j).2.1 := by
    have := congrArg Subtype.val hW0
    exact this
  obtain ⟨φ, -, hφ⟩ := (hX1 l κ (M.Fb (X.w j).1) B (L (X.w j).1) (hX (X.w j).1)).1
  obtain ⟨W', -, huniq⟩ := (hφ (X.w j).2).1
  exact (huniq Wp hWp).trans (huniq (Q j 0) hQ0).symm
end PadicSections.G.LocalCurveModels

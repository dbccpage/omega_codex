import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.OffBadPlaces
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2MOv
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem le_comap_disc_place (U : TiltedModelCover X Y) (j : Fin (r + 1)) (z : B) (hz : ‖z‖ < 1) :
    (X.w j).2.1 ≤ (U.Q j z).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) := by
  obtain ⟨-, -, hκac, -, -, hFf, -, -, -⟩ := U.xt.1 (X.w j).1
  have : IsAlgClosed κ := hκac
  intro y hy
  rw [ValuationSubring.mem_comap]
  obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd (X.w j).1).2.2.1 y
  have hred : M.red (X.w j).1 x = M.R (X.w j).1 ⟨x, hx⟩ := by simp [GaussModel.red, hx]
  rw [← hred] at hy ⊢
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hFf (X.w j).2 hy
  obtain ⟨c0, rfl⟩ := b.ok.2.1 c
  have hneg := ((((X.xp.2.2 x).2.2.2 j).2.2 hx c0).1 hc).2
  have hv := (U.pt j z hz).2 x hx hneg
  exact (ValuationSubring.valuation_le_one_iff _ _).1 (val_valuation_le_one hv)

theorem eq_of_comap_disc_place_eq (U : TiltedModelCover X Y) (j : Fin (r + 1)) (z : B) (hz : ‖z‖ < 1) (W : HPlace κ (M.Fb (X.w j).1))
    (h : (U.Q j z).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) = W.1) : W = (X.w j).2 := by
  obtain ⟨-, -, hκac, -, -, hFf, -, -, -⟩ := U.xt.1 (X.w j).1
  have : IsAlgClosed κ := hκac
  exact place_eq_of_le₄ hFf (X.w j).2 W (h ▸ le_comap_disc_place U j z hz)

theorem value_ta_at_disc_centre (U : TiltedModelCover X Y) (j : Fin (r + 1)) :
    ArtinSchreierPicard.Val (U.Q j 0) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) 0 := by
  have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have hV : X.ta j ∈ M.V (X.w j).1 := (((X.xp.2.2 (X.ta j)).2.2.2 j).1).2 fun n => by
    rw [hco]; by_cases hn : n = 1
    · subst hn; simp
    · rw [Pi.single_eq_of_ne hn]; simp
  have hneg : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
    rw [hco, Pi.single_eq_of_ne (by omega)]; simp
  have hv := (U.pt j 0 (by simp)).2 (X.ta j) hV hneg
  have hs : (∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j)) j n) * (0 : B) ^ n) = U.rd (S.C.co (X.ex (X.ta j)) j 0) := by
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
  have h0 : U.rd (S.C.co (X.ex (X.ta j)) j 0) = 0 := by
    rw [hco, Pi.single_eq_of_ne (by omega)]
    have := U.xt.2.1 0
    simpa using this
  rw [hs, h0] at hv
  exact hv

theorem comap_disc_centre_eq (U : TiltedModelCover X Y) (j : Fin (r + 1)) :
    (U.Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) = (X.w j).2.1 := by
  obtain ⟨-, -, hκac, -, -, hFf, -, -, -⟩ := U.xt.1 (X.w j).1
  have : IsAlgClosed κ := hκac
  have hle := le_comap_disc_place U j 0 (by simp)
  have hu : IsUnif (X.w j).2 (M.red _ (X.ta j)) := (X.pl.2.2.2.2 j).2.2.1
  have hne : M.red (X.w j).1 (X.ta j) ≠ 0 := fun h0 => Voc_unif_ne_zero (X.w j).2 hu (by rw [h0, map_zero])
  have hv := value_ta_at_disc_centre U j
  have hlt : (U.Q j 0).1.valuation (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) < 1 := by
    have := hv; unfold ArtinSchreierPicard.Val PadicSections.V.IsValueAtPlace at this; simpa using this
  have htop : (U.Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) ≠ ⊤ := by
    intro htop
    have hmem : (M.red (X.w j).1 (X.ta j))⁻¹ ∈ (U.Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap, map_inv₀] at hmem
    have h1 := (ValuationSubring.valuation_le_one_iff _ _).2 hmem
    rw [map_inv₀] at h1
    have hne' : (U.Q j 0).1.valuation (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero]; exact hne
    have := mul_lt_one_of_lt_of_le hlt h1
    rw [mul_inv_cancel₀ hne'] at this
    exact lt_irrefl _ this
  let W : HPlace κ (M.Fb (X.w j).1) := ⟨(U.Q j 0).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)),
    fun c => hle ((X.w j).2.2.1 c), htop⟩
  have := place_eq_of_le₄ hFf (X.w j).2 W hle
  exact (congrArg Subtype.val this).symm ▸ rfl
end U2MOv
end PadicSections.G.LocalCurveModels

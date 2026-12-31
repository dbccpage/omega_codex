import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.CoefficientBounds
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem norm_tsum_sub_value_lt_one {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ]
    [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε}
    (Y : TiltedEllipticCover E B) {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} (U : TiltedModelCover X Y) (j : Fin (r + 1)) {x : F}
    (hx : x ∈ M.V (X.w j).1) (c0 : κ) (hv : Val (X.w j).2 (M.red (X.w j).1 x) c0) (z : B) (hz : ‖z‖ < 1) :
    (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) ∧
      ‖(∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * z ^ n) - algebraMap κ B c0‖ < 1 := by
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  haveI : CompleteSpace B := Y.tt.1.ul.1.2.1
  obtain ⟨c1, hc1⟩ := b.ok.2.1 c0
  have hxp := fun c => ((X.xp.2.2 x).2.2.2 j).2.2 hx c
  have polarization_condition := ((hxp c1).1 (by rw [hc1]; exact hv)).2
  refine ⟨polarization_condition, ?_⟩
  obtain ⟨c, hc⟩ := exists_j_eq_coeff_of_mem (X := X) j hx 0
  have hvc := (hxp c).2 ⟨by rw [hc, sub_self, norm_zero]; exact zero_lt_one, polarization_condition⟩
  have hrc : b.r c = c0 := val_value_unique _ hvc hv
  have hrd : ∀ c' : b.O, U.rd (b.j c') = algebraMap κ B (b.r c') := U.xt.2.1
  set t : ℕ → B := fun n => U.rd (S.C.co (X.ex x) j n) * z ^ n with ht
  have ht0 : t 0 = algebraMap κ B c0 := by
    simp only [t, pow_zero, mul_one, Nat.cast_zero]; rw [← hc, hrd, hrc]
  have htn : ∀ n, ‖t n‖ ≤ ‖z‖ ^ n := by
    intro n
    obtain ⟨c', hc'⟩ := exists_j_eq_coeff_of_mem (X := X) j hx n
    simp only [t]; rw [← hc', hrd, norm_mul, norm_pow]
    calc ‖algebraMap κ B (b.r c')‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (norm_algebraMap_r_le_one Y c') (pow_nonneg (norm_nonneg _) _)
      _ = ‖z‖ ^ n := one_mul _
  have hsum : Summable t := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) htn (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz)
  show ‖(∑' n, t n) - algebraMap κ B c0‖ < 1
  rw [hsum.tsum_eq_zero_add, ht0, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_) hz
  calc ‖t (n + 1)‖ ≤ ‖z‖ ^ (n + 1) := htn _
    _ ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg _) hz.le (by omega)

theorem distinct_discs_distinct_places_holds : DistinctDiscsDistinctPlaces := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j j' z z' hz hz' hjj hI hQ
  have hw : X.w j' ≠ X.w j := fun h => hjj (X.pl.2.2.1 h)
  have hW : (hI ▸ (X.w j').2 : HPlace κ (M.Fb (X.w j).1)) ≠ (X.w j).2 := fun h =>
    hw (sigma_mk_eq_of_cast_eq (T := fun k => HPlace κ (M.Fb k)) hI _ _ h)
  haveI : IsAlgClosed κ := (U.xt.1 (X.w j).1).2.2.1
  obtain ⟨g, hg1, hg0⟩ := exists_val_one_val_zero_of_ne (M.rd (X.w j).1).1 _ _ hW
  obtain ⟨zg, hzg⟩ := (M.rd (X.w j).1).2.2.1 g
  have hxV : zg.1 ∈ M.V (X.w j).1 := zg.2
  have hred : M.red (X.w j).1 zg.1 = g := by unfold GaussModel.red; rw [dif_pos zg.2]; exact hzg
  have hxV' : zg.1 ∈ M.V (X.w j').1 := by rw [hI]; exact hxV
  have hv0 : Val (X.w j).2 (M.red (X.w j).1 zg.1) 0 := by rw [hred]; exact hg0
  have hv1 : Val (X.w j').2 (M.red (X.w j').1 zg.1) 1 :=
    (val_cast_iff (fun k => M.red k zg.1) hI (X.w j').2 1).1 (by show Val _ (M.red (X.w j).1 zg.1) 1; rw [hred]; exact hg1)
  obtain ⟨polarization_condition, hn1⟩ := norm_tsum_sub_value_lt_one Y U j hxV 0 hv0 z hz
  obtain ⟨hpol', hn2⟩ := norm_tsum_sub_value_lt_one Y U j' hxV' 1 hv1 z' hz'
  have hQ1 := (U.pt j z hz).2 zg.1 hxV polarization_condition
  have hQ2 := (U.pt j' z' hz').2 zg.1 hxV' hpol'
  have hQ2' : Val (U.Q j z) (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 zg.1))
      (∑' n : ℕ, U.rd (S.C.co (X.ex zg.1) j' n) * z' ^ n) := by
    rw [← hQ]
    exact (val_cast_iff (fun k => algebraMap (M.Fb k) (U.L k) (M.red k zg.1)) hI (U.Q j' z') _).2 hQ2
  have heq := val_value_unique _ hQ1 hQ2'
  rw [map_zero, sub_zero] at hn1
  rw [map_one, ← heq] at hn2
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  set v := ∑' n : ℕ, U.rd (S.C.co (X.ex zg.1) j n) * z ^ n with hv
  have h1 : ‖(1 : B)‖ < 1 := by
    calc ‖(1 : B)‖ = ‖v + -(v - 1)‖ := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ max ‖v‖ ‖-(v - 1)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖v‖ ‖v - 1‖ := by rw [norm_neg]
      _ < 1 := max_lt hn1 hn2
  rw [norm_one] at h1
  exact lt_irrefl _ h1
end PadicSections.G.LocalCurveModels

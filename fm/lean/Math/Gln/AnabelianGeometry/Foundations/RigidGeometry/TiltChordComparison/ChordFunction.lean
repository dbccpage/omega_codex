import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.FormalParameter
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MU
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem norm_coverConst_le {r' : ℕ} {O S₀ K₀ : Type} [NormedCommRing O] [NormedField S₀] [NormedCommRing K₀] {D : PolarGapData r' O}
    (C : PolarGapLaurentChart D S₀ K₀) (s : S₀) : ‖C.c s‖ ≤ ‖s‖ :=
  (C.nr _ _ (norm_nonneg s)).2 fun j i => by rw [C.cs]; split_ifs <;> simp

theorem one_sub_const_mul_mul_isOneUnit {r' : ℕ} {O S₀ K₀ : Type} [NormedCommRing O] [NormedField S₀] [NormedCommRing K₀] {D : PolarGapData r' O}
    (C : PolarGapLaurentChart D S₀ K₀) (s : S₀) (Y' V : K₀) (hs : ‖s‖ < 1) (hY : ‖Y'‖ ≤ 1) (hV : ‖V‖ ≤ 1) : U1 (1 - C.c s * Y' * V) := by
  show ‖1 - C.c s * Y' * V - 1‖ < 1
  rw [sub_sub_cancel_left, norm_neg]
  refine lt_of_le_of_lt ((norm_mul_le _ _).trans ?_) hs
  calc ‖C.c s * Y'‖ * ‖V‖ ≤ ‖C.c s * Y'‖ * 1 := mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ ≤ ‖C.c s‖ * ‖Y'‖ := by rw [mul_one]; exact norm_mul_le _ _
    _ ≤ ‖s‖ * 1 := mul_le_mul (norm_coverConst_le C s) hY (norm_nonneg _) (norm_nonneg _)
    _ = ‖s‖ := mul_one _

theorem norm_fl_eq (Y : TiltedEllipticCover E B) (z : ℂ_[l]) : ‖Y.fl z‖ = ‖z‖ := by
  rw [← (Y.tt.1.iv.1 (Y.fl z)).1, Y.tt.1.iv.2 z]

theorem chordFunction_tilt_correspondence (hN1 : N1) (U : TiltedModelCover X Y) {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hSh : IsModelMapWithOrders E S x' y' e)
    {x₀ y₀ x₁ y₁ : ℂ_[l]} {x₀B y₀B x₁B y₁B : B} (hO : IsAwayFromConstantTerms S x' e x₀) (hy0 : ‖y₀‖ = 1) (hx1 : ‖x₁ - x₀‖ < 1)
    (hy1 : ‖y₁ - y₀‖ < 1) (hy0B : ‖y₀B‖ = 1) (hx1B : ‖x₁B - x₀B‖ < 1) (hy1B : ‖y₁B - y₀B‖ < 1)
    (a0 : ‖x₀B - Y.fl x₀‖ ≤ ρ) (a1 : ‖y₀B - Y.fl y₀‖ ≤ ρ) (a2 : ‖x₁B - Y.fl x₁‖ ≤ ρ) (a3 : ‖y₁B - Y.fl y₁‖ ≤ ρ)
    (h2B : ‖(2 : B)‖ = 1) :
    U1 (ep S x' y' x₀ y₀ x₁ y₁) ∧
      U1 (1 - U.C.c ((x₁B - x₀B) / (y₁B + y₀B)) * (TiltSeries U.C S.C y' + U.C.c y₀B) *
        Ring.inverse (TiltSeries U.C S.C x' - U.C.c x₀B)) ∧
      HasApproxImageCoeffs S.C U.C Y.fl ρ (ep S x' y' x₀ y₀ x₁ y₁)
        (1 - U.C.c ((x₁B - x₀B) / (y₁B + y₀B)) * (TiltSeries U.C S.C y' + U.C.c y₀B) *
          Ring.inverse (TiltSeries U.C S.C x' - U.C.c x₀B)) := by
  have hBu : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hSu := S.C.toCe.um.1
  have hUu := U.C.toCe.um.1
  have hNh : IsApproximateHom Y.fl ρ := Y.tt.1.ul.2.2.2.1
  obtain ⟨hl2, -, -, -, -, -, -⟩ := E.ok
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hx' : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hy' : ‖y'‖ ≤ 1 := hSh.2.2.2.1
  have hokx : HasIntegralCoefficients S.C x' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).1, norm_coeff_le_one_of_norm_le_one S.C hx' j n⟩
  have hoky : HasIntegralCoefficients S.C y' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).2.1, norm_coeff_le_one_of_norm_le_one S.C hy' j n⟩
  have Tfx : HasApproxImageCoeffs S.C U.C Y.fl ρ x' (TiltSeries U.C S.C x') := fun j i => by
    rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j i)]; exact norm_iota_sub_fl_le U (hokx j i)
  have Tfy : HasApproxImageCoeffs S.C U.C Y.fl ρ y' (TiltSeries U.C S.C y') := fun j i => by
    rw [coeff_tiltSeries U.C S.C hoky, toIntegerSubring_of_mem (hoky j i)]; exact norm_iota_sub_fl_le U (hoky j i)
  have hxB := norm_tiltSeries_le_one U.C S.C hokx
  have hyB := norm_tiltSeries_le_one U.C S.C hoky
  have hfl1 : ∀ z : ℂ_[l], ‖z‖ ≤ 1 → ∀ z' : B, ‖z' - Y.fl z‖ ≤ ρ → ‖z'‖ ≤ 1 := fun z hz z' hz' => by
    rw [show z' = (z' - Y.fl z) + Y.fl z by ring]
    exact norm_add_le_of_norm_le_ultrametric (hz'.trans hρ1.le) (by rw [norm_fl_eq Y]; exact hz)
  have hx0B : ‖x₀B‖ ≤ 1 := hfl1 _ hO.1 _ a0
  have hy0B' : ‖y₀B‖ ≤ 1 := hy0B.le
  have hsub1 : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ ≤ 1 := fun u v hu hv => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rw [norm_neg]; exact hv))
  have hsubB : ∀ u v : U.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ ≤ 1 := fun u v hu hv => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rw [norm_neg]; exact hv))
  have haddS : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u + v‖ ≤ 1 := fun u v hu hv =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have haddB : ∀ u v : U.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u + v‖ ≤ 1 := fun u v hu hv =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have hmulS : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u * v‖ ≤ 1 := fun u v hu hv =>
    (norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) hv)
  have hmulB : ∀ u v : U.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u * v‖ ≤ 1 := fun u v hu hv =>
    (norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) hv)
  have hcS : ∀ s : ℂ_[l], ‖s‖ ≤ 1 → ‖S.C.c s‖ ≤ 1 := fun s hs => (norm_coverConst_le S.C s).trans hs
  have hcB : ∀ s : B, ‖s‖ ≤ 1 → ‖U.C.c s‖ ≤ 1 := fun s hs => (norm_coverConst_le U.C s).trans hs
  obtain ⟨v, hv, hav⟩ : ∃ v, ‖v‖ ≤ 1 ∧ (x' - S.C.c x₀) * v = 1 := by
    refine unit_criterion_of hN1 l r (IntegerSubring₃ k) S.K S.D S.C _ (hsub1 _ _ hx' (hcS x₀ hO.1)) fun j => ?_
    by_cases hej : e j = 0
    · refine ⟨0, ?_, fun i hi => ?_⟩
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_pos rfl, norm_sub_rev]
        exact hO.2 j hej
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg hi.ne, sub_zero]
        exact ((hSh.2.2.2.2.2 j).1 i).2.2.1 (by rw [hej]; simpa using hi)
    · have hpos : 0 < e j := Nat.pos_of_ne_zero hej
      refine ⟨-(2 * e j : ℤ), ?_, fun i hi => ?_⟩
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg (by omega), sub_zero]
        exact (hSh.2.2.2.2.2 j).2 hpos
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg (by omega), sub_zero]
        exact ((hSh.2.2.2.2.2 j).1 i).2.2.1 hi
  have hinv : Ring.inverse (x' - S.C.c x₀) = v := Ring.inverse_unit ⟨_, v, hav, by rw [mul_comm]; exact hav⟩
  have Tfa := hasApproxImageCoeffs_sub S.C U.C hNh le_rfl hx' (hcS x₀ hO.1) Tfx (hasApproxImageCoeffs_const S.C U.C hNh hρ0.le le_rfl a0)
  obtain ⟨vB, hvB, havB, Tfv⟩ := exists_inv_hasApproxImageCoeffs S.C U.C hN1 hNh hρ0 hρ1.le le_rfl hρ1 (hsub1 _ _ hx' (hcS x₀ hO.1)) hv
    (hsubB _ _ hxB (hcB _ hx0B)) hav Tfa
  have hinvB : Ring.inverse (TiltSeries U.C S.C x' - U.C.c x₀B) = vB :=
    Ring.inverse_unit ⟨_, vB, havB, by rw [mul_comm]; exact havB⟩
  have Tfy0 := hasApproxImageCoeffs_add S.C U.C hNh le_rfl hy' (hcS y₀ hy0.le) Tfy (hasApproxImageCoeffs_const S.C U.C hNh hρ0.le le_rfl a1)
  have hx1n : ‖x₁‖ ≤ 1 := by rw [show x₁ = (x₁ - x₀) + x₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hx1.le hO.1
  have hy1n : ‖y₁‖ ≤ 1 := by rw [show y₁ = (y₁ - y₀) + y₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hy1.le hy0.le
  have fx0 : IsNearImage Y.fl ρ x₀ x₀B := ⟨hO.1, hx0B, a0⟩
  have fy0 : IsNearImage Y.fl ρ y₀ y₀B := ⟨hy0.le, hy0B', a1⟩
  have fx1 : IsNearImage Y.fl ρ x₁ x₁B := ⟨hx1n, hfl1 _ hx1n _ a2, a2⟩
  have fy1 : IsNearImage Y.fl ρ y₁ y₁B := ⟨hy1n, hfl1 _ hy1n _ a3, a3⟩
  have hB := padicComplex_norm_add_eq_one_of_near hl2 hy0 hy1
  have hBB := norm_add_eq_one_of_norm_sub_lt_one₂ h2B hy0B hy1B
  have fα := approximateImage_div hNh hρ1 (approximateImage_sub hNh fx1 fx0) (isNearImage_add hNh fy1 fy0) hB hBB
  have hα1 : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 := by rw [norm_div, hB, div_one]; exact hx1
  have hαB1 : ‖(x₁B - x₀B) / (y₁B + y₀B)‖ < 1 := by rw [norm_div, hBB, div_one]; exact hx1B
  have Tfα := hasApproxImageCoeffs_const S.C U.C hNh hρ0.le le_rfl fα.2.2
  have hny := haddS _ _ hy' (hcS y₀ hy0.le)
  have hnyB := haddB _ _ hyB (hcB _ hy0B')
  have T6 := hasApproxImageCoeffs_mul S.C U.C hNh hρ0 hρ1.le le_rfl (hcS _ hα1.le) hny (hcB _ hαB1.le) Tfα Tfy0
  have T7 := hasApproxImageCoeffs_mul S.C U.C hNh hρ0 hρ1.le le_rfl (hmulS _ _ (hcS _ hα1.le) hny) hv (hmulB _ _ (hcB _ hαB1.le) hnyB) T6 Tfv
  have h11 : ‖(1 : S.K)‖ ≤ 1 := S.C.toCe.um.2.2.1
  have T8 := hasApproxImageCoeffs_sub S.C U.C hNh le_rfl h11 (hmulS _ _ (hmulS _ _ (hcS _ hα1.le) hny) hv)
    (hasApproxImageCoeffs_one S.C U.C hNh hρ0.le le_rfl) T7
  unfold ep
  rw [hinv, hinvB]
  exact ⟨one_sub_const_mul_mul_isOneUnit S.C _ _ _ hα1 hny hv, one_sub_const_mul_mul_isOneUnit U.C _ _ _ hαB1 hnyB hvB, T8⟩
end MU

end PadicSections.G.LocalCurveModels

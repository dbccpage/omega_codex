import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U4D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r}

theorem exists_value_near_constant_term (X : ModelInDiscsAtInfinity M τ S.C) (a : F) (x' : S.K) (j : Fin (r + 1)) (hx : ‖x' - X.ex a‖ ≤ ρ) (h1 : ‖x'‖ ≤ 1)
    (hneg : ∀ n < (0 : ℤ), ‖S.C.co x' j n‖ < 1) :
    a ∈ M.V (X.w j).1 ∧ ∃ c : b.O, ‖S.C.co x' j 0 - b.j c‖ < 1 ∧ Val (X.w j).2 (M.red (X.w j).1 a) (b.r c) := by
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) P.ul.2.2.1
  have hd : ∀ n, ‖S.C.co x' j n - S.C.co (X.ex a) j n‖ ≤ ρ := by
    intro n
    have := (S.C.nr (x' - X.ex a) ρ hρ0).1 hx j n
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  have hx1 : ∀ n, ‖S.C.co x' j n‖ ≤ 1 := fun n => (S.C.nr x' 1 zero_le_one).1 h1 j n
  have hle : ∀ n, ‖S.C.co (X.ex a) j n‖ ≤ max ‖S.C.co x' j n‖ ρ := by
    intro n
    have := IsUltrametricDist.norm_add_le_max (S.C.co x' j n) (-(S.C.co x' j n - S.C.co (X.ex a) j n))
    rw [show S.C.co x' j n + -(S.C.co x' j n - S.C.co (X.ex a) j n) = S.C.co (X.ex a) j n by ring] at this
    exact this.trans (max_le_max le_rfl (by rw [norm_neg]; exact hd n))
  have hV : a ∈ M.V (X.w j).1 := by
    rw [((X.xp.2.2 a).2.2.2 j).1]
    intro n
    exact (hle n).trans (max_le (hx1 n) hρ1.le)
  have hneg' : ∀ n < (0 : ℤ), ‖S.C.co (X.ex a) j n‖ < 1 := fun n hn => (hle n).trans_lt (max_lt (hneg n hn) hρ1)
  obtain ⟨k', hk'⟩ := (X.xp.2.2 a).2.1
  have halg : IsAlgebraic ℚ_[l] (S.C.co (X.ex a) j 0) := by
    have : FiniteDimensional ℚ_[l] k'.1 := k'.2
    have := (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (⟨_, hk' j 0⟩ : k'.1)).isAlgebraic
    exact (isAlgebraic_algebraMap_iff (algebraMap k'.1 ℂ_[l]).injective).2 this
  obtain ⟨c, hc⟩ := (b.ok.2.2.2 _).2 halg
  have hcO : c ∈ b.O := (b.ok.2.2.1 c).2 (by rw [hc]; exact (hle 0).trans (max_le (hx1 0) hρ1.le))
  refine ⟨hV, ⟨c, hcO⟩, ?_, ?_⟩
  · show ‖S.C.co x' j 0 - b.j c‖ < 1
    rw [hc]; exact (hd 0).trans_lt hρ1
  · rw [((X.xp.2.2 a).2.2.2 j).2.2 hV]
    exact ⟨by rw [hc, sub_self, norm_zero]; exact one_pos, hneg'⟩

theorem constant_term_residue_of_pole_order_zero (X : ModelInDiscsAtInfinity M τ S.C) {a : κ} {ε : ℤˣ} (E : El P b a ε) {i : Fin M.n} {uu : PtL a (M.Fb i)} {x0 x1 : F}
    {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hco : HasAffineCoordinates₂ uu (M.red i x0) (M.red i x1))
    (hz : ∀ i' ≠ i, M.red i' x0 = 0 ∧ M.red i' x1 = 0) (hx : ‖x' - X.ex x0‖ ≤ ρ) (hy : ‖y' - X.ex x1‖ ≤ ρ)
    (hSh : IsModelMapWithOrders E S x' y' e) : ∀ j, e j = 0 → ∃ c : b.O, ‖S.C.co x' j 0 - b.j c‖ < 1 ∧
      (b.r c = 0 ∨ ∃ W y'', M.red i M.t ∉ W.1 ∧ HasAffineCoordinates₂ (vp a uu W) (b.r c) y'') := by
  intro j hj
  have hjj := hSh.2.2.2.2.2 j
  have hnx : ∀ n < (0 : ℤ), ‖S.C.co x' j n‖ < 1 := fun n hn => (hjj.1 n).2.2.1 (by rw [hj]; simpa using hn)
  have hny : ∀ n < (0 : ℤ), ‖S.C.co y' j n‖ < 1 := fun n hn => (hjj.1 n).2.2.2 (by rw [hj]; simpa using hn)
  obtain ⟨-, c0, hc0, hv0⟩ := exists_value_near_constant_term X x0 x' j hx hSh.2.2.1 hnx
  obtain ⟨-, c1, -, hv1⟩ := exists_value_near_constant_term X x1 y' j hy hSh.2.2.2.1 hny
  refine ⟨c0, hc0, ?_⟩
  have ht : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  by_cases hi : (X.w j).1 = i
  · right
    generalize X.w j = w at hv0 hv1 ht hi
    obtain ⟨i0, W0⟩ := w
    simp only at hi
    subst hi
    refine ⟨W0, b.r c1, ht, ?_⟩
    have hok : IsLegendreParameter a := E.ok.2.1.1
    have heq := LtL_T0_A.eqn_of_co hco
    have hv1' : Val W0 (1 : M.Fb i0) 1 := by simpa using LtL_T0_A.val_const W0 (1 : κ)
    have hva : Val W0 (algebraMap κ (M.Fb i0) a) a := LtL_T0_A.val_const W0 a
    have hL : Val W0 (M.red i0 x1 ^ 2) (b.r c1 ^ 2) := LtL_T0_A.val_pow W0 hv1 2
    have hR : Val W0 (M.red i0 x0 * (M.red i0 x0 - 1) * (M.red i0 x0 - algebraMap κ (M.Fb i0) a))
        (b.r c0 * (b.r c0 - 1) * (b.r c0 - a)) :=
      LtL_T0_A.val_mul W0 (LtL_T0_A.val_mul W0 hv0 (LtL_T0_A.val_sub W0 hv0 hv1')) (LtL_T0_A.val_sub W0 hv0 hva)
    rw [heq] at hL
    have heq' : b.r c1 ^ 2 = b.r c0 * (b.r c0 - 1) * (b.r c0 - a) := LtL_T0_A.val_uniq W0 hL hR
    have hns := LtL_T0_A.legendre_nonsingular_of_equation (L := κ) hok heq'
    have hP : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some _ _ hns : Pt a) (b.r c0) (b.r c1) := ⟨hns, rfl⟩
    rw [LtL_T0_A.vp_eq_of_val_coords W0 hco hv0 hv1 hP]
    exact hP
  · left
    rw [(hz _ hi).1] at hv0
    exact LtL_T0_A.val_zero_c _ hv0
end U4D
end PadicSections.G.LocalCurveModels

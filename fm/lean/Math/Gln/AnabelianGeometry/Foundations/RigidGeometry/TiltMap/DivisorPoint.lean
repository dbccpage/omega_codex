import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TeichmullerParameter
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.NearPointDifferences
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0Q
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem norm_tilt_series_sub_flat_coord_le (U : TiltedModelCover X Y) {x : F} {j : Fin (r + 1)} (hx : x ∈ M.V (X.w j).1) {ρ₂ δ : ℝ} (hρ₂ : ρ ≤ ρ₂)
    (hρ₂1 : ρ₂ < 1) (hδ1 : δ < 1) (hcg : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex x) j n) - Y.fl (S.C.co (X.ex x) j n)‖ ≤ ρ₂)
    {z : ℂ_[l]} (hz : ‖z‖ < 1) {x' : ℂ_[l]} (hx' : ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ) :
    ‖(∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * Y.fl z ^ n) - Y.fl x'‖ ≤ max ρ₂ δ := by
  have hT := Y.tt.1
  have : IsUltrametricDist B := hT.ul.1.1
  have : CompleteSpace B := hT.ul.1.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  have hco : ∀ n : ℕ, ‖S.C.co (X.ex x) j n‖ ≤ 1 := fun n => (((X.xp.2.2 x).2.2.2 j).1.1 hx) n
  have e1 := norm_tsum_sub_map_tsum_le hT.ul.2.2.2.1 (norm_flat₂ Y) hρ0 hρ₂ hρ₂1 (fun n => S.C.co (X.ex x) j n)
    (fun n => U.rd (S.C.co (X.ex x) j n)) hco (norm_tiltReduction_coeff_le_one U hx) hcg hz
  have hev : ‖S.C.ev (X.ex x) j z‖ ≤ 1 := (summable_norm_tsum_le_of_coeff_le_one _ hco hz).2.2
  have e2 := approximateHom_norm_add_sub_le_max hT.ul.2.2.2.1 hev (show ‖x' - S.C.ev (X.ex x) j z‖ ≤ 1 from hx'.trans hδ1.le)
  rw [show S.C.ev (X.ex x) j z + (x' - S.C.ev (X.ex x) j z) = x' by ring] at e2
  have : (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * Y.fl z ^ n) - Y.fl x' =
      ((∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * Y.fl z ^ n) - Y.fl (S.C.ev (X.ex x) j z)) -
        (Y.fl x' - Y.fl (S.C.ev (X.ex x) j z)) := by ring
  rw [this]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (e1.trans (le_max_left _ _))
    (e2.trans (max_le (hx'.trans (le_max_right _ _)) (hρ₂.trans (le_max_left _ _)))))

theorem flat_zero₂ (Y : TiltedEllipticCover E B) : Y.fl 0 = 0 := norm_eq_zero.1 (by rw [norm_flat₂, norm_zero])

theorem divisor_point_difference_near_tilt (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    {j : Fin (r + 1)} (hj : (X.w j).1 = i)
    (hreg : ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    {ρ₂ δ : ℝ} (hρ₂ : ρ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) (hδ1 : δ < 1)
    (hcgx : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex x) j n) - Y.fl (S.C.co (X.ex x) j n)‖ ≤ ρ₂)
    (hcgy : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex y) j n) - Y.fl (S.C.co (X.ex y) j n)‖ ≤ ρ₂)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt E.la.1) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup E.la.1 δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {p : ℂ_[l] → Pt E.la.1} (hp : ∀ z, ‖z‖ < 1 → ∃ x' y', HasAffineCoordinates₂ (p z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧
      ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    p z - p 0 ∈ NearOriginSubgroup E.la.1 1 ∧
      ‖tc (TiltDiscPoint U x y j (Y.fl z) - TiltDiscPoint U x y j 0) - Y.fl (tc (p z - p 0))‖ ≤ max ρ₂ δ := by
  have hT := Y.tt.1
  have : IsUltrametricDist B := hT.ul.1.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  have hxj : x ∈ M.V (X.w j).1 := hj ▸ hx
  have hyj : y ∈ M.V (X.w j).1 := hj ▸ hy
  have h00 : ‖(0 : ℂ_[l])‖ < 1 := by rw [norm_zero]; exact zero_lt_one
  obtain ⟨x1, y1, ⟨h1, e1⟩, d1x, d1y⟩ := hp z hz
  obtain ⟨x0, y0, ⟨h0, e0⟩, d0x, d0y⟩ := hp 0 h00
  have hcox : ∀ n : ℕ, ‖S.C.co (X.ex x) j n‖ ≤ 1 := fun n => (((X.xp.2.2 x).2.2.2 j).1.1 hxj) n
  have hcoy : ∀ n : ℕ, ‖S.C.co (X.ex y) j n‖ ≤ 1 := fun n => (((X.xp.2.2 y).2.2.2 j).1.1 hyj) n
  obtain ⟨-, sx, bx⟩ := summable_norm_tsum_le_of_coeff_le_one _ hcox hz
  obtain ⟨-, sx0, bx0⟩ := summable_norm_tsum_le_of_coeff_le_one _ hcox h00
  obtain ⟨-, sy, -⟩ := summable_norm_tsum_le_of_coeff_le_one _ hcoy hz
  obtain ⟨-, sy0, -⟩ := summable_norm_tsum_le_of_coeff_le_one _ hcoy h00
  rw [norm_zero] at sx0 sy0
  have hevx : S.C.ev (X.ex x) j z = ∑' n : ℕ, S.C.co (X.ex x) j n * z ^ n := rfl
  have hevy : S.C.ev (X.ex y) j z = ∑' n : ℕ, S.C.co (X.ex y) j n * z ^ n := rfl
  have hevx0 : S.C.ev (X.ex x) j 0 = ∑' n : ℕ, S.C.co (X.ex x) j n * 0 ^ n := rfl
  have hevy0 : S.C.ev (X.ex y) j 0 = ∑' n : ℕ, S.C.co (X.ex y) j n * 0 ^ n := rfl
  set θ := max δ ‖z‖ with hθ
  have hθ1 : θ < 1 := max_lt hδ1 hz
  have hθ0 : 0 ≤ θ := le_trans (norm_nonneg _) (le_max_right _ _)
  have near : ∀ (A B' c0 : ℂ_[l]), ‖A - c0‖ ≤ ‖z‖ → ‖B' - c0‖ ≤ 0 → ∀ (a1 a0 : ℂ_[l]), ‖a1 - A‖ ≤ δ → ‖a0 - B'‖ ≤ δ →
      ‖a1 - a0‖ ≤ θ := fun A B' c0 hA hB a1 a0 h1' h0' => by
    have : a1 - a0 = (a1 - A) + (A - c0) - (a0 - B') - (B' - c0) := by ring
    rw [this]
    refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h1'.trans (le_max_left _ _)) (hA.trans (le_max_right _ _)))) (h0'.trans (le_max_left _ _)))) (hB.trans hθ0))
  have hdx := near _ _ _ sx sx0 x1 x0 d1x (by rw [← hevx0]; exact d0x)
  have hdy := near _ _ _ sy sy0 y1 y0 d1y (by rw [← hevy0]; exact d0y)
  have hx1 : ‖x1‖ ≤ 1 := by
    have : x1 = (x1 - S.C.ev (X.ex x) j z) + S.C.ev (X.ex x) j z := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (d1x.trans hδ1.le) bx)
  have hx0 : ‖x0‖ ≤ 1 := by
    have : x0 = (x0 - S.C.ev (X.ex x) j 0) + S.C.ev (X.ex x) j 0 := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (d0x.trans hδ1.le) bx0)
  refine ⟨?_, ?_⟩
  · rw [e1, e0]
    exact nearOriginSubgroup_mono₃ _ hθ1.le ((hEbC θ hθ1 _ _ x1 y1 x0 y0 ⟨h1, rfl⟩ ⟨h0, rfl⟩ hx1 hθ0).2 ⟨hdx, hdy⟩)
  · have hflz : ‖Y.fl z‖ < 1 := by rw [norm_flat₂]; exact hz
    have h0B : ‖(0 : B)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
    obtain ⟨H1, E1⟩ := tiltDiscPoint_eq_some U hx hy hco hj hreg hflz
    obtain ⟨H0, E0⟩ := tiltDiscPoint_eq_some U hx hy hco hj hreg h0B
    have cX := norm_tilt_series_sub_flat_coord_le U hxj hρ₂ hρ₂1 hδ1 hcgx hz d1x
    have cY := norm_tilt_series_sub_flat_coord_le U hyj hρ₂ hρ₂1 hδ1 hcgy hz d1y
    have cX0 := norm_tilt_series_sub_flat_coord_le U hxj hρ₂ hρ₂1 hδ1 hcgx h00 d0x
    have cY0 := norm_tilt_series_sub_flat_coord_le U hyj hρ₂ hρ₂1 hδ1 hcgy h00 d0y
    rw [flat_zero₂] at cX0 cY0
    obtain ⟨hln1, hln2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
    rw [E1, E0, e1, e0]
    have hη : ρ ≤ max ρ₂ δ := hρ₂.trans (le_max_left _ _)
    exact norm_parameter_sub_map_parameter_le hT.ul.2.2.2.1 (norm_flat₂ Y) hρ0.le hη (max_lt hρ₂1 hδ1) hθ1 h2n hln1 hln2
      ((norm_sub_flat_teichmuller_parameter_le Y).trans hη) h1 h0 hx1 hx0 hdx hdy H1 H0 cX cY cX0 cY0
end U0Q
end PadicSections.G.LocalCurveModels

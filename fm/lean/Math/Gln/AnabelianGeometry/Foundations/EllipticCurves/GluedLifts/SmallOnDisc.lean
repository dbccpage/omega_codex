import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.UnitLift
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ChordReduction

section L
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem co_eq {x y : K} (h : ∀ j n, L.co x j n = L.co y j n) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr _ 0 le_rfl).2 fun j n => by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, h j n, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem co_mul {x y a c : K} {j : Fin (r + 1)} (hx : L.co x j = L.co a j) (hy : L.co y j = L.co c j) (n : ℤ) :
    L.co (x * y) j n = L.co (a * c) j n := by
  have h1 := L.mu x y j n
  have h2 := L.mu a c j n
  rw [hx, hy] at h1
  exact h1.unique h2

theorem co_of {f : LaurentCoefficientFamily r S} (hf : ∃ x, L.co x = f) : L.co (L.of f) = f := by
  unfold Lr.of
  exact Classical.epsilon_spec (p := fun x => L.co x = f) hf

end L

section Sm
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] [IsUltrametricDist S] (L : Lr r S K)

def IsSmallOnDisc₂ (j : Fin (r + 1)) (z : K) (δ : ℝ) : Prop := ∀ n, ‖L.co z j n‖ ≤ δ

variable {L}

theorem smallOnDisc_add {j : Fin (r + 1)} {z z' : K} {δ : ℝ} (h : IsSmallOnDisc₂ L j z δ) (h' : IsSmallOnDisc₂ L j z' δ) : IsSmallOnDisc₂ L j (z + z') δ := fun n => by
  rw [map_add, Pi.add_apply, Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n) (h' n))

theorem smallOnDisc_neg {j : Fin (r + 1)} {z : K} {δ : ℝ} (h : IsSmallOnDisc₂ L j z δ) : IsSmallOnDisc₂ L j (-z) δ := fun n => by
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, norm_neg]; exact h n

theorem smallOnDisc_sub {j : Fin (r + 1)} {z z' : K} {δ : ℝ} (h : IsSmallOnDisc₂ L j z δ) (h' : IsSmallOnDisc₂ L j z' δ) : IsSmallOnDisc₂ L j (z - z') δ := by
  rw [sub_eq_add_neg]; exact smallOnDisc_add h (smallOnDisc_neg h')

theorem smallOnDisc_mono {j : Fin (r + 1)} {z : K} {δ δ' : ℝ} (h : IsSmallOnDisc₂ L j z δ) (hd : δ ≤ δ') : IsSmallOnDisc₂ L j z δ' := fun n => (h n).trans hd

theorem smallOnDisc_mul {j : Fin (r + 1)} {z z' : K} {δ δ' : ℝ} (h : IsSmallOnDisc₂ L j z δ) (h' : IsSmallOnDisc₂ L j z' δ') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    IsSmallOnDisc₂ L j (z * z') (δ * δ') := fun n => by
  have hs := L.mu z z' j n
  rw [← hs.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hδ hδ') fun i => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (h i) (h' _) (norm_nonneg _) hδ)

theorem sm_of_norm_le {j : Fin (r + 1)} {z : K} {δ : ℝ} (h : ‖z‖ ≤ δ) : IsSmallOnDisc₂ L j z δ := fun n =>
  ((L.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j n).trans h

theorem norm_le_of_smallOnDisc {z : K} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ j, IsSmallOnDisc₂ L j z δ) : ‖z‖ ≤ δ :=
  (L.nr z δ hδ).2 fun j n => h j n

theorem smallOnDisc_const {j : Fin (r + 1)} {s : S} {δ : ℝ} (hδ : 0 ≤ δ) (hs : ‖s‖ ≤ δ) : IsSmallOnDisc₂ L j (L.c s) δ := fun n => by
  rw [L.cs]; split_ifs
  · exact hs
  · rw [norm_zero]; exact hδ

theorem smallOnDisc_of_coeff_eq {j : Fin (r + 1)} {z z' : K} {δ : ℝ} (h : IsSmallOnDisc₂ L j z δ) (he : L.co z j = L.co z' j) : IsSmallOnDisc₂ L j z' δ := fun n => by
  rw [← he]; exact h n

end Sm

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n)

theorem red_R {g : F} (h : g ∈ M.V i) : M.red i g = M.R i ⟨g, h⟩ := by simp [GaussModel.red, h]

theorem red_add {g g' : F} (h : g ∈ M.V i) (h' : g' ∈ M.V i) : M.red i (g + g') = M.red i g + M.red i g' := by
  rw [red_R M i h, red_R M i h', red_R M i (add_mem h h'), ← map_add]; rfl

theorem red_sub {g g' : F} (h : g ∈ M.V i) (h' : g' ∈ M.V i) : M.red i (g - g') = M.red i g - M.red i g' := by
  rw [red_R M i h, red_R M i h', red_R M i (sub_mem h h'), ← map_sub]; rfl

theorem red_mul {g g' : F} (h : g ∈ M.V i) (h' : g' ∈ M.V i) : M.red i (g * g') = M.red i g * M.red i g' := by
  rw [red_R M i h, red_R M i h', red_R M i (mul_mem h h'), ← map_mul]; rfl

theorem red_one : M.red i 1 = 1 := by rw [red_R M i (one_mem _), ← map_one (M.R i)]; rfl

theorem alg_V (c : b.O) : algebraMap Ω F c ∈ M.V i := (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c).2 c.2

theorem red_alg (c : b.O) : M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [red_R M i (alg_V M i c)]; exact (M.rd i).2.2.2 c _

theorem max_of_red {g : F} (h : g ∈ M.V i) (h0 : M.red i g = 0) : (⟨g, h⟩ : M.V i) ∈ IsLocalRing.maximalIdeal (M.V i) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map (M.R i)
  rw [← red_R M i h, h0] at this
  exact not_isUnit_zero this

end R

section C
open WeierstrassCurve.Affine

theorem chord {L : Type} [Field L] {a x1 y1 x2 y2 x3 y3 : L} (h1 : (LegendreAffineCurve a).Nonsingular x1 y1) (h2 : (LegendreAffineCurve a).Nonsingular x2 y2)
    (hx : x1 ≠ x2) (h3 : HasAffineCoordinates₂ ((.some x1 y1 h1 : Pt a) + .some x2 y2 h2) x3 y3) :
    x3 = ((y1 - y2) / (x1 - x2)) ^ 2 + 1 + a - x1 - x2 ∧ (y1 - y2) / (x1 - x2) * (x3 - x2) + y2 + y3 = 0 := by
  obtain ⟨h, he⟩ := h3
  rw [Point.add_of_X_ne hx] at he
  simp only [Point.some.injEq] at he
  obtain ⟨ex, ey⟩ := he
  rw [slope_of_X_ne hx] at ex ey
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  constructor
  · rw [← ex]; simp only [addX, LegendreAffineCurve]; ring
  · rw [← ey, ← ex]; simp only [addY, negY, negAddY, addX, LegendreAffineCurve]; field_simp; ring

end C

section D
variable {r : ℕ} {K : Type} [NormedCommRing K] {S : Type} [NormedCommRing S] [IsUltrametricDist S] {L : Lr r S K}
  {j : Fin (r + 1)} {ρ : ℝ}

theorem s11 {z z' : K} (h : IsSmallOnDisc₂ L j z 1) (h' : IsSmallOnDisc₂ L j z' 1) : IsSmallOnDisc₂ L j (z * z') 1 :=
  smallOnDisc_mono (smallOnDisc_mul h h' zero_le_one zero_le_one) (by rw [one_mul])
theorem s1r {z z' : K} (hρ : 0 ≤ ρ) (h : IsSmallOnDisc₂ L j z 1) (h' : IsSmallOnDisc₂ L j z' ρ) : IsSmallOnDisc₂ L j (z * z') ρ :=
  smallOnDisc_mono (smallOnDisc_mul h h' zero_le_one hρ) (by rw [one_mul])
theorem sr1 {z z' : K} (hρ : 0 ≤ ρ) (h : IsSmallOnDisc₂ L j z ρ) (h' : IsSmallOnDisc₂ L j z' 1) : IsSmallOnDisc₂ L j (z * z') ρ :=
  smallOnDisc_mono (smallOnDisc_mul h h' hρ zero_le_one) (by rw [mul_one])

theorem disc_core (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {X1 Y1 G CX CY LA EX EY q1 q2 q0 q0' w : K}
    (hY1 : IsSmallOnDisc₂ L j Y1 1) (hG : IsSmallOnDisc₂ L j G 1) (hCX : IsSmallOnDisc₂ L j CX 1) (hCY : IsSmallOnDisc₂ L j CY 1)
    (hEX : IsSmallOnDisc₂ L j EX 1) (hw1 : IsSmallOnDisc₂ L j w 1)
    (hd1 : IsSmallOnDisc₂ L j (q1 - X1) ρ) (hd2 : IsSmallOnDisc₂ L j (q2 - Y1) ρ) (hd0 : IsSmallOnDisc₂ L j (q0 - EX) ρ) (hd0' : IsSmallOnDisc₂ L j (q0' - EY) ρ)
    (hAG : (X1 - CX) * G = 1) (hw : (q1 - CX) * w = 1)
    (hE1 : IsSmallOnDisc₂ L j (((Y1 - CY) * G) ^ 2 + 1 + LA - X1 - CX - EX) ρ)
    (hE2 : IsSmallOnDisc₂ L j ((Y1 - CY) * G * (EX - CX) + CY + EY) ρ) :
    IsSmallOnDisc₂ L j (((q2 - CY) * w) ^ 2 + 1 + LA - q1 - CX - q0) ρ ∧ IsSmallOnDisc₂ L j ((q2 - CY) * w * (q0 - CX) + CY + q0') ρ := by
  have hwG : w - G = -(w * G * (q1 - X1)) := by linear_combination (-w) * hAG + G * hw
  have smwG : IsSmallOnDisc₂ L j (w - G) ρ := by rw [hwG]; exact smallOnDisc_neg (s1r hρ0 (s11 hw1 hG) hd1)
  have hq2 : IsSmallOnDisc₂ L j q2 1 := by
    have e : q2 = Y1 + (q2 - Y1) := by ring
    rw [e]; exact smallOnDisc_add hY1 (smallOnDisc_mono hd2 hρ1)
  have hq0 : IsSmallOnDisc₂ L j q0 1 := by
    have e : q0 = EX + (q0 - EX) := by ring
    rw [e]; exact smallOnDisc_add hEX (smallOnDisc_mono hd0 hρ1)
  have hmM : (q2 - CY) * w - (Y1 - CY) * G = (Y1 - CY) * (w - G) + (q2 - Y1) * w := by ring
  have smM : IsSmallOnDisc₂ L j ((q2 - CY) * w - (Y1 - CY) * G) ρ := by
    rw [hmM]; exact smallOnDisc_add (s1r hρ0 (smallOnDisc_sub hY1 hCY) smwG) (sr1 hρ0 hd2 hw1)
  have hm1 : IsSmallOnDisc₂ L j ((q2 - CY) * w) 1 := s11 (smallOnDisc_sub hq2 hCY) hw1
  have hM1 : IsSmallOnDisc₂ L j ((Y1 - CY) * G) 1 := s11 (smallOnDisc_sub hY1 hCY) hG
  constructor
  · have e : ((q2 - CY) * w) ^ 2 + 1 + LA - q1 - CX - q0 =
        ((q2 - CY) * w - (Y1 - CY) * G) * ((q2 - CY) * w + (Y1 - CY) * G) - (q1 - X1) - (q0 - EX) +
          (((Y1 - CY) * G) ^ 2 + 1 + LA - X1 - CX - EX) := by ring
    rw [e]; exact smallOnDisc_add (smallOnDisc_sub (smallOnDisc_sub (sr1 hρ0 smM (smallOnDisc_add hm1 hM1)) hd1) hd0) hE1
  · have e : (q2 - CY) * w * (q0 - CX) + CY + q0' =
        ((q2 - CY) * w - (Y1 - CY) * G) * (q0 - CX) + (Y1 - CY) * G * (q0 - EX) + (q0' - EY) +
          ((Y1 - CY) * G * (EX - CX) + CY + EY) := by ring
    rw [e]; exact smallOnDisc_add (smallOnDisc_add (smallOnDisc_add (sr1 hρ0 smM (smallOnDisc_sub hq0 hCX)) (s1r hρ0 hM1 hd0)) hd0') hE2

end D

section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {S : Sv P r} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem expansion_coeff_mem_of_galois_fixed (hAx : AxLemma₄) (X : ModelInDiscsAtInfinity M τ S.C) {g : F} (h : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ g = g) (j : Fin (r + 1)) (n : ℤ) :
    S.C.co (X.ex g) j n ∈ k.1 :=
  mem_field_of_galois_fixed hAx k _ fun σ hσk => by
    have h1 := (X.xp.2.2 g).2.2.1 σ hσk j n
    rw [h σ hσk] at h1
    exact h1.symm

theorem small (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)) {g : F} (hgV : g ∈ M.V (X.w j).1)
    (h0 : M.red (X.w j).1 g = 0) (hk : ∀ n, S.C.co (X.ex g) j n ∈ k.1) : IsSmallOnDisc₂ S.C.toLr j (X.ex g) ρ := fun n => by
  have hxa := X.xp.2.2
  have hxc := X.xp.1
  refine norm_le_rho_of_norm_lt_one P _ (hk n) ?_
  by_cases hg0 : g = 0
  · rw [hg0, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]; exact one_pos
  set i₀ := (X.w j).1 with hi₀
  have hG : LiesOverGaussPoint₂ b M.t (M.V i₀) := (M.ff.2.2.2 (M.V i₀)).2 ⟨i₀, rfl⟩
  have hgm := max_of_red M i₀ hgV h0
  have hvg : (M.V i₀).valuation g < 1 := (ValuationSubring.valuation_lt_one_iff _ _).1 hgm
  obtain ⟨c, hc⟩ := LtL_holds M i₀ g hg0
  have hcV' : (M.V i₀).valuation (algebraMap Ω F c) > 1 := by
    rw [map_mul] at hc
    by_contra hle
    push Not at hle
    have : (M.V i₀).valuation (algebraMap Ω F c) * (M.V i₀).valuation g < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hvg
    rw [hc] at this
    exact lt_irrefl _ this
  have hcO : c ∉ b.O := fun h => by
    have := (ValuationSubring.valuation_le_one_iff _ _).2 ((hG.1 c).2 h)
    exact absurd hcV' (not_lt.2 this)
  have hjc : 1 < ‖b.j c‖ := by
    by_contra h
    push Not at h
    exact hcO ((b.ok.2.2.1 c).2 h)
  have hcgV : algebraMap Ω F c * g ∈ M.V i₀ := (ValuationSubring.valuation_le_one_iff _ _).1 hc.le
  have hb := (((hxa _).2.2.2 j).1.1 hcgV) n
  rw [map_mul, hxc, coeff_const_mul_expansion, norm_mul] at hb
  have hpos : 0 < ‖b.j c‖ := lt_trans one_pos hjc
  by_contra hge
  push Not at hge
  have : 1 * 1 < ‖b.j c‖ * ‖S.C.co (X.ex g) j n‖ := by
    calc (1 : ℝ) * 1 < ‖b.j c‖ * 1 := by nlinarith
      _ ≤ ‖b.j c‖ * ‖S.C.co (X.ex g) j n‖ := mul_le_mul_of_nonneg_left hge hpos.le
  linarith

end S
end ChordReduction
end PadicSections.G.LocalCurveModels

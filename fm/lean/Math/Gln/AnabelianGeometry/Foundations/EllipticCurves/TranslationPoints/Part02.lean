import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem const_mem_affine_subring (s : S) : C.c s ∈ C.A := by
  refine (C.ft (C.c s)).1.mpr fun j n => ?_
  have hp : ∀ p : PolarIndex r, po (C.co (C.c s)) p = 0 := by
    intro p; simp only [po, C.cs]; rw [if_neg (by omega)]
  have hf : (fun p : PolarIndex r => po (C.co (C.c s)) p * C.ι (D.a p j n)) = fun _ => 0 := by
    funext p; rw [hp, zero_mul]
  rw [hf]
  convert (hasSum_zero : HasSum (fun _ : PolarIndex r => (0 : S)) 0) using 1
  simp only [C.cs]
  split_ifs <;> simp_all

theorem coverClass_mul {u v : K} (hu : IsUnit u) (hv : IsUnit v) :
    C.toCe.cl (u * v) = C.toCe.cl u + C.toCe.cl v := by
  unfold Ce.cl
  rw [dif_pos (hu.mul hv), dif_pos hu, dif_pos hv]
  have h : (hu.mul hv).unit = hu.unit * hv.unit := Units.ext rfl
  rw [h, ofMul_mul, QuotientAddGroup.mk_add]

theorem exists_inv_norm_le_one_of_near_one (E : Ce K) {u : K} (h : ‖u - 1‖ < 1) : ∃ v, u * v = 1 ∧ ‖v‖ ≤ 1 := by
  obtain ⟨v, hv, hvn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_of_ce E) (u - 1) h
  exact ⟨v, by rw [← hv]; ring, hvn⟩

theorem class_eq_zero_of_mem_affine_subring {w : K} (hw : w ∈ C.A) (h1 : ‖w - 1‖ < 1) : C.toCe.cl w = 0 := by
  obtain ⟨v, hv, -⟩ := exists_inv_norm_le_one_of_near_one C.toCe h1
  have hu : IsUnit w := ⟨⟨w, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩
  unfold Ce.cl
  rw [dif_pos hu, QuotientAddGroup.eq_zero_iff]
  refine AddSubgroup.subset_closure ⟨?_, Or.inl ?_⟩
  · show ‖(hu.unit : K) - 1‖ < 1
    rw [IsUnit.unit_spec]; exact h1
  · show (hu.unit : K) ∈ C.A
    rw [IsUnit.unit_spec]; exact hw

theorem norm_mul_sub_one_lt_one₄ (E : Ce K) {a b : K} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have : IsUltrametricDist K := E.um.1
  have e1 : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by ring
  rw [e1]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg (a - 1), norm_nonneg (b - 1)])
  · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

theorem norm_inv_sub_one_lt_one₂ {a v : K} (ha : ‖a - 1‖ < 1) (hv : a * v = 1) (hvn : ‖v‖ ≤ 1) : ‖v - 1‖ < 1 := by
  have e1 : v - 1 = -(v * (a - 1)) := by linear_combination hv
  rw [e1, norm_neg]
  exact lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg v, norm_nonneg (a - 1)])

def PointFraction (x y : K) (xp yp : S) : K := (y + C.c yp) * Ring.inverse (x - C.c xp)

def PointFractionModule (x y : K) (xp yp : S) : Submodule C.A K := Submodule.span C.A {1, PointFraction C x y xp yp}


theorem isUnit_of_norm_sub_one_lt_one (E : Ce K) {u : K} (h : ‖u - 1‖ < 1) : IsUnit u := by
  obtain ⟨v, hv, -⟩ := exists_inv_norm_le_one_of_near_one E h
  exact ⟨⟨u, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩

theorem LtL_U2C_C_key {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {x₀ y₀ x₁ y₁ : S} (hb0 : IsChordBasePoint C x e x₀ y₀) (hb1 : IsChordBasePoint C x e x₁ y₁)
    (c0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la)) (c1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (hz : y₁ + y₀ ≠ 0) :
    ChordUnit C x y x₀ y₀ x₁ y₁ * PointFraction C x y x₁ y₁ =
      PointFraction C x y x₀ y₀ - C.c ((x₁ - x₀) / (y₁ + y₀)) * (x + C.c (x₀ + x₁ - 1 - la)) := by
  obtain ⟨i0, h0, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hb0
  obtain ⟨i1, h1, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hb1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hc, -, -, -⟩ := H
  unfold ChordUnit PointFraction
  rw [ringInverse_eq_of_mul_eq_one₃ h0, ringInverse_eq_of_mul_eq_one₃ h1]
  set ε := (x₁ - x₀) / (y₁ + y₀) with hε
  have s1 : ε * (y₀ + y₁) = x₁ - x₀ := by rw [hε, div_mul_eq_mul_div, div_eq_iff hz]; ring
  have s2 : ε * (la - x₀ * x₁ + (x₀ + x₁ - 1 - la) * (x₀ + x₁)) = y₁ - y₀ := by
    rw [hε, div_mul_eq_mul_div, div_eq_iff hz]; linear_combination c0 - c1
  have s3 : ε * (y₀ * y₁ - (x₀ + x₁ - 1 - la) * x₀ * x₁) = x₁ * y₀ - x₀ * y₁ := by
    rw [hε, div_mul_eq_mul_div, div_eq_iff hz]; linear_combination (-x₁) * c0 + x₀ * c1
  have R1 := congrArg C.c s1
  have R2 := congrArg C.c s2
  have R3 := congrArg C.c s3
  simp only [map_mul, map_add, map_sub, map_one] at R1 R2 R3 ⊢
  have hP : (x - C.c x₀) * (y + C.c y₁) - C.c ε * (y + C.c y₀) * (y + C.c y₁) =
      (y + C.c y₀) * (x - C.c x₁) - C.c ε * (x + (C.c x₀ + C.c x₁ - 1 - C.c la)) * (x - C.c x₀) * (x - C.c x₁) := by
    linear_combination (-y) * R1 - x * R2 - R3 - C.c ε * hc
  linear_combination (i0 * i1) * hP - (i1 * (y + C.c y₁) + C.c ε * (x + (C.c x₀ + C.c x₁ - 1 - C.c la)) *
    (x - C.c x₁) * i1) * h0 + (i0 * (y + C.c y₀) - C.c ε * (x + (C.c x₀ + C.c x₁ - 1 - C.c la))) * h1


theorem span_pair_mul_eq_span_one_pair (A : Subring K) {u g0 g1 E T v : K} (hE : E ∈ A) (hT : T ∈ A) (hv : v ∈ A)
    (hu : u = 1 - E * g0) (hk : u * g1 = g0 - E * T) (hw : (1 - E * E * T) * v = 1) :
    Submodule.span A {u, u * g1} = Submodule.span A {1, g0} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z (hz | hz) <;> rw [hz]
    · refine Submodule.mem_span_pair.mpr ⟨1, ⟨-E, A.neg_mem hE⟩, ?_⟩
      show (1 : K) * 1 + -E * g0 = u
      rw [hu]; ring
    · refine Submodule.mem_span_pair.mpr ⟨⟨-(E * T), A.neg_mem (A.mul_mem hE hT)⟩, 1, ?_⟩
      show -(E * T) * 1 + (1 : K) * g0 = u * g1
      rw [hk]; ring
  · rw [Submodule.span_le]
    rintro z (hz | hz) <;> rw [hz]
    · refine Submodule.mem_span_pair.mpr ⟨⟨v, hv⟩, ⟨v * E, A.mul_mem hv hE⟩, ?_⟩
      show v * u + v * E * (u * g1) = 1
      linear_combination v * hu + v * E * hk + hw
    · refine Submodule.mem_span_pair.mpr ⟨⟨E * T * v, A.mul_mem (A.mul_mem hE hT) hv⟩,
        ⟨1 + E * T * v * E, A.add_mem A.one_mem (A.mul_mem (A.mul_mem (A.mul_mem hE hT) hv) hE)⟩, ?_⟩
      show E * T * v * u + (1 + E * T * v * E) * (u * g1) = g0
      linear_combination (E * T * v) * hu + (1 + E * T * v * E) * hk + (E * T) * hw

theorem mul_two_mem_of_mem_span_pair (A : Subring K) {x y X Y i t q : K} (hx : x ∈ A) (hy : y ∈ A) (hX : X ∈ A) (hY : Y ∈ A)
    (hq : q ∈ A) (hi : (x - X) * i = 1) (hcv : y ^ 2 - Y ^ 2 = (x - X) * q)
    (h1 : t ∈ Submodule.span A {1, (y + Y) * i}) (h2 : t * ((y + Y) * i) ∈ Submodule.span A {1, (y + Y) * i}) :
    t * (Y + Y) ∈ A := by
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨γ, δ, hγδ⟩ := Submodule.mem_span_pair.mp h2
  change (α : K) * 1 + (β : K) * ((y + Y) * i) = t at hαβ
  change (γ : K) * 1 + (δ : K) * ((y + Y) * i) = t * ((y + Y) * i) at hγδ
  have e1 : t * (Y + Y) = (γ : K) * (x - X) + (δ : K) * (y + Y) - (α : K) * (y - Y) - (β : K) * q := by
    linear_combination ((δ : K) - t) * (y + Y) * hi - (x - X) * hγδ - (β : K) * q * hi - (β : K) * i * hcv +
      (y - Y) * hαβ
  rw [e1]
  exact A.sub_mem (A.sub_mem (A.add_mem (A.mul_mem γ.2 (A.sub_mem hx hX)) (A.mul_mem δ.2 (A.add_mem hy hY)))
    (A.mul_mem α.2 (A.sub_mem hy hY))) (A.mul_mem β.2 hq)


theorem span_chordUnit_eq_pointFractionModule {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {x₀ y₀ x₁ y₁ : S} (hb0 : IsChordBasePoint C x e x₀ y₀) (c0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la))
    (c1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (hxs : ‖x₁ - x₀‖ < 1) (hys : ‖y₁ - y₀‖ < 1) :
    Submodule.span C.A {ChordUnit C x y x₀ y₀ x₁ y₁, ChordUnit C x y x₀ y₀ x₁ y₁ * PointFraction C x y x₁ y₁} = PointFractionModule C x y x₀ y₀ := by
  have hb1 := isChordBasePoint_of_near C hb0 hxs hys
  have : IsUltrametricDist S := C.toLr.ul.1
  have : IsUltrametricDist K := C.toCe.um.1
  obtain ⟨-, -, -, htwo, hla, -, hxA, -, hx1, -, -, -, -, -⟩ := id H
  have h2y : ‖2 * y₀‖ = 1 := by rw [norm_mul, htwo, hb0.2.2, one_mul]
  have hs : ‖y₁ + y₀‖ = 1 := by
    have e1 : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2y]; exact hys.ne'), h2y]
    exact max_eq_left hys.le
  have hz : y₁ + y₀ ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact zero_ne_one hs
  have key := LtL_U2C_C_key C H hb0 hb1 c0 c1 hz
  obtain ⟨hε, -⟩ := norm_chordUnit_sub_one_le C H hb0 hxs hys
  have hT1 : ‖x + C.c (x₀ + x₁ - 1 - la)‖ ≤ 1 :=
    ultrametric_norm_add_le_of_le₁₁ hx1 ((norm_laurent_const_le C.toLr _).trans
      (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_add_le_of_le₁₁ hb0.1 hb1.1) norm_one.le) hla.le))
  have hEn : ‖C.c ((x₁ - x₀) / (y₁ + y₀))‖ < 1 := lt_of_le_of_lt (norm_laurent_const_le C.toLr _) hε
  have hTA : x + C.c (x₀ + x₁ - 1 - la) ∈ C.A := C.A.add_mem hxA (const_mem_affine_subring C _)
  have hwA : 1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * C.c ((x₁ - x₀) / (y₁ + y₀)) * (x + C.c (x₀ + x₁ - 1 - la)) ∈ C.A :=
    C.A.sub_mem C.A.one_mem (C.A.mul_mem (C.A.mul_mem (const_mem_affine_subring C _) (const_mem_affine_subring C _)) hTA)
  have hw1 : ‖1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * C.c ((x₁ - x₀) / (y₁ + y₀)) * (x + C.c (x₀ + x₁ - 1 - la)) - 1‖ < 1 := by
    rw [sub_sub_cancel_left, norm_neg]
    refine lt_of_le_of_lt (norm_mul_le _ _) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hT1 (norm_nonneg _)) ?_
    rw [mul_one]
    exact lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg (C.c ((x₁ - x₀) / (y₁ + y₀)))])
  obtain ⟨v, hvA, hv⟩ := exists_inv_mem_A_of_norm_sub_one_lt C.toCe hwA hw1
  exact span_pair_mul_eq_span_one_pair C.A (const_mem_affine_subring C _) hTA hvA (by unfold ChordUnit PointFraction; ring) key hv

theorem mem_subring_of_mem_pointFractionModule {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {xp yp : S} (hb : IsChordBasePoint C x e xp yp) (cp : yp ^ 2 = xp * (xp - 1) * (xp - la)) {t : K}
    (h1 : t ∈ PointFractionModule C x y xp yp) (h2 : t * PointFraction C x y xp yp ∈ PointFractionModule C x y xp yp) : t ∈ C.A := by
  obtain ⟨i, hi, -⟩ := exists_inv_sub_const_of_isChordBasePoint C H hb
  obtain ⟨-, -, -, htwo, -, -, hxA, hyA, -, -, hc, -, -, -⟩ := id H
  unfold PointFractionModule PointFraction at h1 h2
  rw [ringInverse_eq_of_mul_eq_one₃ hi] at h1 h2
  have hcY := congrArg C.c cp
  simp only [map_mul, map_sub, map_pow, map_one] at hcY
  have hX := const_mem_affine_subring C xp
  have hL := const_mem_affine_subring C la
  have hq : x ^ 2 + x * C.c xp + C.c xp ^ 2 - (1 + C.c la) * (x + C.c xp) + C.c la ∈ C.A :=
    C.A.add_mem (C.A.sub_mem (C.A.add_mem (C.A.add_mem (C.A.pow_mem hxA 2) (C.A.mul_mem hxA hX)) (C.A.pow_mem hX 2))
      (C.A.mul_mem (C.A.add_mem C.A.one_mem hL) (C.A.add_mem hxA hX))) hL
  have h3 := mul_two_mem_of_mem_span_pair C.A hxA hyA hX (const_mem_affine_subring C yp) hq hi (by linear_combination hc - hcY) h1 h2
  have hne : yp + yp ≠ 0 := by
    have e1 : yp + yp = 2 * yp := by ring
    rw [e1]; intro h
    have := congrArg norm h
    rw [norm_mul, htwo, hb.2.2, norm_zero] at this; norm_num at this
  have e2 : t = t * (C.c yp + C.c yp) * C.c ((yp + yp)⁻¹) := by
    rw [← map_add, mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one]
  rw [e2]; exact C.A.mul_mem h3 (const_mem_affine_subring C _)

end D

theorem chordClassChainRule_holds : ChordClassChainRule := by
  intro r O S K _ _ _ D C la x y e ρ₀ H p₀ p₁ p₂ x₀ y₀ x₁ y₁ x₂ y₂ h0 h1 h2 hb0 hx01 hy01 hx12 hy12
  have : IsUltrametricDist S := C.toLr.ul.1
  have hb1 := isChordBasePoint_of_near C hb0 hx01 hy01
  have hb2 := isChordBasePoint_of_near C hb1 hx12 hy12
  have hx02 : ‖x₂ - x₀‖ < 1 := by
    have e1 : x₂ - x₀ = (x₂ - x₁) + (x₁ - x₀) := by ring
    rw [e1]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx12 hx01)
  have hy02 : ‖y₂ - y₀‖ < 1 := by
    have e1 : y₂ - y₀ = (y₂ - y₁) + (y₁ - y₀) := by ring
    rw [e1]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy12 hy01)
  have c0 := legendre_equation_of_coords h0
  have c1 := legendre_equation_of_coords h1
  have c2 := legendre_equation_of_coords h2
  have S01 := span_chordUnit_eq_pointFractionModule C H hb0 c0 c1 hx01 hy01
  have S12 := span_chordUnit_eq_pointFractionModule C H hb1 c1 c2 hx12 hy12
  have S02 := span_chordUnit_eq_pointFractionModule C H hb0 c0 c2 hx02 hy02
  have U01 : ‖ChordUnit C x y x₀ y₀ x₁ y₁ - 1‖ < 1 :=
    lt_of_le_of_lt (norm_chordUnit_sub_one_le C H hb0 hx01 hy01).2 (norm_chordUnit_sub_one_le C H hb0 hx01 hy01).1
  have U12 : ‖ChordUnit C x y x₁ y₁ x₂ y₂ - 1‖ < 1 :=
    lt_of_le_of_lt (norm_chordUnit_sub_one_le C H hb1 hx12 hy12).2 (norm_chordUnit_sub_one_le C H hb1 hx12 hy12).1
  have U02 : ‖ChordUnit C x y x₀ y₀ x₂ y₂ - 1‖ < 1 :=
    lt_of_le_of_lt (norm_chordUnit_sub_one_le C H hb0 hx02 hy02).2 (norm_chordUnit_sub_one_le C H hb0 hx02 hy02).1
  have hUU := norm_mul_sub_one_lt_one₄ C.toCe U01 U12
  obtain ⟨z, hz, hzn⟩ := exists_inv_norm_le_one_of_near_one C.toCe hUU
  have hzU := norm_inv_sub_one_lt_one₂ hUU hz hzn
  have htr : ∀ m ∈ PointFractionModule C x y x₀ y₀, z * m ∈ PointFractionModule C x y x₂ y₂ := by
    intro m hm
    rw [← S01] at hm
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
    have hI1 : (a : K) * 1 + (b : K) * PointFraction C x y x₁ y₁ ∈ PointFractionModule C x y x₁ y₁ := Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
    rw [← S12] at hI1
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hI1
    change (a : K) * ChordUnit C x y x₀ y₀ x₁ y₁ + (b : K) * (ChordUnit C x y x₀ y₀ x₁ y₁ * PointFraction C x y x₁ y₁) = m at hab
    change (c : K) * ChordUnit C x y x₁ y₁ x₂ y₂ + (d : K) * (ChordUnit C x y x₁ y₁ x₂ y₂ * PointFraction C x y x₂ y₂) =
      (a : K) * 1 + (b : K) * PointFraction C x y x₁ y₁ at hcd
    have e1 : z * m = (c : K) * 1 + (d : K) * PointFraction C x y x₂ y₂ := by
      linear_combination (-z) * hab - z * ChordUnit C x y x₀ y₀ x₁ y₁ * hcd + ((c : K) + (d : K) * PointFraction C x y x₂ y₂) * hz
    rw [e1]; exact Submodule.mem_span_pair.mpr ⟨c, d, rfl⟩
  have hwI : z * ChordUnit C x y x₀ y₀ x₂ y₂ ∈ PointFractionModule C x y x₂ y₂ :=
    htr _ (by rw [← S02]; exact Submodule.subset_span (Set.mem_insert _ _))
  have hwg : z * ChordUnit C x y x₀ y₀ x₂ y₂ * PointFraction C x y x₂ y₂ ∈ PointFractionModule C x y x₂ y₂ := by
    rw [mul_assoc]; exact htr _ (by rw [← S02]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hwA := mem_subring_of_mem_pointFractionModule C H hb2 c2 hwI hwg
  have hw1 := norm_mul_sub_one_lt_one₄ C.toCe hzU U02
  have hcl0 := class_eq_zero_of_mem_affine_subring C hwA hw1
  have hdec : ChordUnit C x y x₀ y₀ x₂ y₂ = (z * ChordUnit C x y x₀ y₀ x₂ y₂) * (ChordUnit C x y x₀ y₀ x₁ y₁ * ChordUnit C x y x₁ y₁ x₂ y₂) := by
    linear_combination (-ChordUnit C x y x₀ y₀ x₂ y₂) * hz
  rw [hdec, coverClass_mul C (isUnit_of_norm_sub_one_lt_one C.toCe hw1) (isUnit_of_norm_sub_one_lt_one C.toCe hUU),
    coverClass_mul C (isUnit_of_norm_sub_one_lt_one C.toCe U01) (isUnit_of_norm_sub_one_lt_one C.toCe U12), hcl0]
  have e3 : (0 : C.toCe.Q) + (C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) + C.toCe.cl (ChordUnit C x y x₁ y₁ x₂ y₂)) -
      C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) - C.toCe.cl (ChordUnit C x y x₁ y₁ x₂ y₂) = 0 := by abel
  rw [e3]; exact zero_mem _

end PadicSections.G.LocalCurveModels

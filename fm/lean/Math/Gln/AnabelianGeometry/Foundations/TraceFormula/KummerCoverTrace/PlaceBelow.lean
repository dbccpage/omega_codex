import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.FrobeniusCommutation
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.GaloisTransitive
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteFixedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace PlaceBelowKummerCover

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

omit [Algebra kk K] in
theorem placeBelowKummerCover_ne_top (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (W : HPlace (AlgebraicClosure kk) L1) :
    W.1.comap (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1) ≠ ⊤ := by
  intro h
  apply W.2.2
  rw [eq_top_iff]
  intro z _
  obtain ⟨P, hPm, hP⟩ := IsIntegral.of_finite (ConstantFieldCompositum (kk := kk) ι) z
  have hsub : ∀ a : ConstantFieldCompositum (kk := kk) ι, algebraMap (ConstantFieldCompositum (kk := kk) ι) L1 a ∈ W.1 := by
    intro a
    have : a ∈ W.1.comap (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1) := by rw [h]; exact ValuationSubring.mem_top a
    exact this
  let φ : ConstantFieldCompositum (kk := kk) ι →+* W.1 := (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1).codRestrict W.1 hsub
  have hI : IsIntegral W.1 z := by
    refine ⟨P.map φ, hPm.map φ, ?_⟩
    rw [eval₂_map]
    exact hP
  have hint : W.1.valuation.Integers W.1 := by
    have := Valuation.valuationSubring.integers W.1.valuation
    rwa [ValuationSubring.valuationSubring_valuation] at this
  have := hint.mem_of_integral hI
  rw [Valuation.mem_integer_iff] at this
  exact (W.1.valuation_le_one_iff z).1 this

def PlaceBelowCompositum (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (W : HPlace (AlgebraicClosure kk) L1) : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) :=
  ⟨W.1.comap (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c,
    placeBelowKummerCover_ne_top ι hfd W⟩

theorem placeBelowCompositum_mem (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (W : HPlace (AlgebraicClosure kk) L1) (x : ConstantFieldCompositum (kk := kk) ι) :
    x ∈ (PlaceBelowCompositum ι hfd W).1 ↔ (x : L1) ∈ W.1 := Iff.rfl

theorem placeBelowKummerCover_up (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι)) :
    ∃ W : HPlace (AlgebraicClosure kk) L1, PlaceBelowCompositum ι hfd W = V := by
  obtain ⟨W', hW'⟩ := valuation_ring_extends_algebraic (ConstantFieldCompositum (kk := kk) ι) L1
    (Algebra.IsAlgebraic.of_finite _ _) V.1
  refine ⟨⟨W', fun c => ?_, fun htop => ?_⟩, Subtype.ext hW'⟩
  · rw [IsScalarTower.algebraMap_apply (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) L1]
    have : algebraMap (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) c ∈
        W'.comap (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1) := by rw [hW']; exact V.2.1 c
    exact this
  · apply V.2.2
    rw [← hW', htop]
    ext x
    simp

theorem placeBelowKummerCover_trans (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (hgal : IsGalois (ConstantFieldCompositum (kk := kk) ι) L1) (W W' : HPlace (AlgebraicClosure kk) L1)
    (h : PlaceBelowCompositum ι hfd W = PlaceBelowCompositum ι hfd W') :
    ∃ σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1, HPlace.push (GaloisToKAut ι σ) W = W' := by
  obtain ⟨τ, hτ⟩ := galois_transitive_on_valuation_rings (ConstantFieldCompositum (kk := kk) ι) L1 hfd hgal W.1 W'.1
    (congrArg (fun V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) => V.1) h)
  refine ⟨τ⁻¹, Subtype.ext ?_⟩
  ext x
  change τ x ∈ W.1 ↔ x ∈ W'.1
  exact (hτ x).symm

theorem placeBelowCompositum_push (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (t : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x) (W : HPlace (AlgebraicClosure kk) L1) :
    PlaceBelowCompositum ι hfd (HPlace.push t W) = HPlace.push (ConstantCompositumRestrict ι hι t ht) (PlaceBelowCompositum ι hfd W) := by
  apply Subtype.ext
  ext x
  exact Iff.rfl

theorem placeBelowCompositum_geo (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) (W : HPlace (AlgebraicClosure kk) L1) :
    PlaceBelowCompositum ι hfd (HPlace.push g W) = PlaceBelowCompositum ι hfd W := by
  apply Subtype.ext
  ext x
  change g.σ.symm (x : L1) ∈ W.1 ↔ (x : L1) ∈ W.1
  have : g.σ.symm (x : L1) = x := by
    apply g.σ.injective
    rw [RingEquiv.apply_symm_apply, geoL_fixes_constantCompositum ι hι g hg x.1 x.2]
  rw [this]

theorem geoL_apply_eq_self_of_push_eq (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (W : HPlace (AlgebraicClosure kk) L1) (hyW : W.1.valuation y = 1)
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) (hW : HPlace.push g W = W) (z : L1) :
    g.σ z = z := by
  have hyin : y ∈ W.1 := (W.1.valuation_le_one_iff y).1 hyW.le
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF W hyin
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hyW] at hc
    exact lt_irrefl _ hc
  obtain ⟨hga, -⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF g hg.1
  set a := LFunctionModPrime.chL y g
  have h1 : W.1.valuation (g.σ (y - algebraMap _ L1 c)) < 1 := by
    have := (HPlace.push_lt_iff g W (g.σ (y - algebraMap _ L1 c)) 1).2
    rw [hW, map_one] at this
    apply this
    rw [RingEquiv.symm_apply_apply, map_one]
    exact hc
  rw [map_sub, hg.2, ← hga] at h1
  have h2 : W.1.valuation (algebraMap _ L1 a * (y - algebraMap _ L1 c)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 a))).trans_lt hc
  have h3 : W.1.valuation (algebraMap _ L1 ((a - 1) * c)) < 1 := by
    have e : algebraMap _ L1 ((a - 1) * c) =
        (algebraMap _ L1 a * y - algebraMap _ L1 c) - algebraMap _ L1 a * (y - algebraMap _ L1 c) := by
      rw [map_mul, map_sub, map_one]; ring
    rw [e]
    exact lt_of_le_of_lt (W.1.valuation.map_sub _ _) (max_lt h1 h2)
  have ha : a = 1 := by
    by_contra hne
    have hne' : (a - 1) * c ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) hc0
    rw [PadicSections.V.CPDeg1_vconst W hne'] at h3
    exact lt_irrefl _ h3
  have hgy : g.σ y = y := by rw [← hga, ha, map_one, one_mul]
  have := ringHom_ext_of_constants_range_root (kk := kk) ι y hgen g.σ.toRingHom (RingHom.id L1) (fun a => hg.2 a)
    (fun x => hg.1 x) hgy
  exact congrArg (fun f : L1 →+* L1 => f z) this

end PlaceBelowKummerCover
end G
end PadicSections

namespace PadicSections
namespace G
namespace PlaceBelowKummerCover

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup

theorem valuation_lt_one_iff_mem_and_not_inv_mem₂ {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ ¬ (x ≠ 0 ∧ x⁻¹ ∈ A) := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff x).1 h.le, fun ⟨hx0, hxi⟩ => ?_⟩
    have h2 := (A.valuation_le_one_iff _).2 hxi
    rw [map_inv₀] at h2
    have hne : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    exact absurd ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2) (not_le.2 h)
  · rintro ⟨hx, hn⟩
    have h1 := (A.valuation_le_one_iff x).2 hx
    refine lt_of_le_of_ne h1 fun h => hn ⟨?_, ?_⟩
    · rintro rfl; simp at h
    · apply (A.valuation_le_one_iff _).1
      rw [map_inv₀, h, inv_one]

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

omit [Algebra kk K] in
theorem placeBelowCompositum_lt (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (W : HPlace (AlgebraicClosure kk) L1) (x : ConstantFieldCompositum (kk := kk) ι) :
    (PlaceBelowCompositum ι hfd W).1.valuation x < 1 ↔ W.1.valuation (x : L1) < 1 := by
  rw [valuation_lt_one_iff_mem_and_not_inv_mem₂, valuation_lt_one_iff_mem_and_not_inv_mem₂]
  change (x : L1) ∈ W.1 ∧ ¬ (x ≠ 0 ∧ ((x⁻¹ : ConstantFieldCompositum (kk := kk) ι) : L1) ∈ W.1) ↔ _
  rw [IntermediateField.coe_inv]
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]

omit [Algebra kk K] in
theorem placeBelowCompositum_res (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (W : HPlace (AlgebraicClosure kk) L1) (x : ConstantFieldCompositum (kk := kk) ι) :
    ConstantBaseChange.residueValue (PlaceBelowCompositum ι hfd W) x = ConstantBaseChange.residueValue W (x : L1) := by
  by_cases hx : (x : L1) ∈ W.1
  · obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF W hx
    rw [resV_eq_of_valuation_sub_lt_one W ha]
    apply resV_eq_of_valuation_sub_lt_one
    rw [placeBelowCompositum_lt]
    exact ha
  · rw [resV_eq_zero_of_notMem W hx]
    exact resV_eq_zero_of_notMem _ hx

omit [Algebra kk K] in
theorem res_tau (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (τ : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (e : ℕ)
    (he : ∀ a : AlgebraicClosure kk, τ.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (W : HPlace (AlgebraicClosure kk) L1) (hW : HPlace.push τ W = W) (x : L1) (hx : x ∈ W.1) :
    ConstantBaseChange.residueValue W (τ.σ x) = ConstantBaseChange.residueValue W x ^ e := by
  obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF W hx
  rw [resV_eq_of_valuation_sub_lt_one W ha]
  apply resV_eq_of_valuation_sub_lt_one
  have h1 := (HPlace.push_lt_iff τ W (τ.σ (x - algebraMap _ L1 a)) 1).2
  rw [hW, map_one, RingEquiv.symm_apply_apply, map_one] at h1
  have e0 : τ.σ (x - algebraMap _ L1 a) = τ.σ x - algebraMap _ L1 (a ^ e) := by
    rw [map_sub τ.σ, he, map_pow]
  rw [e0] at h1
  exact h1 ha

omit [Algebra kk K] in
theorem resV_mul_of_mem (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (W : HPlace (AlgebraicClosure kk) L1) (x x' : L1) (hx : x ∈ W.1) (hx' : x' ∈ W.1) :
    ConstantBaseChange.residueValue W (x * x') = ConstantBaseChange.residueValue W x * ConstantBaseChange.residueValue W x' := by
  obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF W hx
  obtain ⟨a', ha'⟩ := PadicSections.V.CPDeg1_value hF W hx'
  rw [resV_eq_of_valuation_sub_lt_one W ha, resV_eq_of_valuation_sub_lt_one W ha']
  apply resV_eq_of_valuation_sub_lt_one
  have e : x * x' - algebraMap _ L1 (a * a') =
      x * (x' - algebraMap _ L1 a') + algebraMap _ L1 a' * (x - algebraMap _ L1 a) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 hx)).trans_lt ha'
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 a'))).trans_lt ha

omit [Algebra kk K] in
theorem resV_pow_of_mem (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (W : HPlace (AlgebraicClosure kk) L1) (x : L1) (hx : x ∈ W.1) (n : ℕ) :
    ConstantBaseChange.residueValue W (x ^ n) = ConstantBaseChange.residueValue W x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    apply resV_eq_of_valuation_sub_lt_one
    rw [map_one, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, resV_mul_of_mem hF W _ _ (W.1.pow_mem hx n) hx, ih, pow_succ]

omit [Algebra kk K] in
theorem resV_algebraMap_const (W : HPlace (AlgebraicClosure kk) L1) (a : AlgebraicClosure kk) :
    ConstantBaseChange.residueValue W (algebraMap _ L1 a) = a := by
  apply resV_eq_of_valuation_sub_lt_one
  rw [sub_self, map_zero]; exact zero_lt_one

omit [Algebra kk K] in
theorem eq_resV_pow_sub_one_of_fixed_place (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (τ : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (e : ℕ) (he1 : 1 ≤ e)
    (he : ∀ a : AlgebraicClosure kk, τ.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (W : HPlace (AlgebraicClosure kk) L1) (hW : HPlace.push τ W = W) (y : L1) (hyW : W.1.valuation y = 1)
    (c : AlgebraicClosure kk) (hc : algebraMap _ L1 c * y = τ.σ y) :
    c = ConstantBaseChange.residueValue W y ^ (e - 1) := by
  have hy : y ∈ W.1 := (W.1.valuation_le_one_iff y).1 hyW.le
  have h1 := res_tau hF τ e he W hW y hy
  rw [← hc, resV_mul_of_mem hF W _ _ (W.2.1 c) hy, resV_algebraMap_const] at h1
  have hy0 : ConstantBaseChange.residueValue W y ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF W hy
    rw [resV_eq_of_valuation_sub_lt_one W ha] at h0
    rw [h0, map_zero, sub_zero, hyW] at ha
    exact lt_irrefl _ ha
  have : ConstantBaseChange.residueValue W y ^ e = ConstantBaseChange.residueValue W y ^ (e - 1) * ConstantBaseChange.residueValue W y := by
    rw [← pow_succ, Nat.sub_add_cancel he1]
  rw [this] at h1
  exact mul_right_cancel₀ hy0 h1

omit [Algebra kk K] in
theorem valuation_root_eq_one_of_comap_valuation_eq_one (ι : K →+* L1) (y : L1) (b : K) (d : ℕ) (hd : 1 ≤ d) (hy : y ^ d = ι b)
    (W : HPlace (AlgebraicClosure kk) L1) (hb : (W.1.comap ι).valuation b = 1) :
    W.1.valuation y = 1 := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have h1 : b ∈ W.1.comap ι := ((W.1.comap ι).valuation_le_one_iff b).1 hb.le
  have h2 : b⁻¹ ∈ W.1.comap ι := by
    apply ((W.1.comap ι).valuation_le_one_iff _).1
    rw [map_inv₀, hb, inv_one]
  have hιb : W.1.valuation (ι b) = 1 := by
    apply le_antisymm ((W.1.valuation_le_one_iff _).2 h1)
    have h3 := (W.1.valuation_le_one_iff _).2 (show ι b⁻¹ ∈ W.1 from h2)
    rw [map_inv₀, map_inv₀] at h3
    have hne : W.1.valuation (ι b) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 hb0)
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h3
  rw [← hy, map_pow] at hιb
  rcases lt_trichotomy (W.1.valuation y) 1 with h | h | h
  · exact absurd hιb (ne_of_lt (pow_lt_one₀ zero_le' h (by omega)))
  · exact h
  · exact absurd hιb (ne_of_gt (one_lt_pow₀ h (by omega)))

end PlaceBelowKummerCover
end G
end PadicSections

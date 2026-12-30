import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.GaussValuations
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.RiemannRochFunction
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues

section G
variable {R L : Type} [CommRing R] [Field L] (φ : R →+* L)

theorem valuation_eval_le_pow_natDegree (W : ValuationSubring L) (hc : ∀ c, φ c ∈ W) (q : Polynomial R) {y : L} (hy1 : 1 ≤ W.valuation y) :
    W.valuation (q.eval₂ φ y) ≤ W.valuation y ^ q.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply Valuation.map_sum_le
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul, map_pow]
  calc _ ≤ 1 * W.valuation y ^ k := mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).2 (hc _)) zero_le
    _ = W.valuation y ^ k := one_mul _
    _ ≤ _ := pow_le_pow_right₀ hy1 (Nat.lt_succ_iff.1 hk)

theorem eval_mem_valuationSubring (W : ValuationSubring L) (hc : ∀ c, φ c ∈ W) (q : Polynomial R) {y : L} (hy : y ∈ W) :
    q.eval₂ φ y ∈ W := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact W.toSubring.sum_mem fun k _ => W.mul_mem _ _ (hc _) (W.pow_mem hy _)

theorem root_mem_valuationSubring_of_monic (W : ValuationSubring L) (hc : ∀ c, φ c ∈ W) {y z : L} (P : Polynomial L) (hP : P.Monic)
    (hz : P.eval z = 0) (hq : ∀ j, ∃ q : Polynomial R, P.coeff j = q.eval₂ φ y) (hy : y ∈ W) : z ∈ W := by
  apply (W.valuation_le_one_iff z).1
  apply valuation_root_le_of_monic_coeff_le W P hP hz 1 le_rfl
  intro j _
  obtain ⟨q, hq⟩ := hq j
  rw [hq]
  exact (W.valuation_le_one_iff _).2 (eval_mem_valuationSubring φ W hc q hy)

theorem exists_valuation_root_le_pow {y z : L} (P : Polynomial L) (hP : P.Monic) (hz : P.eval z = 0)
    (hq : ∀ j, ∃ q : Polynomial R, P.coeff j = q.eval₂ φ y) : ∃ D : ℕ, ∀ W : ValuationSubring L,
    (∀ c, φ c ∈ W) → y ∉ W → W.valuation z ≤ W.valuation y ^ D := by
  choose q hq using hq
  refine ⟨(Finset.range P.natDegree).sup fun j => (q j).natDegree, fun W hc hy => ?_⟩
  have hy1 : 1 < W.valuation y := by
    rw [← not_le]; exact fun h => hy ((W.valuation_le_one_iff y).1 h)
  apply valuation_root_le_of_monic_coeff_le W P hP hz _ (one_le_pow₀ hy1.le)
  intro j hj
  rw [hq j]
  exact (valuation_eval_le_pow_natDegree φ W hc (q j) hy1.le).trans (pow_le_pow_right₀ hy1.le
    (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.2 hj)))

end G

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_eq_residue_of_mem (M : GaussModel b F) (i : Fin M.n) {a : F} (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := by
  simp [GaussModel.red, h]

theorem gaussModel_red_add (M : GaussModel b F) (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x + y) = M.red i x + M.red i y := by
  rw [red_eq_residue_of_mem M i hx, red_eq_residue_of_mem M i hy, red_eq_residue_of_mem M i (add_mem hx hy), ← map_add]; rfl

theorem red_mul_of_mem₂ (M : GaussModel b F) (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  rw [red_eq_residue_of_mem M i hx, red_eq_residue_of_mem M i hy, red_eq_residue_of_mem M i (mul_mem hx hy), ← map_mul]; rfl

theorem gaussModel_red_pow (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (n : ℕ) :
    M.red i (x ^ n) = M.red i x ^ n := by
  rw [red_eq_residue_of_mem M i hx, red_eq_residue_of_mem M i (pow_mem hx n), ← map_pow]; rfl

theorem gaussModel_red_const (M : GaussModel b F) (i : Fin M.n) (c : b.O) :
    M.red i (ArtinSchreierPicard.up b.O c) = algebraMap κ (M.Fb i) (b.r c) := by
  have h : algebraMap Ω F c ∈ M.V i := ((Gs_t_V M i).1 c).2 c.2
  rw [show ArtinSchreierPicard.up b.O c = algebraMap Ω F c from rfl, red_eq_residue_of_mem M i h]
  exact (M.rd i).2.2.2 c h

theorem integer_const_mem_gaussValuation (M : GaussModel b F) (i : Fin M.n) : ∀ c : b.O, ArtinSchreierPicard.up b.O c ∈ M.V i :=
  fun c => ((Gs_t_V M i).1 c).2 c.2

theorem red_eval_eq_eval_map_red (M : GaussModel b F) (i : Fin M.n) {u : F} (hu : u ∈ M.V i) (q : Polynomial b.O) :
    M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) u) = (q.map b.r).eval₂ (algebraMap κ (M.Fb i)) (M.red i u) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, gaussModel_red_add M i (eval_mem_valuationSubring _ _ (integer_const_mem_gaussValuation M i) p hu)
      (eval_mem_valuationSubring _ _ (integer_const_mem_gaussValuation M i) q hu), hp, hq, Polynomial.map_add, Polynomial.eval₂_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, red_mul_of_mem₂ M i (integer_const_mem_gaussValuation M i a) (pow_mem hu n), gaussModel_red_pow M i hu,
      gaussModel_red_const, Polynomial.map_monomial, Polynomial.eval₂_monomial]

theorem exists_monic_red_root (M : GaussModel b F) (i : Fin M.n) {u a : F} (hu : u ∈ M.V i) (ha : a ∈ IntegralOverChart b u) :
    ∃ P : Polynomial (M.Fb i), P.Monic ∧ P.eval (M.red i a) = 0 ∧
      ∀ j, ∃ q : Polynomial κ, P.coeff j = q.eval₂ (algebraMap κ (M.Fb i)) (M.red i u) := by
  obtain ⟨p, hm, he, hq⟩ := exists_monic_of_mem_integralOverChart b ha
  have hcm : ∀ j, p.coeff j ∈ M.V i := fun j => by
    obtain ⟨q, hq⟩ := hq j; rw [hq]; exact eval_mem_valuationSubring _ _ (integer_const_mem_gaussValuation M i) q hu
  have hl : p ∈ Polynomial.lifts (M.V i).subtype :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨p.coeff j, hcm j⟩, rfl⟩
  obtain ⟨P₀, hP₀, -, hP₀m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hav : a ∈ M.V i := mem_valuationSubring_of_integralOverChart b ha (M.V i) (fun c hc => ((Gs_t_V M i).1 c).2 hc) hu
  refine ⟨P₀.map (M.R i), hP₀m.map _, ?_, fun j => ?_⟩
  · rw [red_eq_residue_of_mem M i hav, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have h0 : P₀.eval ⟨a, hav⟩ = 0 := by
      apply Subtype.ext
      have := congrArg (Polynomial.eval a) hP₀
      rw [Polynomial.eval_map, he] at this
      rw [show ((P₀.eval ⟨a, hav⟩ : M.V i) : F) = P₀.eval₂ (M.V i).subtype a from
        (Polynomial.eval₂_at_apply (M.V i).subtype ⟨a, hav⟩).symm, this]
      rfl
    rw [h0, map_zero]
  · obtain ⟨q, hq⟩ := hq j
    refine ⟨q.map b.r, ?_⟩
    rw [Polynomial.coeff_map, ← red_eval_eq_eval_map_red M i hu q, ← hq]
    have : (P₀.coeff j : F) = p.coeff j := by rw [← hP₀, Polynomial.coeff_map]; rfl
    rw [red_eq_residue_of_mem M i (hcm j)]
    congr 1
    exact Subtype.ext this
end R

section R2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_mem_place_of_integralOverChart (M : GaussModel b F) (i : Fin M.n) {u a : F} (hu : u ∈ M.V i) (ha : a ∈ IntegralOverChart b u)
    (x : HPlace κ (M.Fb i)) (hx : M.red i u ∈ x.1) : M.red i a ∈ x.1 := by
  obtain ⟨P, hP, he, hq⟩ := exists_monic_red_root M i hu ha
  exact root_mem_valuationSubring_of_monic (algebraMap κ (M.Fb i)) x.1 (fun c => x.2.1 c) P hP he hq hx

theorem exists_valuation_red_le_pow (M : GaussModel b F) (i : Fin M.n) {u a : F} (hu : u ∈ M.V i) (ha : a ∈ IntegralOverChart b u) :
    ∃ D : ℕ, ∀ x : HPlace κ (M.Fb i), M.red i u ∉ x.1 → x.1.valuation (M.red i a) ≤ x.1.valuation (M.red i u) ^ D := by
  obtain ⟨P, hP, he, hq⟩ := exists_monic_red_root M i hu ha
  obtain ⟨D, hD⟩ := exists_valuation_root_le_pow (algebraMap κ (M.Fb i)) P hP he hq
  exact ⟨D, fun x hx => hD x.1 (fun c => x.2.1 c) hx⟩
end R2

section V
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_const_eq_one_of_ne_zero₃ (V : HPlace k L) {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k L c) = 1 := by
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) ?_
  have h1 : V.1.valuation (algebraMap k L c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h1
  have h0 : V.1.valuation (algebraMap k L c) ≠ 0 := by simp [hc]
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h1

theorem eq_of_place_val (V : HPlace k L) {f : L} {c c' : k} (h : ArtinSchreierPicard.Val V f c) (h' : ArtinSchreierPicard.Val V f c') : c = c' := by
  by_contra hne
  have e : algebraMap k L (c' - c) = (f - algebraMap k L c) - (f - algebraMap k L c') := by rw [map_sub]; ring
  have h1 := valuation_const_eq_one_of_ne_zero₃ V (sub_ne_zero.2 (Ne.symm hne))
  rw [e] at h1
  exact absurd h1 (ne_of_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')))

theorem place_val_add (V : HPlace k L) {f g : L} {c d : k} (h : ArtinSchreierPicard.Val V f c) (h' : ArtinSchreierPicard.Val V g d) :
    ArtinSchreierPicard.Val V (f + g) (c + d) := by
  show V.1.valuation _ < 1
  rw [map_add, show f + g - (algebraMap k L c + algebraMap k L d) = (f - algebraMap k L c) + (g - algebraMap k L d) by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h h')

theorem place_val_const_mul (V : HPlace k L) {f : L} {c : k} (h : ArtinSchreierPicard.Val V f c) (e : k) :
    ArtinSchreierPicard.Val V (algebraMap k L e * f) (e * c) := by
  show V.1.valuation _ < 1
  rw [map_mul, ← mul_sub, map_mul]
  calc _ ≤ 1 * V.1.valuation (f - algebraMap k L c) :=
        mul_le_mul_of_nonneg_right ((V.1.valuation_le_one_iff _).2 (V.2.1 e)) zero_le
    _ < 1 := by rw [one_mul]; exact h

theorem place_val_const (V : HPlace k L) (c : k) : ArtinSchreierPicard.Val V (algebraMap k L c) c := by
  show V.1.valuation _ < 1
  simp

theorem mem_of_place_val (V : HPlace k L) {f : L} {c : k} (h : ArtinSchreierPicard.Val V f c) : f ∈ V.1 := by
  have : f = (f - algebraMap k L c) + algebraMap k L c := by ring
  rw [this]
  exact add_mem ((V.1.valuation_le_one_iff _).1 (le_of_lt h)) (V.2.1 c)

end V

theorem exists_add_linear_combination_ne_zero {K ι : Type} [Field K] [Infinite K] (T : Finset ι) (δ : ι → K) (e : ι → ι → K)
    (he : ∀ x ∈ T, e x x ≠ 0) : ∃ lam : ι → K, ∀ x ∈ T, δ x + ∑ y ∈ T, lam y * e y x ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert z T hz ih =>
    obtain ⟨lam, hlam⟩ := ih fun x hx => he x (Finset.mem_insert_of_mem hx)
    set c : ι → K := fun x => δ x + ∑ y ∈ T, lam y * e y x with hc
    obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset ((insert z T).image fun x => -(c x) / e z x)
    refine ⟨Function.update lam z μ, fun x hx => ?_⟩
    have hs : ∑ y ∈ insert z T, Function.update lam z μ y * e y x = μ * e z x + ∑ y ∈ T, lam y * e y x := by
      rw [Finset.sum_insert hz, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hz hy)]
    rw [hs, ← add_assoc, add_comm (δ x), add_assoc]
    change μ * e z x + c x ≠ 0
    by_cases hzx : e z x = 0
    · have hxz : x ≠ z := fun h => he z (Finset.mem_insert_self z T) (h ▸ hzx)
      have hxT : x ∈ T := (Finset.mem_insert.1 hx).resolve_left hxz
      rw [hzx, mul_zero, zero_add]; exact hlam x hxT
    · intro h0
      apply hμ
      refine Finset.mem_image.2 ⟨x, hx, ?_⟩
      field_simp
      linear_combination -h0

theorem exists_eq_algebraMap_of_isAlgebraic₃ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] {x : F} (h : IsAlgebraic Ω x) :
    ∃ z : Ω, x = algebraMap Ω F z := by
  have hi : IsIntegral Ω x := h.isIntegral
  have hs := (IsAlgClosed.splits (minpoly Ω x)).eq_prod_roots_of_monic (minpoly.monic hi)
  have h0 : Polynomial.aeval x (minpoly Ω x) = 0 := minpoly.aeval Ω x
  rw [hs, map_multiset_prod, Multiset.prod_eq_zero_iff] at h0
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h0
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
  refine ⟨z, ?_⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hy0
  exact sub_eq_zero.1 hy0

theorem adjoin_simple_sub_algebraMap₂ {K L : Type} [Field K] [Field L] [Algebra K L] (x : L) (c : K) :
    K⟮x - algebraMap K L c⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x) (IntermediateField.algebraMap_mem _ c)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K L c))
      (IntermediateField.algebraMap_mem K⟮x - algebraMap K L c⟯ c)
    rwa [sub_add_cancel] at h

end ComponentReductionValues
end PadicSections.G.LocalCurveModels

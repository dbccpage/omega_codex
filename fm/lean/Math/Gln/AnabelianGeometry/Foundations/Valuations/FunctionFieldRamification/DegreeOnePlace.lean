import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover

noncomputable section

namespace PadicSections
namespace G

open Polynomial B

theorem valuation_lt_one_of_mem_of_inv_notMem {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {z : Ω} (hz : z ∈ A)
    (h : z = 0 ∨ z⁻¹ ∉ A) : A.valuation z < 1 := by
  rcases h with rfl | h
  · simp
  · by_contra hc
    have h1 : A.valuation z = 1 := le_antisymm ((A.valuation_le_one_iff z).2 hz) (not_lt.1 hc)
    apply h
    rw [← A.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem mem_and_inv_notMem_of_valuation_lt_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {z : Ω}
    (h : A.valuation z < 1) : z ∈ A ∧ (z = 0 ∨ z⁻¹ ∉ A) := by
  refine ⟨(A.valuation_le_one_iff z).1 h.le, ?_⟩
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    intro hin
    have h2 := (A.valuation_le_one_iff _).2 hin
    rw [map_inv₀] at h2
    have hpos : 0 < A.valuation z := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hz
    exact absurd ((inv_le_one₀ hpos).1 h2) (not_le.2 h)

theorem valuation_eq_one_of_mem_of_inv_mem₂ {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {z : Ω} (h0 : z ≠ 0)
    (hz : z ∈ A) (hz' : z⁻¹ ∈ A) : A.valuation z = 1 := by
  have h1 := (A.valuation_le_one_iff z).2 hz
  have h2 := (A.valuation_le_one_iff _).2 hz'
  rw [map_inv₀] at h2
  have hpos : 0 < A.valuation z := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact h0
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem exists_const_valuation_sub_lt_one_of_deg_one {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (hdeg : V.deg = 1) (b : F) (hb : b ∈ V.1) :
    ∃ c : k, V.1.valuation (b - algebraMap k F c) < 1 := by
  unfold HPlace.deg at hdeg
  have h1mem : (1 : F) ∈ V.ring := V.1.one_mem
  have hbmem : b ∈ V.ring := hb
  let q1 : V.ring ⧸ (V.max).comap V.ring.subtype := Submodule.Quotient.mk ⟨1, h1mem⟩
  have hq1 : q1 ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    change V.1.valuation 1 < 1 at h
    simp at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' q1 hq1).1 hdeg
    (Submodule.Quotient.mk ⟨b, hbmem⟩)
  refine ⟨c, ?_⟩
  have h0 : (Submodule.Quotient.mk (⟨b, hbmem⟩ - c • ⟨1, h1mem⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← hc, sub_self]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  change V.1.valuation (b - c • (1 : F)) < 1 at h0
  rwa [Algebra.smul_def, mul_one] at h0

theorem one_le_valuation_multiset_prod {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (s : Multiset Ω)
    (h : ∀ x ∈ s, 1 ≤ A.valuation x) : 1 ≤ A.valuation s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    calc (1 : _) = 1 * 1 := (one_mul 1).symm
      _ ≤ A.valuation a * A.valuation s.prod := mul_le_mul' ha hs

theorem exists_const_valuation_sub_lt_one_of_algebraic {k K0 Ω : Type} [Field k] [IsAlgClosed k] [Field K0] [Field Ω]
    [Algebra k K0] [Algebra K0 Ω] [Algebra.IsAlgebraic K0 Ω] (w : ValuationSubring Ω)
    (hk : ∀ c : k, c ≠ 0 → w.valuation (algebraMap K0 Ω (algebraMap k K0 c)) = 1)
    (hO : ∀ b : K0, algebraMap K0 Ω b ∈ w → ∃ c : k,
      w.valuation (algebraMap K0 Ω b - algebraMap K0 Ω (algebraMap k K0 c)) < 1)
    (a : Ω) (ha : a ∈ w) : ∃ c : k, w.valuation (a - algebraMap K0 Ω (algebraMap k K0 c)) < 1 := by
  classical
  set ι : k →+* Ω := (algebraMap K0 Ω).comp (algebraMap k K0) with hι
  set O := w.comap (algebraMap K0 Ω) with hOdef
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) a
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image (fun i => O.valuation (p.coeff i))
    (Polynomial.nonempty_support_iff.2 hp0)
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  set p₁ := C (p.coeff j)⁻¹ * p with hp₁
  have hpos : 0 < O.valuation (p.coeff j) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hcj
  have hcoef : ∀ i, p₁.coeff i ∈ O := by
    intro i
    rw [hp₁, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · rw [← O.valuation_le_one_iff, inv_mul_eq_div, map_div₀, div_le_one₀ hpos]
      exact hjmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, mul_zero]; exact O.zero_mem
  have hp1j : p₁.coeff j = 1 := by rw [hp₁, coeff_C_mul, inv_mul_cancel₀ hcj]
  have hp1x : aeval a p₁ = 0 := by rw [hp₁, map_mul, hpx, mul_zero]
  have hlm : ∀ i, ∃ c : k, w.valuation (algebraMap K0 Ω (p₁.coeff i) - ι c) < 1 :=
    fun i => hO _ (ValuationSubring.mem_comap.1 (hcoef i))
  choose lam hlam using hlm
  set N := p₁.natDegree with hN
  have hjN : j ≤ N := Polynomial.le_natDegree_of_ne_zero (by rw [hp1j]; exact one_ne_zero)
  set g : k[X] := ∑ i ∈ Finset.range (N + 1), C (lam i) * X ^ i with hg
  have hgj : g.coeff j = lam j := by
    rw [hg, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hjN))]
  have hlamj : lam j ≠ 0 := by
    intro h0
    have := hlam j
    rw [hp1j, h0, map_zero, sub_zero, map_one, map_one] at this
    exact lt_irrefl _ this
  have hg0 : g ≠ 0 := by
    intro h0; apply hlamj; rw [← hgj, h0, coeff_zero]
  have hva : w.valuation a ≤ 1 := (w.valuation_le_one_iff a).2 ha
  have hgev : w.valuation (eval₂ ι a g) < 1 := by
    have hsum : aeval a p₁ = ∑ i ∈ Finset.range (N + 1), algebraMap K0 Ω (p₁.coeff i) * a ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      rfl
    have hge : eval₂ ι a g = ∑ i ∈ Finset.range (N + 1), ι (lam i) * a ^ i := by
      rw [hg, Polynomial.eval₂_finsetSum]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    have hdiff : eval₂ ι a g = ∑ i ∈ Finset.range (N + 1),
        (ι (lam i) - algebraMap K0 Ω (p₁.coeff i)) * a ^ i := by
      rw [hge]
      have h0 : ∑ i ∈ Finset.range (N + 1), algebraMap K0 Ω (p₁.coeff i) * a ^ i = 0 := by
        rw [← hsum, hp1x]
      rw [← sub_zero (∑ i ∈ Finset.range (N + 1), ι (lam i) * a ^ i), ← h0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiff]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    calc w.valuation (algebraMap K0 Ω (p₁.coeff i) - ι (lam i)) * w.valuation a ^ i
        ≤ w.valuation (algebraMap K0 Ω (p₁.coeff i) - ι (lam i)) * 1 := by
          gcongr; exact pow_le_one₀ zero_le hva
      _ < 1 := by rw [mul_one]; exact hlam i
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hev : eval₂ ι a g = ι g.leadingCoeff * (g.roots.map (fun r => a - ι r)).prod := by
    conv_lhs => rw [← hfac]
    rw [eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hlead : w.valuation (ι g.leadingCoeff) = 1 := hk _ (leadingCoeff_ne_zero.2 hg0)
  rw [hev, map_mul, hlead, one_mul] at hgev
  by_contra hno
  push Not at hno
  have : 1 ≤ w.valuation (g.roots.map (fun r => a - ι r)).prod := by
    apply one_le_valuation_multiset_prod
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hno r
  exact absurd hgev (not_lt.2 this)

theorem valuation_apply_sub_lt_one_of_residue_from_base {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω]
    (w : ValuationSubring Ω)
    (hres : ∀ a ∈ w, ∃ c : K0, w.valuation (a - algebraMap K0 Ω c) < 1)
    (σ : Ω ≃ₐ[K0] Ω) (hσ : ∀ a, σ a ∈ w ↔ a ∈ w) : ∀ a ∈ w, w.valuation (σ a - a) < 1 := by
  intro a ha
  obtain ⟨c, hc⟩ := hres a ha
  set b := a - algebraMap K0 Ω c with hb
  have hσb : w.valuation (σ b) < 1 := by
    obtain ⟨hbw, hb'⟩ := mem_and_inv_notMem_of_valuation_lt_one w hc
    refine valuation_lt_one_of_mem_of_inv_notMem w ((hσ b).2 hbw) ?_
    rcases hb' with h0 | h0
    · left; rw [h0, map_zero]
    · right
      rw [← map_inv₀, hσ]; exact h0
  have heq : σ a - a = σ b - b := by
    rw [hb, map_sub, AlgEquiv.commutes]; ring
  rw [heq]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hσb hc)

theorem const_approx_of_deg_one_place_below {k K0 Ω : Type} [Field k] [Field K0] [Field Ω] [Algebra k K0]
    [Algebra K0 Ω] (w : ValuationSubring Ω) (V : HPlace k K0)
    (hV : w.comap (algebraMap K0 Ω) = V.1) (hdeg : V.deg = 1) :
    (∀ c : k, c ≠ 0 → w.valuation (algebraMap K0 Ω (algebraMap k K0 c)) = 1) ∧
    (∀ b : K0, algebraMap K0 Ω b ∈ w → ∃ c : k,
      w.valuation (algebraMap K0 Ω b - algebraMap K0 Ω (algebraMap k K0 c)) < 1) := by
  constructor
  · intro c hc
    have h1 : algebraMap k K0 c ∈ V.1 := V.2.1 c
    have h2 : (algebraMap k K0 c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 c⁻¹
    rw [← hV, ValuationSubring.mem_comap] at h1 h2
    rw [map_inv₀] at h2
    exact valuation_eq_one_of_mem_of_inv_mem₂ w ((_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc)) h1 h2
  · intro b hb
    have hbV : b ∈ V.1 := by rw [← hV, ValuationSubring.mem_comap]; exact hb
    obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one_of_deg_one V hdeg b hbV
    refine ⟨c, ?_⟩
    rw [← hV] at hc
    rw [← map_sub]
    exact (UnramifiedSubcover.comap_val_lt_one (algebraMap K0 Ω) w _).1 hc

end G
end PadicSections

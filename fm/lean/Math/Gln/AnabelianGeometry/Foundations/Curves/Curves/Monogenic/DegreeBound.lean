import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Approximation

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem linearIndependent_pow_fin_of_transcendental {y : F} (hy : Transcendental k y) (n : ℕ) :
    LinearIndependent k (fun i : Fin n => y ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hp : Polynomial.aeval y (∑ j : Fin n, Polynomial.monomial (j : ℕ) (g j)) = 0 := by
    simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def]; exact hg
  have h0 := (transcendental_iff_injective.1 hy) (hp.trans (map_zero _).symm)
  have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj; rw [if_neg]; exact fun h => hj (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem deg_sum_single_eq_sum (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) (Z : Finset (HPlace k F))
    (c : HPlace k F → ℤ) : HDiv.deg (∑ V ∈ Z, Finsupp.single V (c V)) = ∑ V ∈ Z, c V := by
  have h := map_sum (degHom k F) (fun V => Finsupp.single V (c V)) Z
  change HDiv.deg _ = ∑ V ∈ Z, HDiv.deg (Finsupp.single V (c V)) at h
  rw [h]
  simp only [CPMove_deg_single, (hB k F hF).2.2.2.2.2.1, Nat.cast_one, mul_one]

omit [IsAlgClosed k] in
theorem valuation_lt_one_iff_exponent_pos {V : HPlace k F} {x t : F} {e : ℤ} (ht : IsUnif V t)
    (hx : V.1.valuation x = V.1.valuation t ^ e) : V.1.valuation x < 1 ↔ 0 < e := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  constructor
  · intro h
    by_contra he
    push Not at he
    have := zpow_le_zpow_right_of_le_one₀ h0 ht.1.le he
    rw [zpow_zero, ← hx] at this
    exact absurd h (not_lt.2 this)
  · intro he
    rw [hx]
    calc V.1.valuation t ^ e ≤ V.1.valuation t ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by omega)
      _ < 1 := by rw [zpow_one]; exact ht.1

open Classical in
theorem card_le_sum_zeros_of_linearIndependent (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) (x : F)
    (hxt : Transcendental k x) (Dx : HDiv k F) (hDx : IsDivOf k F x Dx) (Z : Finset (HPlace k F))
    (hZ : ∀ V, V ∈ Z ↔ V.1.valuation x < 1) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : LinearIndependent (IntermediateField.adjoin k {x}) u) :
    (Fintype.card ι : ℤ) ≤ ∑ V ∈ Z, Dx V := by
  obtain ⟨g, D0, hg, hriem⟩ := riemann_finrank_eq_deg_add_one_sub_genus hB hE hF
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := hB k F hF
  have hDu : ∀ j, ∃ D : HDiv k F, IsDivOf k F (u j) D := fun j => hdiv _ (hu.ne_zero j)
  choose Du hDu using hDu
  set A : HDiv k F := Finsupp.mapRange (fun c => |c|) abs_zero D0 +
    ∑ j, Finsupp.mapRange (fun c => |c|) abs_zero (Du j) with hA
  have hAV : ∀ V, A V = |D0 V| + ∑ j, |Du j V| := by
    intro V; rw [hA, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.mapRange_apply]
  have hA0 : D0 ≤ A := fun V => by
    rw [hAV]
    have h1 := le_abs_self (D0 V)
    have h2 : 0 ≤ ∑ j, |Du j V| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hAu : ∀ j, InL A (u j) := by
    intro j V t ht
    rw [hDu j V t ht]
    apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le
    rw [hAV]
    have h1 : |Du j V| ≤ ∑ i, |Du i V| :=
      Finset.single_le_sum (f := fun i => |Du i V|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := neg_abs_le (Du j V)
    have h3 := abs_nonneg (D0 V)
    linarith
  have hDxpos : ∀ V ∈ Z, 0 < Dx V := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    exact (valuation_lt_one_iff_exponent_pos ht (hDx V t ht)).1 ((hZ V).1 hV)
  have hDxneg : ∀ V ∉ Z, Dx V ≤ 0 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    by_contra h
    exact hV ((hZ V).2 ((valuation_lt_one_iff_exponent_pos ht (hDx V t ht)).2 (by omega)))
  set E : ℤ := ∑ V ∈ Z, Dx V with hEdef
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun V hV => (hDxpos V hV).le
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt (isAlgebraic_zero)
  set l : ℕ := (HDiv.deg A).toNat + 1 with hl
  set X : HDiv k F := ∑ V ∈ Z, Finsupp.single V ((l : ℤ) * Dx V) with hX
  have hXV : ∀ V, X V = if V ∈ Z then (l : ℤ) * Dx V else 0 := fun V =>
    sum_single_apply_place Z (fun V => (l : ℤ) * Dx V) V
  have hXi : ∀ i : Fin (l + 1), InL X (x⁻¹ ^ (i : ℕ)) := by
    intro i V t ht
    rw [map_pow, map_inv₀, hDx V t ht, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
    apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le
    rw [hXV]
    have hi : (i : ℕ) ≤ l := Nat.lt_succ_iff.1 i.2
    split_ifs with hV
    · have := hDxpos V hV
      have : ((i : ℕ) : ℤ) * Dx V ≤ (l : ℤ) * Dx V := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hi) this.le
      linarith
    · have := hDxneg V hV
      have : 0 ≤ ((i : ℕ) : ℤ) := by positivity
      nlinarith
  set Dl : HDiv k F := A + X with hDl
  have hD0l : D0 ≤ Dl := fun V => by
    have h1 := hA0 V
    have h2 : 0 ≤ X V := by
      rw [hXV]; split_ifs with hV
      · have := hDxpos V hV; positivity
      · exact le_rfl
    rw [hDl, Finsupp.add_apply]; linarith
  have hlDl := hriem Dl hD0l
  have hdegDl : HDiv.deg Dl = HDiv.deg A + l * E := by
    rw [hDl, CPMove_deg_add, hX, deg_sum_single_eq_sum hB hF, hEdef, Finset.mul_sum]
  have : FiniteDimensional k (LSp Dl) := (hg.1 Dl).1
  let w : Fin (l + 1) × ι → F := fun p => x⁻¹ ^ (p.1 : ℕ) * u p.2
  have hwL : ∀ p, w p ∈ LSp Dl := fun p =>
    (CPMove_mem Dl _).2 (CPMove_mul_mem (hXi p.1) (hAu p.2))
  have hxinv : x⁻¹ ∈ IntermediateField.adjoin k {x} :=
    IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k x)
  let b : Fin (l + 1) → IntermediateField.adjoin k {x} :=
    fun i => ⟨x⁻¹ ^ (i : ℕ), pow_mem hxinv _⟩
  have hxit : Transcendental k x⁻¹ := fun h => hxt (IsAlgebraic.inv_iff.1 h)
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap
    exact linearIndependent_pow_fin_of_transcendental hxit (l + 1)
  have hw : LinearIndependent k w := by
    have h := linearIndependent_smul hb hu
    convert h using 1
  have hspan : Submodule.span k (Set.range w) ≤ LSp Dl := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hwL p
  have hfr := finrank_span_eq_card hw
  have hle := Submodule.finrank_mono hspan
  rw [hfr, Fintype.card_prod, Fintype.card_fin] at hle
  have hle' : ((l + 1 : ℕ) : ℤ) * Fintype.card ι ≤ HDiv.deg A + l * E + 1 - g := by
    rw [← hdegDl, ← hlDl]; exact_mod_cast hle
  by_contra hcon
  push Not at hcon
  have h1 : ((l + 1 : ℕ) : ℤ) * (E + 1) ≤ ((l + 1 : ℕ) : ℤ) * Fintype.card ι :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h2 : HDiv.deg A < l := by rw [hl]; push_cast; omega
  push_cast at h1 hle'
  nlinarith

theorem finiteDimensional_and_finrank_le_sum_zeros (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) (x : F)
    (hxt : Transcendental k x) (Dx : HDiv k F) (hDx : IsDivOf k F x Dx) (Z : Finset (HPlace k F))
    (hZ : ∀ V, V ∈ Z ↔ V.1.valuation x < 1) :
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
      (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ) ≤ ∑ V ∈ Z, Dx V := by
  have H : ∀ s : Finset F, LinearIndependent (IntermediateField.adjoin k {x}) (fun i : s => (i : F)) →
      s.card ≤ (∑ V ∈ Z, Dx V).toNat := by
    intro s hs
    have := card_le_sum_zeros_of_linearIndependent hB hE hF x hxt Dx hDx Z hZ (fun i : s => (i : F)) hs
    rw [Fintype.card_coe] at this
    omega
  have hr := rank_le H
  have hfin : Module.Finite (IntermediateField.adjoin k {x}) F :=
    Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨hfin, ?_⟩
  have := Module.finrank_le_of_rank_le hr
  have h0 : 0 ≤ ∑ V ∈ Z, Dx V := by
    by_contra h0; push Not at h0
    have := card_le_sum_zeros_of_linearIndependent hB hE hF x hxt Dx hDx Z hZ (fun _ : Fin 0 => (0 : F))
      linearIndependent_empty_type
    simp at this; omega
  omega

end V
end PadicSections
